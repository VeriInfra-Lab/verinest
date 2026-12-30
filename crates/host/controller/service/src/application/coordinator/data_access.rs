//! Authority and route registration share the management lock.
use super::{
    ApplicationError, ControllerApplication, ControllerHost, DataAccessPort, DataAuthorization,
    DataKind, DataLease, DataPermit, DataTarget, Inner, RelayReaper, TrackedRelayChild, core,
    data_credentials, map_admission, map_journal, same_secret, watch,
};

impl<H: ControllerHost> ControllerApplication<H> {
    /// Resolve the full current lifecycle identity and bind it to the original
    /// native credential, permission and lifetime under the same short lock.
    /// # Errors
    /// Structurally valid identities still fail on every stale/foreign or
    /// revoked mapping; the host-only secret is never returned to the center.
    pub fn lifecycle_data_authorization(
        &self,
        identity: &sandproof_protocol::lifecycle::LifecycleAccessIdentity,
        context: &sandproof_protocol::lifecycle::AuthenticatedCenterContext,
        kind: DataKind,
    ) -> Result<(DataPermit, String), ApplicationError> {
        let mut inner = self.lock_exclusive().map_err(map_journal)?;
        let local = inner
            .journal
            .lifecycle_access_local(identity, context)
            .map_err(|error| match error {
                super::JournalError::Conflict => ApplicationError::NotFound,
                other => map_journal(other),
            })?;
        let world = inner.journal.world().map_err(map_journal)?;
        let record = world
            .sandbox_record(local.sandbox)
            .ok_or(ApplicationError::NotFound)?;
        let secret = data_credentials::verify_target(&inner, local.sandbox, record.generation)?;
        let target = self.authorize_verified_local_target(
            &inner,
            &world,
            local.sandbox,
            record,
            record.generation,
            kind,
        )?;
        let mut permit = Self::register_data_permit(&mut inner, local.sandbox, target, kind)?;
        permit.lifecycle = Some((identity.clone(), context.clone()));
        Ok((permit, secret))
    }

    /// Resolve the current running `VmId` for a Center `SessionId` via the
    /// durable `lifecycle_inbox` mapping to the host's local `SandboxId`.
    ///
    /// # Errors
    /// Rejects unknown, unmapped, non-running, or terminal sessions.
    pub fn resolve_lifecycle_session_current_vm(
        &self,
        session: &sandproof_protocol::lifecycle::SessionId,
    ) -> Result<core::VmId, ApplicationError> {
        let proj = self.readers.projection().map_err(map_journal)?;
        let sandbox = self
            .readers
            .lifecycle_session_local_sandbox(session)
            .map_err(map_journal)?
            .ok_or(ApplicationError::NotFound)?;
        let record = proj
            .world
            .sandbox_record(sandbox)
            .ok_or(ApplicationError::NotFound)?;
        if record.phase != core::Phase::Running || record.terminal {
            return Err(ApplicationError::NotFound);
        }
        record.current_vm.ok_or(ApplicationError::NotFound)
    }

    /// # Errors
    /// Rejects expired, revoked, unknown or non-running credentials.
    pub fn authorize_data(
        &self,
        supplied: &str,
        kind: DataKind,
    ) -> Result<DataTarget, ApplicationError> {
        let inner = self.lock_exclusive().map_err(map_journal)?;
        self.data_target(&inner, supplied, kind)
            .map(|(_, target)| target)
    }

    /// Authorize and subscribe under the same management lock, so a kill
    /// cannot fall between the authority check and route registration.
    /// # Errors
    /// Rejects unknown, expired, revoked or non-running credentials.
    pub fn data_permit(
        &self,
        supplied: &str,
        kind: DataKind,
    ) -> Result<DataPermit, ApplicationError> {
        let mut inner = self.lock_exclusive().map_err(map_journal)?;
        let (sandbox, target) = self.data_target(&inner, supplied, kind)?;
        Self::register_data_permit(&mut inner, sandbox, target, kind)
    }

    // A single original registration algorithm for local component and
    // authenticated internal callers; both keep the application lock held.
    fn register_data_permit(
        inner: &mut Inner<'_, H>,
        sandbox: core::SandboxId,
        target: DataTarget,
        kind: DataKind,
    ) -> Result<DataPermit, ApplicationError> {
        let helper_gate = inner
            .host
            .acquire_data_gate(sandbox, target.vm, target.generation)?;
        if inner
            .journal
            .bounded_host_config()
            .map_err(map_journal)?
            .is_some()
            && helper_gate.is_none()
        {
            return Err(ApplicationError::Busy);
        }
        let signals = inner.data_revocations.entry(sandbox.0).or_default();
        signals.retain(|sender| sender.receiver_count() != 0 || !*sender.borrow());
        // An uncertain transaction may roll back authority. Fresh authorization
        // gets a new gate; old revoked gates remain tracked until they drain.
        if signals.last().is_none_or(|sender| *sender.borrow()) {
            signals.push(watch::channel(false).0);
        }
        let revocation = signals.last().ok_or(ApplicationError::Busy)?.subscribe();
        let rt = &mut *inner.runtime;
        let aggregate = rt.data_drains.entry(sandbox.0).or_default();
        let drain = rt
            .original_data_drains
            .entry(sandbox.0)
            .or_default()
            .with_parent(aggregate);
        Ok(DataPermit {
            sandbox,
            kind,
            target,
            revocation,
            drain,
            helper_gate,
            lifecycle: None,
        })
    }
}

/// Pure data-relay spawn guard: rejects revoked permits, closed checkpoint ingress,
/// non-`Running` phases (including `Pausing`/`Paused`), terminal sandboxes, stale VM,
/// or stale generation.
#[allow(clippy::too_many_arguments)]
pub(crate) fn permits_relay_spawn(
    revoked: bool,
    ingress_closed: bool,
    phase: core::Phase,
    record_terminal: bool,
    record_vm: Option<core::VmId>,
    target_vm: core::VmId,
    record_gen: core::Generation,
    target_gen: core::Generation,
) -> bool {
    if revoked || ingress_closed || phase != core::Phase::Running || record_terminal {
        return false;
    }
    match record_vm {
        Some(vm) => vm == target_vm && record_gen == target_gen,
        None => false,
    }
}

impl<H: ControllerHost> ControllerApplication<H> {
    fn verify_relay_permit_authority(
        &self,
        inner: &Inner<'_, H>,
        permit: &DataPermit,
    ) -> Result<(), ApplicationError> {
        let revoked = *permit.revocation.borrow();
        if revoked {
            return Err(ApplicationError::NotFound);
        }
        #[cfg(unix)]
        let ingress_closed = inner
            .journal
            .checkpoint_restore_ingress_closed(permit.sandbox, permit.target.generation)
            .map_err(map_journal)?;
        #[cfg(not(unix))]
        let ingress_closed = false;
        if ingress_closed {
            return Err(ApplicationError::NotFound);
        }
        if let Some((identity, context)) = &permit.lifecycle {
            let local = inner
                .journal
                .lifecycle_access_local(identity, context)
                .map_err(|error| match error {
                    super::JournalError::Conflict => ApplicationError::NotFound,
                    other => map_journal(other),
                })?;
            if local.sandbox != permit.sandbox {
                return Err(ApplicationError::NotFound);
            }
        }
        if inner
            .journal
            .bounded_host_config()
            .map_err(map_journal)?
            .is_none()
        {
            return Err(ApplicationError::Busy);
        }
        let world = inner.journal.world().map_err(map_journal)?;
        let record = world
            .sandbox_record(permit.sandbox)
            .ok_or(ApplicationError::NotFound)?;
        if !permits_relay_spawn(
            revoked,
            ingress_closed,
            record.phase,
            record.terminal,
            record.current_vm,
            permit.target.vm,
            record.generation,
            permit.target.generation,
        ) {
            return Err(ApplicationError::NotFound);
        }
        data_credentials::verify_target(inner, permit.sandbox, permit.target.generation)?;
        let actor = core::Actor::Tenant(record.owner);
        inner
            .journal
            .live_lifetime(&actor, permit.sandbox, self.clock.now_ms()?)
            .map_err(map_admission)?;
        let access = match permit.kind {
            DataKind::Exec => {
                core::AccessInput::Exec(actor.clone(), permit.sandbox, permit.target.vm)
            }
            DataKind::FileRead => {
                core::AccessInput::FileRead(actor.clone(), permit.sandbox, permit.target.generation)
            }
            DataKind::FileWrite => core::AccessInput::FileWrite(
                actor.clone(),
                permit.sandbox,
                permit.target.generation,
            ),
        };
        core::handle_controller(&world, core::ControllerInput::Access(access))
            .map_err(|_| ApplicationError::NotFound)?;
        let slot = record.net_slot.ok_or(ApplicationError::NotFound)?;
        core::handle_controller(
            &world,
            core::ControllerInput::Access(core::AccessInput::Ingress(
                actor,
                permit.sandbox,
                permit.target.vm,
                slot,
            )),
        )
        .map_err(|_| ApplicationError::NotFound)?;
        core::egress_admission_gate(&world, permit.sandbox, permit.target.vm, slot)
            .map_err(|_| ApplicationError::NotFound)?;
        Ok(())
    }

    /// Recheck authority at the exact durable relay-launch boundary. The
    /// process remains gated until its host route-cell identity is committed.
    /// # Errors
    /// Revoked, expired or changed permits cannot spawn a relay.
    pub fn spawn_data_relay(
        &self,
        permit: &DataPermit,
        control: bool,
    ) -> Result<TrackedRelayChild, ApplicationError> {
        let inner = self.lock_exclusive().map_err(map_journal)?;
        self.verify_relay_permit_authority(&inner, permit)?;
        let reaper = RelayReaper::new()?;
        inner
            .host
            .spawn_data_relay(
                permit.sandbox,
                permit.target.vm,
                permit.target.generation,
                control,
            )
            .map(|child| reaper.attach(child))
    }

    /// Recheck the exact same authority as `spawn_data_relay` before delegating
    /// to an optional host-side multiplexed relay socket.
    /// # Errors
    /// Revoked, expired or changed permits cannot open a relay-mux stream.
    #[cfg(unix)]
    pub fn connect_data_relay_mux(
        &self,
        permit: &DataPermit,
        control: bool,
    ) -> Result<Option<std::os::unix::net::UnixStream>, ApplicationError> {
        let inner = self.lock_exclusive().map_err(map_journal)?;
        self.verify_relay_permit_authority(&inner, permit)?;
        inner.host.connect_data_relay_mux(
            permit.sandbox,
            permit.target.vm,
            permit.target.generation,
            control,
        )
    }

    fn authorize_verified_local_target(
        &self,
        inner: &Inner<'_, H>,
        world: &core::World,
        sandbox: core::SandboxId,
        record: &core::SandboxRecord,
        generation: core::Generation,
        kind: DataKind,
    ) -> Result<DataTarget, ApplicationError> {
        if record.phase != core::Phase::Running || record.generation != generation {
            return Err(ApplicationError::NotFound);
        }
        #[cfg(unix)]
        if inner
            .journal
            .checkpoint_restore_ingress_closed(sandbox, generation)
            .map_err(map_journal)?
        {
            return Err(ApplicationError::NotFound);
        }
        let options = inner
            .journal
            .create_options(sandbox)
            .map_err(map_admission)?;
        if !inner
            .host
            .has_bound_launch_config(sandbox, generation, &options)?
        {
            return Err(ApplicationError::Busy);
        }
        let actor = core::Actor::Tenant(record.owner);
        inner
            .journal
            .live_lifetime(&actor, sandbox, self.clock.now_ms()?)
            .map_err(map_admission)?;
        let vm = record.current_vm.ok_or(ApplicationError::NotFound)?;
        let input = match kind {
            DataKind::Exec => core::AccessInput::Exec(actor, sandbox, vm),
            DataKind::FileRead => core::AccessInput::FileRead(actor, sandbox, record.generation),
            DataKind::FileWrite => core::AccessInput::FileWrite(actor, sandbox, record.generation),
        };
        let decision = core::handle_controller(world, core::ControllerInput::Access(input))
            .map_err(|error| map_journal(super::JournalError::ControllerRejected(error)))?;
        if decision.next != *world {
            return Err(map_journal(super::JournalError::UnsupportedInput));
        }
        Ok(DataTarget {
            vm,
            generation: record.generation,
        })
    }

    fn data_target(
        &self,
        inner: &Inner<'_, H>,
        supplied: &str,
        kind: DataKind,
    ) -> Result<(core::SandboxId, DataTarget), ApplicationError> {
        if supplied.len() != 64 || !supplied.bytes().all(|byte| byte.is_ascii_hexdigit()) {
            return Err(ApplicationError::NotFound);
        }
        let world = inner.journal.world().map_err(map_journal)?;
        let digest = data_credentials::digest(supplied)?;
        let (sandbox, generation) = inner
            .journal
            .lookup_data_credential(&digest)
            .map_err(map_journal)?
            .ok_or(ApplicationError::NotFound)?;
        let record = world
            .sandbox_record(sandbox)
            .ok_or(ApplicationError::Busy)?;
        if record.phase != core::Phase::Running || record.generation != generation {
            return Err(ApplicationError::NotFound);
        }
        if inner
            .journal
            .lifecycle_blocks_data_access(sandbox)
            .map_err(map_journal)?
        {
            return Err(ApplicationError::NotFound);
        }
        #[cfg(unix)]
        if inner
            .journal
            .checkpoint_restore_ingress_closed(sandbox, generation)
            .map_err(map_journal)?
        {
            return Err(ApplicationError::NotFound);
        }
        let token = data_credentials::verify_target(inner, sandbox, generation)?;
        if !same_secret(supplied.as_bytes(), token.as_bytes()) {
            return Err(ApplicationError::NotFound);
        }
        let target =
            self.authorize_verified_local_target(inner, &world, sandbox, record, generation, kind)?;
        Ok((sandbox, target))
    }
}

impl DataAuthorization for DataPermit {
    fn target(&self) -> DataTarget {
        self.target
    }
    fn revocation(&mut self) -> &mut watch::Receiver<bool> {
        &mut self.revocation
    }
    fn drain(&self) -> &DataLease {
        &self.drain
    }
}

impl<H: ControllerHost> DataAccessPort for ControllerApplication<H> {
    type Permit = DataPermit;
    fn data_permit(&self, token: &str, kind: DataKind) -> Result<DataPermit, ApplicationError> {
        Self::data_permit(self, token, kind)
    }
    fn spawn_data_relay(
        &self,
        permit: &DataPermit,
        control: bool,
    ) -> Result<TrackedRelayChild, ApplicationError> {
        Self::spawn_data_relay(self, permit, control)
    }
    #[cfg(unix)]
    fn connect_data_relay_mux(
        &self,
        permit: &DataPermit,
        control: bool,
    ) -> Result<Option<std::os::unix::net::UnixStream>, ApplicationError> {
        Self::connect_data_relay_mux(self, permit, control)
    }
}
