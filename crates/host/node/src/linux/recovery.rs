//! Compensation after uncertain results; original bindings precede mutations.
use super::{
    Fence, LinuxWorker, NodeResult, Observation, ObservedResult, Path, RuntimeError, SlotBinding,
    TenantId, VmState, WorkAction, core, fs, require_absent,
};

#[must_use]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CreatePrepareReclaim {
    ReclaimUnlaunched,
    ReclaimStopped,
    StopAndReclaimStopped,
    KeepForObserve,
    PropagateError,
}

fn classify_create_prepare_reclaim(
    observed: Result<&VmState, bool /* is_missing_record */>,
) -> CreatePrepareReclaim {
    match observed {
        Err(true) => CreatePrepareReclaim::ReclaimUnlaunched,
        Err(false) => CreatePrepareReclaim::PropagateError,
        Ok(VmState::Stopped) => CreatePrepareReclaim::ReclaimStopped,
        Ok(VmState::Starting) => CreatePrepareReclaim::StopAndReclaimStopped,
        Ok(VmState::VmmRunning | VmState::ApiUnavailable) => CreatePrepareReclaim::KeepForObserve,
    }
}

fn fork_network_reclaim_state_allowed(state: sandbox_runtime::LoadedSnapshotState) -> bool {
    !matches!(state, sandbox_runtime::LoadedSnapshotState::Exited)
}

impl LinuxWorker {
    /// Read-only check used by `observe_lifecycle_restore_action` after
    /// `reclaim_incomplete_prepare` tombstones an unlaunched restore candidate.
    pub(crate) fn is_restore_prepare_reclaimed_unlaunched(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        vm: core::VmId,
        slot: core::NetSlotId,
    ) -> bool {
        self.require_slot(sandbox, generation, vm, slot).is_ok()
            && self
                .runtime(sandbox, vm)
                .ok()
                .and_then(|rt| rt.was_reclaimed_unlaunched(&self.vm_name(vm)).ok())
                .unwrap_or(false)
    }

    /// Finish only an unlaunched `PrepareVm` whose slot binding has already
    /// been checked against the durable operation plan by the caller. This
    /// does not retry `PrepareVm` or infer that a live/unknown VM has stopped.
    /// # Errors
    /// Refuses a mismatched binding or any possible live VM identity.
    pub fn reclaim_aborted_prepare(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        vm: core::VmId,
        slot: core::NetSlotId,
    ) -> NodeResult<()> {
        self.require_slot(sandbox, generation, vm, slot)?;
        let name = self.vm_name(vm);
        let runtime = self.runtime(sandbox, vm)?;
        runtime.reclaim_unlaunched(&name)?;
        if !runtime.was_reclaimed_unlaunched(&name)? {
            return Err("aborted launch marker is not durable".into());
        }
        require_absent(Path::new(&format!("/run/netns/{name}")))?;
        Ok(())
    }

    /// Reclaim a `PrepareVm` whose recorded process has definitively exited.
    /// # Errors
    /// Refuses a mismatched slot or any still-live/uncertain VM process.
    pub fn reclaim_stopped_prepare(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        vm: core::VmId,
        slot: core::NetSlotId,
    ) -> NodeResult<()> {
        self.require_slot(sandbox, generation, vm, slot)?;
        let name = self.vm_name(vm);
        let runtime = self.runtime(sandbox, vm)?;
        if runtime.observe(&name)?.state != VmState::Stopped {
            return Err("unknown or live VM cannot be reclaimed".into());
        }
        runtime.reclaim_stopped_prepare(&name)?;
        if !runtime.was_reclaimed_stopped_prepare(&name)? {
            return Err("failed PrepareVm marker is not durable".into());
        }
        Ok(())
    }

    /// Recover only an already-dispatched `PrepareVm` selected by the
    /// controller's durable plan. This never launches a VM. For a non-restore
    /// `Create`, it stops (via pidfd-verified `Runtime::stop`) and reclaims
    /// only a VMM proven by `GET /` to be stuck in `VmState::Starting` before
    /// guest execution; `VmmRunning` and `ApiUnavailable` are left for
    /// observation. An absent first slot can be tombstoned only when its
    /// claim, jail and namespace are all absent; otherwise identity remains
    /// unknown.
    /// # Errors
    /// Rejects mismatched ownership or any ambiguous physical resource.
    pub fn reclaim_incomplete_prepare(
        &self,
        action: &WorkAction<core::EffectId>,
    ) -> NodeResult<()> {
        self.validate_action(action)?;
        let core::Command::PrepareVm {
            sandbox,
            generation,
            vm,
            slot,
            source,
            ..
        } = action.command.command()
        else {
            return Err("reclaim requires a PrepareVm action".into());
        };
        self.ensure_prepare_slot(&action.identity.owner, *sandbox, *generation, *vm, *slot)?;
        let name = self.vm_name(*vm);
        let runtime = self.runtime(*sandbox, *vm)?;
        let is_restore_or_fork = if source.is_some() {
            true
        } else if self.has_secret_record(*sandbox, *generation)? {
            self.secret(*sandbox, *generation)?.fork_target.is_some()
        } else {
            false
        };
        if is_restore_or_fork {
            if let Some((manifest_sha256, work_sha256)) =
                runtime.tracked_restore_intent_digests(&name)?
            {
                return match runtime.reset_unloaded_restore_staging(
                    &name,
                    manifest_sha256,
                    work_sha256,
                )? {
                    sandbox_runtime::UnloadedRestoreCleanup::AlreadyLoaded => Ok(()),
                    sandbox_runtime::UnloadedRestoreCleanup::ReadyToLoad => {
                        self.reclaim_aborted_prepare(*sandbox, *generation, *vm, *slot)
                    }
                };
            }
            return match runtime.observe(&name) {
                Err(RuntimeError::MissingRecord) => {
                    self.reclaim_aborted_prepare(*sandbox, *generation, *vm, *slot)
                }
                Ok(Observation {
                    state: VmState::Stopped,
                    ..
                }) => self.reclaim_stopped_prepare(*sandbox, *generation, *vm, *slot),
                Ok(_) => Ok(()),
                Err(error) => Err(error.into()),
            };
        }
        let observed = runtime.observe(&name);
        let action_kind = classify_create_prepare_reclaim(match &observed {
            Ok(obs) => Ok(&obs.state),
            Err(RuntimeError::MissingRecord) => Err(true),
            Err(_) => Err(false),
        });
        match action_kind {
            CreatePrepareReclaim::ReclaimUnlaunched => {
                self.reclaim_aborted_prepare(*sandbox, *generation, *vm, *slot)
            }
            CreatePrepareReclaim::ReclaimStopped => {
                self.reclaim_stopped_prepare(*sandbox, *generation, *vm, *slot)
            }
            CreatePrepareReclaim::StopAndReclaimStopped => {
                if runtime.stop(&name)?.state != VmState::Stopped {
                    return Err("exact VM exit not observed".into());
                }
                self.reclaim_stopped_prepare(*sandbox, *generation, *vm, *slot)
            }
            CreatePrepareReclaim::KeepForObserve => Ok(()),
            CreatePrepareReclaim::PropagateError => match observed {
                Err(error) => Err(error.into()),
                Ok(_) => Err("unexpected prepare observation state".into()),
            },
        }
    }

    /// Complete only the original guest initialization for the exact live VM.
    /// The controller first proves that this outbox action still belongs to
    /// the current create; this host check binds it to the open fence,
    /// workspace, persisted credential/config and recorded VMM process.
    /// Sending the same restricted `/init` body again is convergent for the
    /// pinned envd version. An inconclusive request remains unknown.
    /// # Errors
    /// Rejects changed physical identity or an unobservable guest.
    pub fn reclaim_incomplete_activation(
        &self,
        action: &WorkAction<core::EffectId>,
    ) -> NodeResult<()> {
        self.validate_action(action)?;
        let core::Command::ActivateVm {
            sandbox,
            epoch,
            generation,
            vm,
        } = action.command.command()
        else {
            return Err("reclaim requires an ActivateVm action".into());
        };
        self.complete_guest_activation(*sandbox, *epoch, *generation, *vm)?;
        Ok(())
    }

    pub(super) fn ensure_prepare_slot(
        &self,
        owner: &TenantId,
        sandbox: core::SandboxId,
        generation: core::Generation,
        vm: core::VmId,
        slot: core::NetSlotId,
    ) -> NodeResult<()> {
        let slot_path = self.slot_path(slot);
        match fs::symlink_metadata(&slot_path) {
            Ok(_) => {
                Self::sync_node_record(&slot_path)?;
                self.require_slot(sandbox, generation, vm, slot)?;
                if self.slot(slot)?.owner != *owner {
                    return Err("prepare slot owner mismatch".into());
                }
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                let inventory = self.inventory()?;
                if !inventory.unbound_claims.is_empty()
                    || !inventory.unbound_networks.is_empty()
                    || !inventory.unbound_cgroups.is_empty()
                    || inventory
                        .slots
                        .iter()
                        .any(|known| known.vm == vm || known.slot == slot)
                {
                    return Err("missing slot has an ambiguous host resource".into());
                }
                let name = self.vm_name(vm);
                require_absent(&self.config.chroot_base.join(".claims").join(&name))?;
                require_absent(
                    &self
                        .config
                        .chroot_base
                        .join(
                            self.config
                                .firecracker
                                .file_name()
                                .ok_or("firecracker name")?,
                        )
                        .join(&name),
                )?;
                require_absent(Path::new(&format!("/run/netns/{name}")))?;
                self.runtime(sandbox, vm)?.require_cgroup_absent(&name)?;
                self.write_node_json(
                    &slot_path,
                    &SlotBinding {
                        owner: owner.clone(),
                        sandbox,
                        generation,
                        vm,
                        slot,
                    },
                )?;
            }
            Err(error) => return Err(error.into()),
        }
        Ok(())
    }

    /// Resume a dispatched startup abort by exact identity. It never retries
    /// `PrepareVm` and repeats only the same idempotent stop/reclaim operation.
    /// # Errors
    /// Refuses a changed process or incomplete physical cleanup.
    pub fn reclaim_incomplete_abort_prepare(
        &self,
        action: &WorkAction<core::EffectId>,
    ) -> NodeResult<()> {
        if !matches!(action.command.command(), core::Command::AbortPrepare { .. }) {
            return Err("reclaim requires AbortPrepare".into());
        }
        if !matches!(self.perform(action)?.result, ObservedResult::PrepareAborted) {
            return Err("aborted prepare not observed".into());
        }
        Ok(())
    }

    /// Complete only a dispatched cleanup whose operation was matched by A.
    /// Runtime cleanup is idempotent but still verifies the persisted process
    /// identity, stopped state, jail type and namespace inode on every call.
    /// # Errors
    /// A live, changed or unobservable VM is never cleaned by guesswork.
    pub fn reclaim_incomplete_cleanup(
        &self,
        action: &WorkAction<core::EffectId>,
    ) -> NodeResult<()> {
        self.validate_action(action)?;
        let core::Command::CleanupVm {
            sandbox,
            generation,
            vm,
        } = action.command.command()
        else {
            return Err("reclaim requires a CleanupVm action".into());
        };
        if !self.fence(*sandbox)?.terminal || self.vm_for_workspace(*sandbox, *generation)? != *vm {
            return Err("cleanup requires terminal fence and exact VM binding".into());
        }
        let name = self.vm_name(*vm);
        let runtime = self.runtime(*sandbox, *vm)?;
        if runtime.observe(&name)?.state != VmState::Stopped {
            return Err("uncertain or live VM cannot be cleaned".into());
        }
        runtime.cleanup(&name)?;
        runtime.require_cgroup_absent(&name)?;
        let jail = self
            .config
            .chroot_base
            .join(
                self.config
                    .firecracker
                    .file_name()
                    .ok_or("firecracker name")?,
            )
            .join(&name);
        require_absent(&jail)?;
        require_absent(Path::new(&format!("/run/netns/{name}")))?;
        Ok(())
    }

    /// Reconcile only an already dispatched, current `ConfigureNetwork`. A
    /// staged exact policy may be completed; pre-prepared partial resources
    /// are removed under the original deny gate before final failure.
    /// # Errors
    /// Invalid identity or uncertain host effects remain unresolved.
    pub fn reclaim_incomplete_network(
        &self,
        action: &WorkAction<core::EffectId>,
    ) -> NodeResult<()> {
        self.validate_action(action)?;
        let core::Command::ConfigureNetwork {
            sandbox,
            epoch,
            generation,
            vm,
            slot,
            policy,
        } = action.command.command()
        else {
            return Err("reclaim requires ConfigureNetwork".into());
        };
        self.require_fence(*sandbox, *epoch, false)?;
        self.require_slot(*sandbox, *generation, *vm, *slot)?;
        let secret = self.secret_for_vm(*sandbox, *vm)?;
        let runtime = self.runtime(*sandbox, *vm)?;
        let name = self.vm_name(*vm);
        if let Some(fork_target) = secret.fork_target.as_ref() {
            // A forked VM stays Paused during ConfigureNetwork until ActivateVm.
            let observed = runtime.observe_loaded_snapshot(
                &name,
                *fork_target.manifest_digest.as_bytes(),
                *fork_target.work_binding.as_bytes(),
            )?;
            if !fork_network_reclaim_state_allowed(observed.state) {
                return Err("fork candidate exited during ConfigureNetwork recovery".into());
            }
        } else {
            self.running(*sandbox, *vm)?;
        }
        if matches!(policy, core::NetworkPolicy::Ipv4 { .. }) {
            runtime.reconcile_incomplete_ipv4_uplink(&name, policy)?;
        }
        Ok(())
    }

    /// Reapply only a current terminal fence whose first receipt is unknown.
    /// Setting the same or stricter fence is idempotent; the normal host
    /// transition rejects any attempt to reopen or move backwards.
    /// # Errors
    /// A stale or unobservable fence remains unresolved.
    pub fn reclaim_incomplete_terminal_fence(
        &self,
        action: &WorkAction<core::EffectId>,
    ) -> NodeResult<()> {
        if !matches!(
            action.command.command(),
            core::Command::InstallFence { terminal: true, .. }
        ) {
            return Err("reclaim requires terminal fence".into());
        }
        let observation = self.perform(action)?;
        if !matches!(
            observation.result,
            ObservedResult::Fence(Fence { terminal: true, .. })
        ) {
            return Err("terminal fence not observed".into());
        }
        Ok(())
    }

    /// Reapply only an opening fence that the controller matched to the
    /// current nonterminal create. `fence_can_advance` prevents reopening a
    /// terminal host fence, including after a stale receipt arrives.
    /// # Errors
    /// Rejects any different action or a terminal/stale host fence.
    pub fn reclaim_incomplete_open_fence(
        &self,
        action: &WorkAction<core::EffectId>,
    ) -> NodeResult<()> {
        if !matches!(
            action.command.command(),
            core::Command::InstallFence {
                terminal: false,
                ..
            }
        ) {
            return Err("reclaim requires opening fence".into());
        }
        let observation = self.perform(action)?;
        if !matches!(
            observation.result,
            ObservedResult::Fence(Fence {
                terminal: false,
                ..
            })
        ) {
            return Err("opening fence not observed".into());
        }
        Ok(())
    }

    /// Complete the one already-dispatched stop selected by the controller.
    /// `perform` checks the terminal fence and workspace binding, then the
    /// runtime signals only the process verified by its durable identity and
    /// pidfd. A repeated stop of that same process is harmless.
    /// # Errors
    /// A changed identity or unconfirmed process exit remains unresolved.
    pub fn reclaim_incomplete_stop(&self, action: &WorkAction<core::EffectId>) -> NodeResult<()> {
        if !matches!(action.command.command(), core::Command::StopVm { .. }) {
            return Err("reclaim requires StopVm".into());
        }
        let observation = self.perform(action)?;
        if !matches!(observation.result, ObservedResult::Stopped { .. }) {
            return Err("exact VM stop not observed".into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{CreatePrepareReclaim, VmState, classify_create_prepare_reclaim};

    #[test]
    fn fork_network_reclaim_allows_paused_and_running_rejects_exited() {
        use sandbox_runtime::LoadedSnapshotState;
        assert!(super::fork_network_reclaim_state_allowed(
            LoadedSnapshotState::Paused
        ));
        assert!(super::fork_network_reclaim_state_allowed(
            LoadedSnapshotState::Running
        ));
        assert!(!super::fork_network_reclaim_state_allowed(
            LoadedSnapshotState::Exited
        ));
    }

    #[test]
    fn classify_create_prepare_reclaim_covers_all_five_outcomes() {
        assert_eq!(
            classify_create_prepare_reclaim(Err(true)),
            CreatePrepareReclaim::ReclaimUnlaunched
        );
        assert_eq!(
            classify_create_prepare_reclaim(Err(false)),
            CreatePrepareReclaim::PropagateError
        );
        assert_eq!(
            classify_create_prepare_reclaim(Ok(&VmState::Stopped)),
            CreatePrepareReclaim::ReclaimStopped
        );
        assert_eq!(
            classify_create_prepare_reclaim(Ok(&VmState::Starting)),
            CreatePrepareReclaim::StopAndReclaimStopped
        );
        assert_eq!(
            classify_create_prepare_reclaim(Ok(&VmState::VmmRunning)),
            CreatePrepareReclaim::KeepForObserve
        );
        assert_eq!(
            classify_create_prepare_reclaim(Ok(&VmState::ApiUnavailable)),
            CreatePrepareReclaim::KeepForObserve
        );
    }
}
