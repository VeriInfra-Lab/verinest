//! Mutations and their adjacent original physical preconditions.
use super::{
    Duration, ENVD_URL, Fence, File, HostObservation, HotFanoutTemplate, Instant, LinuxWorker,
    NodeResult, Observation, ObservedResult, RuntimeError, SlotBinding, Stdio, UnknownReason,
    VmState, WorkAction, WorkOutcome, WorkReceipt, WorkerTransportError, check_trusted_path, core,
    decisions, fence_can_advance, fs, node_staging, thread,
};
#[path = "initial_listener.rs"]
mod initial_listener;
use initial_listener::InitialBinding;
use sandproof_controller_service::application::fault::{FaultContext, FaultRecord, FaultStage};
use std::{
    error::Error,
    fmt::{self, Write as _},
    io::{self, Read as _, Write},
    time::{SystemTime, UNIX_EPOCH},
};

fn generate_entropy_seed_hex() -> NodeResult<String> {
    let mut bytes = [0_u8; 32];
    let mut urandom = File::open("/dev/urandom")?;
    urandom.read_exact(&mut bytes)?;
    let mut hex = String::with_capacity(64);
    for byte in bytes {
        let _ = write!(hex, "{byte:02x}");
    }
    Ok(hex)
}

fn current_unix_ms() -> NodeResult<u64> {
    let duration = SystemTime::now().duration_since(UNIX_EPOCH)?;
    Ok(u64::try_from(duration.as_millis())?)
}

const DONOR_PROBE: &[u8] = br#"{"operation":"probe"}"#;
const DONOR_ATTEMPT: Duration = Duration::from_secs(2);
const DONOR_POLL: Duration = Duration::from_millis(100);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ActivationCheck {
    ActionIdentity,
    Fence,
    SlotBinding,
    RunningVm,
    GuestCredential,
    EnvdHealth,
    EnvdInit,
    EnvdFileAccess,
    TemplatePin,
    DonorProbe,
    InitialRuntime,
    WorkspaceRegistration,
    TemplateStartup,
    SourceIdentity,
}

#[derive(Debug)]
struct ActivationFault {
    check: ActivationCheck,
    source: Box<dyn Error>,
    guest_http_status: Option<u16>,
}

impl fmt::Display for ActivationFault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "guest activation check failed: {:?}", self.check)
    }
}

impl Error for ActivationFault {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        Some(self.source.as_ref())
    }
}

pub(super) trait ActivationResult<T> {
    fn during(self, check: ActivationCheck) -> NodeResult<T>;
}

impl<T, E: Into<Box<dyn Error>>> ActivationResult<T> for Result<T, E> {
    fn during(self, check: ActivationCheck) -> NodeResult<T> {
        self.map_err(|source| activation_error(check, source.into()))
    }
}

pub(super) fn activation_error(check: ActivationCheck, source: Box<dyn Error>) -> Box<dyn Error> {
    Box::new(ActivationFault {
        check,
        source,
        guest_http_status: None,
    })
}

pub(super) fn guest_status_error(check: ActivationCheck, status: &str) -> Box<dyn Error> {
    let guest_http_status = status
        .parse::<u16>()
        .ok()
        .filter(|code| status.len() == 3 && (100..=599).contains(code));
    Box::new(ActivationFault {
        check,
        source: "guest HTTP check failed".into(),
        guest_http_status,
    })
}

pub(crate) fn emit_work_fault(
    stage: FaultStage,
    context: FaultContext,
    error: &(dyn Error + 'static),
) -> FaultRecord {
    let record = crate::fault::project(stage, context, error);
    if let Some(activation) = error.downcast_ref::<ActivationFault>() {
        let _ = write_activation_fault(std::io::stderr().lock(), &record, activation);
    } else {
        record.emit();
    }
    record
}

fn write_activation_fault(
    mut output: impl Write,
    record: &FaultRecord,
    activation: &ActivationFault,
) -> std::io::Result<()> {
    writeln!(
        output,
        "{record} activation_check={:?} guest_http_status={:?}",
        activation.check, activation.guest_http_status
    )
}

/// One execution's receipt and payload-free diagnostic. No shared error slot is
/// overwritten when independent sandboxes execute concurrently.
#[derive(Debug)]
pub struct ExecutionReport {
    pub receipt: WorkReceipt<HostObservation>,
    pub diagnostic: Option<sandproof_controller_service::application::fault::FaultRecord>,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct HotCheckpointReply {
    status: String,
    checkpoint_id: String,
    max_branches: u8,
}

fn require_hot_checkpoint(reply: &[u8], pin: &HotFanoutTemplate) -> NodeResult<()> {
    let checkpoint: HotCheckpointReply = serde_json::from_slice(reply)?;
    if checkpoint.status != "checkpoint_ready"
        || checkpoint.checkpoint_id != pin.checkpoint_id
        || checkpoint.max_branches != pin.max_branches
    {
        return Err(RuntimeError::IdentityMismatch("approved hot fan-out checkpoint").into());
    }
    Ok(())
}

fn startup_remaining(deadline: Instant) -> NodeResult<Duration> {
    let remaining = deadline.saturating_duration_since(Instant::now());
    if remaining.is_zero() {
        return Err(RuntimeError::TimedOut("original checkpoint Create deadline").into());
    }
    Ok(remaining)
}

fn wait_for_original_donor(
    pin: &HotFanoutTemplate,
    deadline: Instant,
    mut probe: impl FnMut(Duration) -> NodeResult<Vec<u8>>,
) -> NodeResult<()> {
    loop {
        match probe(startup_remaining(deadline)?.min(DONOR_ATTEMPT)) {
            Ok(reply) => {
                startup_remaining(deadline)?;
                return require_hot_checkpoint(&reply, pin);
            }
            Err(error)
                if matches!(
                    error.downcast_ref::<RuntimeError>(),
                    Some(RuntimeError::Io(io))
                        if matches!(io.kind(), io::ErrorKind::UnexpectedEof
                            | io::ErrorKind::ConnectionRefused
                            | io::ErrorKind::ConnectionReset
                            | io::ErrorKind::WouldBlock
                            | io::ErrorKind::TimedOut)
                ) =>
            {
                thread::sleep(startup_remaining(deadline)?.min(DONOR_POLL));
            }
            Err(error) => return Err(error),
        }
    }
}

impl LinuxWorker {
    /// Execute one already claimed action. Any physical uncertainty becomes an
    /// Unknown receipt, never a fabricated success or an automatic retry.
    /// The caller coordinates actions for the same sandbox; sharing this worker
    /// does not grant permission to execute a second action for that sandbox.
    /// # Errors
    /// The current in-process worker transport is infallible; the result type
    /// remains aligned with the controller's fallible worker interface.
    pub fn execute(
        &self,
        action: &WorkAction<core::EffectId>,
    ) -> Result<WorkReceipt<HostObservation>, WorkerTransportError> {
        Ok(self.execute_diagnosed(action).receipt)
    }

    /// Execute through the same physical path and return this call's diagnostic.
    /// A diagnostic reports uncertainty, never permission to repeat an effect.
    #[must_use]
    pub fn execute_diagnosed(&self, action: &WorkAction<core::EffectId>) -> ExecutionReport {
        self.execute_diagnosed_with_capture(action, None, None)
    }

    pub(crate) fn execute_diagnosed_with_capture(
        &self,
        action: &WorkAction<core::EffectId>,
        capture_profile: Option<&super::ProtectedCaptureProfile>,
        host_epoch_source: Option<&crate::ProtectedHostEpochSource>,
    ) -> ExecutionReport {
        let (outcome, diagnostic) =
            match self.perform_with_capture(action, capture_profile, host_epoch_source) {
                Ok(evidence) => (WorkOutcome::ObservedSuccess(evidence), None),
                Err(error) => {
                    let fault = emit_work_fault(
                        sandproof_controller_service::application::fault::FaultStage::Execute,
                        sandproof_controller_service::application::fault::FaultContext::action(
                            action,
                        ),
                        error.as_ref(),
                    );
                    (
                        WorkOutcome::Unknown {
                            reason: UnknownReason::ObservationUnavailable,
                            last_observation: None,
                        },
                        Some(fault),
                    )
                }
            };
        ExecutionReport {
            receipt: WorkReceipt {
                identity: action.identity.clone(),
                outcome,
            },
            diagnostic,
        }
    }

    pub(super) fn perform(
        &self,
        action: &WorkAction<core::EffectId>,
    ) -> NodeResult<HostObservation> {
        self.perform_with_capture(action, None, None)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "closed V1 command dispatch keeps each physical precondition adjacent to its exact observation"
    )]
    pub(super) fn perform_with_capture(
        &self,
        action: &WorkAction<core::EffectId>,
        capture_profile: Option<&super::ProtectedCaptureProfile>,
        host_epoch_source: Option<&crate::ProtectedHostEpochSource>,
    ) -> NodeResult<HostObservation> {
        let command = action.command.command();
        if matches!(command, core::Command::ActivateVm { .. }) {
            self.validate_action(action)
                .during(ActivationCheck::ActionIdentity)?;
        } else {
            self.validate_action(action)?;
        }
        let result = match command {
            core::Command::InstallFence {
                sandbox,
                epoch,
                terminal,
            } => {
                let path = self.fence_path(*sandbox);
                let next = Fence {
                    epoch: *epoch,
                    terminal: *terminal,
                };
                if path.exists() {
                    let prior = self.fence(*sandbox)?;
                    if !fence_can_advance(prior, next) {
                        return Err("stale or reopened host fence".into());
                    }
                    if prior == next {
                        Self::sync_node_record(&path)?;
                    } else {
                        self.replace_node_json(&path, &next)?;
                    }
                } else {
                    self.write_node_json(&path, &next)?;
                }
                ObservedResult::Fence(self.fence(*sandbox)?)
            }
            core::Command::PrepareVm {
                sandbox,
                epoch,
                generation,
                vm,
                slot,
                source,
            } => {
                if source.is_some() {
                    return Err("snapshot restore is outside V1".into());
                }
                let secret = self.secret(*sandbox, *generation)?;
                if secret.restore_target.is_some() {
                    return Err("restored credential cannot authorize a cold boot".into());
                }
                if let Some(fork_target) = secret.fork_target.as_ref() {
                    self.prepare_fork_vm(
                        action,
                        *sandbox,
                        *epoch,
                        *generation,
                        *vm,
                        *slot,
                        &secret,
                        fork_target,
                        capture_profile,
                        host_epoch_source,
                    )?
                } else {
                    let hot_parent = self.require_hot_fanout_pin(&secret)?;
                    let template = secret.template.as_ref();
                    if let Some(template) = template {
                        self.validate_template(template)?;
                    }
                    self.vm_uid(*vm)?;
                    self.require_fence(*sandbox, *epoch, false)?;
                    let binding = SlotBinding {
                        owner: action.identity.owner.clone(),
                        sandbox: *sandbox,
                        generation: *generation,
                        vm: *vm,
                        slot: *slot,
                    };
                    self.write_node_json(&self.slot_path(*slot), &binding)?;
                    let runtime = self.runtime(*sandbox, *vm)?;
                    let name = self.vm_name(*vm);
                    let (resolved_template_dir, inspection, mut verified_bundle) = match (
                        hot_parent.is_some(),
                        self.config.template_snapshot_dir.as_deref(),
                    ) {
                        (false, Some(base_template_dir)) => {
                            let (req_vcpus, req_mem_mib, req_kernel_sha256, req_rootfs_sha256) =
                                self.requested_template_spec(template)?;
                            let resolved = sandbox_runtime::resolve_template_snapshot_dir(
                                base_template_dir,
                                req_vcpus,
                                req_mem_mib,
                                &req_kernel_sha256,
                                &req_rootfs_sha256,
                            );
                            if let Some(ref resolved_dir) = resolved {
                                match sandbox_runtime::open_and_inspect_template_snapshot_bundle_cached(
                                    resolved_dir,
                                    0,
                                    req_vcpus,
                                    req_mem_mib,
                                    &req_kernel_sha256,
                                    &req_rootfs_sha256,
                                    &self.cached_template_bundle,
                                ) {
                                    Ok(bundle) => {
                                        let info = bundle.inspection();
                                        (resolved, Some(info), Some(bundle))
                                    }
                                    Err(_) => (
                                        resolved,
                                        Some(sandbox_runtime::TemplateBundleInspection::failed()),
                                        None,
                                    ),
                                }
                            } else {
                                (None, None, None)
                            }
                        }
                        _ => (None, None, None),
                    };
                    let load_timeout = derive_template_load_timeout(
                        template.map_or(self.config.memory_mib, |t| t.resources.memory_mib),
                        self.config.bounded_host.maintenance.max_host_slots,
                    );
                    prepare_vm_launch(
                        hot_parent,
                        resolved_template_dir.as_deref(),
                        inspection,
                        self.config.enable_memory_diff,
                        || {
                            let template = template.ok_or("missing sealed hot fan-out template")?;
                            Ok(runtime.launch_hot_fanout_verified(&name, |disk| {
                                self.verify_cold_rootfs(&template.rootfs, disk)
                            })?)
                        },
                        |_template_dir, track_dirty_pages| {
                            let bundle = verified_bundle
                                .take()
                                .ok_or("missing verified template bundle for fast create")?;
                            let started = Instant::now();
                            if let Some(layout) = self.snapshot_layout()
                                && let Err(err) =
                                    runtime.ensure_template_merkle_leaves(&bundle, &layout)
                            {
                                eprintln!(
                                    "[sandproof-warn] stage=ensure_template_merkle_leaves vm={name} error={err}"
                                );
                            }
                            let claimed_guard = std::cell::RefCell::new(
                                super::prewarm_pool::ClaimedPrewarmShellGuard::new(
                                    &self.prewarm_pool,
                                ),
                            );
                            let prewarmed = std::cell::Cell::new(false);
                            let planned_shell_id = self.prewarm_pool.reserve_ready_shell_id();
                            claimed_guard
                                .borrow_mut()
                                .set_reserved(planned_shell_id.clone());
                            let result = runtime
                                .create_from_verified_template_snapshot_with_prewarm_intent_released(
                                    &name,
                                    &bundle,
                                    None,
                                    track_dirty_pages,
                                    true,
                                    load_timeout,
                                    planned_shell_id.clone(),
                                    || {
                                        let shell = planned_shell_id.as_deref().and_then(|id| {
                                            self.prewarm_pool.claim_prewarm_shell_by_id(id)
                                        });
                                        let handoff = shell.as_ref().map(|shell| {
                                            sandbox_runtime::PrewarmedNetworkHandoff {
                                                source_netns: shell.netns_name.clone(),
                                                expected_inode: shell.netns_inode,
                                                expected_device: shell.netns_device,
                                            }
                                        });
                                        if handoff.is_some() {
                                            prewarmed.set(true);
                                        }
                                        claimed_guard.borrow_mut().set(shell);
                                        handoff
                                    },
                                    || {
                                        claimed_guard.borrow_mut().release();
                                    },
                                );
                            claimed_guard.borrow_mut().release();
                            drop(claimed_guard);
                            match result {
                                Ok(loaded) => {
                                    if sandbox_runtime::timing_log_enabled() {
                                        eprintln!(
                                            "[sandproof-timing] stage=prepare_template vm={name} prewarmed={} elapsed_ms={:.3}",
                                            prewarmed.get(),
                                            started.elapsed().as_secs_f64() * 1_000.0
                                        );
                                    }
                                    Ok(loaded)
                                }
                                Err(err) => Err(err.into()),
                            }
                        },
                        || {
                            Ok(runtime.launch_verified(&name, |disk| match template {
                                Some(template) => self.verify_cold_rootfs(&template.rootfs, disk),
                                None => Ok(()),
                            })?)
                        },
                        |observation| self.source_boot_id(*sandbox, *vm, observation),
                    )?
                }
            }
            core::Command::AbortPrepare {
                sandbox,
                epoch,
                generation,
                vm,
                slot,
            } => {
                self.require_fence(*sandbox, *epoch, true)?;
                self.ensure_prepare_slot(
                    &action.identity.owner,
                    *sandbox,
                    *generation,
                    *vm,
                    *slot,
                )?;
                let name = self.vm_name(*vm);
                let runtime = self.runtime(*sandbox, *vm)?;
                match runtime.observe(&name) {
                    Err(RuntimeError::MissingRecord) => {
                        self.reclaim_aborted_prepare(*sandbox, *generation, *vm, *slot)?;
                    }
                    Ok(Observation {
                        state: VmState::Stopped,
                        ..
                    }) => {
                        self.reclaim_stopped_prepare(*sandbox, *generation, *vm, *slot)?;
                    }
                    Ok(_) => {
                        // Runtime::stop uses a pidfd and the durable process
                        // start identity; no name-only or PID-only signal.
                        if runtime.stop(&name)?.state != VmState::Stopped {
                            return Err("exact VM exit not observed".into());
                        }
                        self.reclaim_stopped_prepare(*sandbox, *generation, *vm, *slot)?;
                    }
                    Err(error) => return Err(error.into()),
                }
                self.observe_aborted_prepare(*sandbox, *epoch, *generation, *vm, *slot)?
            }
            core::Command::ConfigureNetwork {
                sandbox,
                epoch,
                generation,
                vm,
                slot,
                policy,
            } => {
                self.require_fence(*sandbox, *epoch, false)?;
                self.require_slot(*sandbox, *generation, *vm, *slot)?;
                if let Some(fork_target) = self.secret(*sandbox, *generation)?.fork_target {
                    let runtime = self.runtime(*sandbox, *vm)?;
                    let name = self.vm_name(*vm);
                    let manifest = *fork_target.manifest_digest.as_bytes();
                    let work_digest = *fork_target.work_binding.as_bytes();
                    let before = runtime.observe_loaded_snapshot(&name, manifest, work_digest)?;
                    if before.state != sandbox_runtime::LoadedSnapshotState::Paused {
                        return Err("fork network configuration requires paused candidate".into());
                    }
                    if !matches!(policy, core::NetworkPolicy::DenyAll) {
                        runtime.configure_ipv4_uplink(&name, policy)?;
                    }
                    let observed = self.observe_network_after_candidate(
                        *sandbox,
                        *generation,
                        *vm,
                        *slot,
                        policy,
                    )?;
                    let after = runtime.observe_loaded_snapshot(&name, manifest, work_digest)?;
                    if after != before {
                        return Err("fork candidate changed while configuring network".into());
                    }
                    observed
                } else {
                    self.running(*sandbox, *vm)?;
                    if !matches!(policy, core::NetworkPolicy::DenyAll) {
                        self.runtime(*sandbox, *vm)?
                            .configure_ipv4_uplink(&self.vm_name(*vm), policy)?;
                    }
                    self.observe_network(*sandbox, *epoch, *generation, *vm, *slot, policy)?
                }
            }
            core::Command::ApplyFilePolicy {
                sandbox,
                epoch,
                generation,
                policy,
                ..
            } => self.observe_file_policy(*sandbox, *epoch, *generation, *policy)?,
            core::Command::ActivateVm {
                sandbox,
                epoch,
                generation,
                vm,
            } => {
                let after = self.complete_guest_activation(*sandbox, *epoch, *generation, *vm)?;
                ObservedResult::Activated {
                    pid: after.pid,
                    start_ticks: after.start_time_ticks,
                    boot_id: self
                        .source_boot_id(*sandbox, *vm, &after)
                        .during(ActivationCheck::SourceIdentity)?,
                    branch_install: None,
                }
            }
            core::Command::StopVm {
                sandbox,
                epoch,
                generation,
                vm,
            } => {
                self.require_fence(*sandbox, *epoch, true)?;
                if self.vm_for_workspace(*sandbox, *generation)? != *vm {
                    return Err("stop VM binding mismatch".into());
                }
                let observation = self.runtime(*sandbox, *vm)?.stop(&self.vm_name(*vm))?;
                if observation.state != VmState::Stopped {
                    return Err("VM stop not observed".into());
                }
                ObservedResult::Stopped {
                    pid: observation.pid,
                    start_ticks: observation.start_time_ticks,
                }
            }
            core::Command::CleanupVm { .. } => {
                self.reclaim_incomplete_cleanup(action)?;
                ObservedResult::VmCleaned
            }
            core::Command::CleanupSlot {
                sandbox,
                generation,
                slot,
            } => self.observe_closed_slot(*sandbox, *generation, *slot)?,
            _ => return Err("command is outside the V1 host executor".into()),
        };
        Ok(HostObservation {
            resource: action.identity.resource.clone(),
            command: command.clone(),
            result,
        })
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "checks full fork compatibility across identity, template, profile, and epoch source"
    )]
    fn check_fork_target_compatibility(
        &self,
        sandbox: core::SandboxId,
        epoch: core::Epoch,
        vm: core::VmId,
        secret: &super::GuestSecret,
        fork_target: &sandproof_controller_service::capture::ForkLaunchTarget,
        profile: &super::ProtectedCaptureProfile,
        provider: &crate::ProtectedHostEpochSource,
    ) -> NodeResult<sandbox_runtime::Runtime> {
        if secret.restore_target.is_some()
            || secret.hot_fanout.is_some()
            || self.require_hot_fanout_pin(secret)?.is_some()
        {
            return Err("fork launch target forbids restore and hot fan-out pins".into());
        }
        let template = secret
            .boot_template()?
            .ok_or("fork launch target requires sealed template binding")?;
        self.validate_template(&template)?;
        self.vm_uid(vm)?;
        self.require_fence(sandbox, epoch, false)?;
        let request_memory_mib = template.resources.memory_mib;
        if !fork_memory_compatible(
            request_memory_mib,
            fork_target.work.memory_bytes,
            profile.memory_max,
        ) || fork_target.work.pause.node != *profile.epoch.node()
            || !fork_target.work.valid()
            || fork_target.committed().branch_freeze().is_some()
        {
            return Err("fork target violates protected Mode 1 capture compatibility".into());
        }
        provider.observe_original(
            profile.epoch.node(),
            profile.epoch.registration(),
            self.host_bootstrap_inputs(),
        )?;
        let expected_tool = provider.original_tool_digest(
            profile.epoch.node(),
            profile.epoch.registration(),
            self.host_bootstrap_inputs(),
        )?;
        let runtime = self.runtime(sandbox, vm)?;
        let expected_devices = runtime.boot_plan_digest()?;
        let expected_compatibility = super::full_capture::expected_compatibility(
            &template,
            expected_devices,
            expected_tool,
            profile.epoch.registration().policy,
        )?;
        if fork_target.work.compatibility != expected_compatibility {
            return Err(
                "fork target compatibility differs from sealed template and protected host registration"
                    .into(),
            );
        }
        Ok(runtime)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "fork prepare binds explicit action, slot, secret, and host capture profile"
    )]
    fn prepare_fork_vm(
        &self,
        action: &WorkAction<core::EffectId>,
        sandbox: core::SandboxId,
        epoch: core::Epoch,
        generation: core::Generation,
        vm: core::VmId,
        slot: core::NetSlotId,
        secret: &super::GuestSecret,
        fork_target: &sandproof_controller_service::capture::ForkLaunchTarget,
        capture_profile: Option<&super::ProtectedCaptureProfile>,
        host_epoch_source: Option<&crate::ProtectedHostEpochSource>,
    ) -> NodeResult<ObservedResult> {
        let t_start = Instant::now();
        let profile = capture_profile.ok_or("fork prepare requires protected capture profile")?;
        let provider =
            host_epoch_source.ok_or("fork prepare requires protected host epoch source")?;
        let runtime = self.check_fork_target_compatibility(
            sandbox,
            epoch,
            vm,
            secret,
            fork_target,
            profile,
            provider,
        )?;
        let validate_ms = t_start.elapsed().as_secs_f64() * 1_000.0;
        let t_bundle = Instant::now();
        let stored =
            super::full_capture::observe_committed_capture(profile, &fork_target.committed())?;
        let observe_bundle_ms = t_bundle.elapsed().as_secs_f64() * 1_000.0;
        let binding = SlotBinding {
            owner: action.identity.owner.clone(),
            sandbox,
            generation,
            vm,
            slot,
        };
        let t_slot = Instant::now();
        self.write_node_json(&self.slot_path(slot), &binding)?;
        let write_slot_ms = t_slot.elapsed().as_secs_f64() * 1_000.0;
        let name = self.vm_name(vm);
        let started = Instant::now();
        let (loaded, prewarmed) = super::restore::load_restore_with_prewarm(
            &self.prewarm_pool,
            |prewarm_shell_id, claim, release| {
                runtime.load_paused_snapshot_with_prewarm_intent_released(
                    &name,
                    stored.bundle(),
                    &profile.layout,
                    *fork_target.manifest_digest.as_bytes(),
                    *fork_target.work_binding.as_bytes(),
                    sandbox_runtime::SnapshotRestoreOptions {
                        timeout: profile.api_timeout,
                        // Fork children restore onto independent private XFS
                        // FICLONE memory backing (0o400, nlink == 1), matching
                        // `restore_prepare`, so they inherit
                        // `self.config.enable_memory_diff` to enable
                        // `CaptureKind::Diff` + `FIEMAP` incremental Merkle4M
                        // reuse on chained `Fork -> pause()`.
                        track_dirty_pages: self.config.enable_memory_diff,
                        protected_boot_plan: None,
                    },
                    prewarm_shell_id,
                    claim,
                    release,
                )
            },
        )?;
        let fork_prepare_ms = started.elapsed().as_secs_f64() * 1_000.0;
        if sandbox_runtime::timing_log_enabled() {
            eprintln!(
                "[sandproof-timing] stage=fork_prepare vm={name} prewarmed={prewarmed} elapsed_ms={fork_prepare_ms:.3}"
            );
            eprintln!(
                "[sandproof-timing] stage=prepare_fork_vm vm={name} prewarmed={prewarmed} validate_ms={validate_ms:.3} observe_bundle_ms={observe_bundle_ms:.3} write_slot_ms={write_slot_ms:.3} fork_prepare_ms={fork_prepare_ms:.3}"
            );
        }
        Ok(ObservedResult::Prepared {
            pid: loaded.process.pid,
            start_ticks: loaded.process.start_time_ticks,
            boot_id: loaded.process.boot_id,
        })
    }

    pub(crate) fn is_fork_prepare(&self, action: &WorkAction<core::EffectId>) -> bool {
        let core::Command::PrepareVm {
            sandbox,
            generation,
            source: None,
            ..
        } = *action.command.command()
        else {
            return false;
        };
        self.has_secret_record(sandbox, generation).unwrap_or(false)
            && self
                .secret(sandbox, generation)
                .ok()
                .is_some_and(|secret| secret.fork_target.is_some())
    }

    #[allow(clippy::too_many_lines)]
    pub(crate) fn continue_unlaunched_fork_prepare(
        &self,
        provider: &crate::ProtectedHostEpochSource,
        profile: &super::ProtectedCaptureProfile,
        action: &WorkAction<core::EffectId>,
    ) -> NodeResult<HostObservation> {
        let core::Command::PrepareVm {
            sandbox,
            epoch,
            generation,
            vm,
            slot,
            source: None,
        } = *action.command.command()
        else {
            return Err("unlaunched fork continue requires PrepareVm without source".into());
        };
        self.validate_action(action)?;
        self.require_fence(sandbox, epoch, false)?;
        let secret = self.secret(sandbox, generation)?;
        let fork_target = secret
            .fork_target
            .as_ref()
            .ok_or("fork prepare continue requires fork_target")?;
        let runtime = self.check_fork_target_compatibility(
            sandbox,
            epoch,
            vm,
            &secret,
            fork_target,
            profile,
            provider,
        )?;
        let slot_path = self.slot_path(slot);
        let slot_existed = match fs::symlink_metadata(&slot_path) {
            Ok(_) => {
                Self::sync_node_record(&slot_path)?;
                self.require_slot(sandbox, generation, vm, slot)?;
                if self.slot(slot)?.owner != action.identity.owner {
                    return Err("fork prepare slot owner mismatch".into());
                }
                true
            }
            Err(error) if error.kind() == io::ErrorKind::NotFound => {
                // Check only this (sandbox, generation, vm, slot) binding rather
                // than calling self.inventory(), which acquires helper gates
                // across unrelated occupied slots and breaks 64-way concurrency.
                self.require_no_conflicting_slot_for_prepare(sandbox, generation, vm, slot)?;
                false
            }
            Err(error) => return Err(error.into()),
        };
        let name = self.vm_name(vm);
        let manifest = *fork_target.manifest_digest.as_bytes();
        let work_digest = *fork_target.work_binding.as_bytes();
        let adopt_loaded = |obs: sandbox_runtime::LoadedSnapshotObservation,
                            existed: bool|
         -> NodeResult<ObservedResult> {
            if !matches!(
                obs.state,
                sandbox_runtime::LoadedSnapshotState::Paused
                    | sandbox_runtime::LoadedSnapshotState::Running
            ) {
                return Err("fork candidate state does not prove prepared VM".into());
            }
            if !existed {
                let binding = SlotBinding {
                    owner: action.identity.owner.clone(),
                    sandbox,
                    generation,
                    vm,
                    slot,
                };
                self.write_node_json(&slot_path, &binding)?;
            }
            Ok(ObservedResult::Prepared {
                pid: obs.process.pid,
                start_ticks: obs.process.start_time_ticks,
                boot_id: obs.process.boot_id,
            })
        };
        let result = match runtime.observe_loaded_snapshot(&name, manifest, work_digest) {
            Ok(obs)
                if matches!(
                    obs.state,
                    sandbox_runtime::LoadedSnapshotState::Paused
                        | sandbox_runtime::LoadedSnapshotState::Running
                ) =>
            {
                adopt_loaded(obs, slot_existed)?
            }
            _ => match runtime.reset_unloaded_restore_staging(&name, manifest, work_digest)? {
                sandbox_runtime::UnloadedRestoreCleanup::AlreadyLoaded => {
                    let obs = runtime.observe_loaded_snapshot(&name, manifest, work_digest)?;
                    adopt_loaded(obs, slot_existed)?
                }
                sandbox_runtime::UnloadedRestoreCleanup::ReadyToLoad => {
                    if slot_existed {
                        {
                            let _guard = self
                                .node_state_lock
                                .write()
                                .unwrap_or_else(std::sync::PoisonError::into_inner);
                            fs::remove_file(&slot_path)?;
                        }
                        File::open(slot_path.parent().ok_or("slot parent")?)?.sync_all()?;
                    }
                    self.require_fence(sandbox, epoch, false)?;
                    self.prepare_fork_vm(
                        action,
                        sandbox,
                        epoch,
                        generation,
                        vm,
                        slot,
                        &secret,
                        fork_target,
                        Some(profile),
                        Some(provider),
                    )?
                }
            },
        };
        self.require_fence(sandbox, epoch, false)?;
        self.validate_action(action)?;
        Ok(HostObservation {
            resource: action.identity.resource.clone(),
            command: action.command.command().clone(),
            result,
        })
    }

    pub(super) fn complete_guest_activation(
        &self,
        sandbox: core::SandboxId,
        epoch: core::Epoch,
        generation: core::Generation,
        vm: core::VmId,
    ) -> NodeResult<Observation> {
        self.require_fence(sandbox, epoch, false)
            .during(ActivationCheck::Fence)?;
        let binding = self
            .binding_for_workspace(sandbox, generation)
            .during(ActivationCheck::SlotBinding)?;
        if binding.vm != vm {
            return Err(activation_error(
                ActivationCheck::SlotBinding,
                "activation VM binding mismatch".into(),
            ));
        }
        let secret = self
            .secret_for_vm(sandbox, vm)
            .during(ActivationCheck::GuestCredential)?;
        if let Some(fork_target) = secret.fork_target.as_ref() {
            let t_pre = Instant::now();
            let name = self.vm_name(vm);
            let runtime = self
                .runtime(sandbox, vm)
                .during(ActivationCheck::SourceIdentity)?;
            let manifest = *fork_target.manifest_digest.as_bytes();
            let work_digest = *fork_target.work_binding.as_bytes();
            let pre_obs_ms = t_pre.elapsed().as_secs_f64() * 1_000.0;
            let t_act_vm = Instant::now();
            let activated = runtime
                .activate_loaded_snapshot_verified(&name, manifest, work_digest)
                .during(ActivationCheck::RunningVm)?;
            if activated.state != sandbox_runtime::LoadedSnapshotState::Running {
                return Err(activation_error(
                    ActivationCheck::SourceIdentity,
                    "fork activation changed its original candidate".into(),
                ));
            }
            let activate_vm_ms = t_act_vm.elapsed().as_secs_f64() * 1_000.0;
            // RAM already holds parent state; rotate guest identity/token and
            // skip start_template_once.
            let t_guest = Instant::now();
            self.initialize_guest_authorization(&name, &secret)?;
            let activate_guest_ms = t_guest.elapsed().as_secs_f64() * 1_000.0;
            let t_post = Instant::now();
            let after = runtime
                .observe_loaded_snapshot(&name, manifest, work_digest)
                .during(ActivationCheck::RunningVm)?;
            let post_obs_ms = t_post.elapsed().as_secs_f64() * 1_000.0;
            if after.process != activated.process
                || after.state != sandbox_runtime::LoadedSnapshotState::Running
            {
                return Err(activation_error(
                    ActivationCheck::RunningVm,
                    "VM changed while activating forked guest service".into(),
                ));
            }
            if sandbox_runtime::timing_log_enabled() {
                eprintln!(
                    "[sandproof-timing] stage=complete_fork_activation vm={name} pre_obs_ms={pre_obs_ms:.3} activate_vm_ms={activate_vm_ms:.3} activate_guest_ms={activate_guest_ms:.3} post_obs_ms={post_obs_ms:.3}"
                );
            }
            return Ok(Observation {
                resource_id: name,
                pid: after.process.pid,
                start_time_ticks: after.process.start_time_ticks,
                state: VmState::VmmRunning,
            });
        }
        let before = self
            .running(sandbox, vm)
            .during(ActivationCheck::RunningVm)?;
        self.initialize_guest(&binding, epoch)?;
        self.start_template_once(sandbox, vm, &before)
            .during(ActivationCheck::TemplateStartup)?;
        let after = self
            .running(sandbox, vm)
            .during(ActivationCheck::RunningVm)?;
        if !decisions::process_identity_matches(&before, &after) {
            return Err(activation_error(
                ActivationCheck::SourceIdentity,
                "VM changed while initializing guest service".into(),
            ));
        }
        Ok(after)
    }

    fn initialize_guest(&self, binding: &SlotBinding, epoch: core::Epoch) -> NodeResult<()> {
        let name = self.vm_name(binding.vm);
        let secret = self
            .secret_for_vm(binding.sandbox, binding.vm)
            .during(ActivationCheck::GuestCredential)?;
        if secret.restore_target.is_some() {
            return Err("restored credential cannot initialize a cold workspace".into());
        }
        self.initialize_guest_authorization(&name, &secret)?;
        if let Some(pin) = self
            .require_hot_fanout_pin(&secret)
            .during(ActivationCheck::TemplatePin)?
        {
            let runtime = self
                .runtime(binding.sandbox, binding.vm)
                .during(ActivationCheck::SourceIdentity)?;
            let identity = runtime
                .source_process_identity(&name)
                .during(ActivationCheck::SourceIdentity)?;
            if pin.checkpoint_bootstrap {
                let deadline = Self::checkpoint_startup_deadline(&secret)
                    .during(ActivationCheck::DonorProbe)?;
                let exchange = |request: &[u8], timeout: Duration| -> NodeResult<Vec<u8>> {
                    self.require_fence(binding.sandbox, epoch, false)?;
                    if self.binding_for_workspace(binding.sandbox, binding.generation)? != *binding
                        || self.require_hot_fanout_pin(
                            &self.secret(binding.sandbox, binding.generation)?,
                        )? != Some(pin)
                    {
                        return Err(RuntimeError::IdentityMismatch(
                            "original checkpoint slot or pin changed",
                        )
                        .into());
                    }
                    Ok(runtime.exchange_hot_fanout_control(
                        &name,
                        &identity,
                        request,
                        timeout.min(startup_remaining(deadline)?),
                    )?)
                };
                wait_for_original_donor(pin, deadline, |timeout| exchange(DONOR_PROBE, timeout))
                    .during(ActivationCheck::DonorProbe)?;
                let initial = Self::initial_binding(&name, binding.generation, pin)
                    .during(ActivationCheck::InitialRuntime)?;
                // The protected registration may start its original unit.
                let exchange = |request: &[u8]| exchange(request, Duration::from_secs(9));
                initial
                    .confirm(true, exchange)
                    .during(ActivationCheck::InitialRuntime)?;
                Self::confirm_workspace(&initial, &secret, pin, true, exchange)
                    .during(ActivationCheck::WorkspaceRegistration)?;
            } else {
                let reply = runtime
                    .exchange_hot_fanout_control(&name, &identity, DONOR_PROBE, DONOR_ATTEMPT)
                    .during(ActivationCheck::DonorProbe)?;
                require_hot_checkpoint(&reply, pin).during(ActivationCheck::DonorProbe)?;
            }
        }
        Ok(())
    }

    fn checkpoint_startup_deadline(secret: &super::GuestSecret) -> NodeResult<Instant> {
        let deadline_ms = secret
            .workspace
            .as_ref()
            .and_then(|workspace| workspace.startup_deadline_ms)
            .ok_or("original checkpoint Create deadline is missing")?;
        let monotonic = Instant::now();
        let now = SystemTime::now().duration_since(UNIX_EPOCH)?;
        let remaining = Duration::from_millis(deadline_ms.get())
            .checked_sub(now)
            .filter(|remaining| !remaining.is_zero())
            .ok_or(RuntimeError::TimedOut(
                "original checkpoint Create deadline",
            ))?;
        monotonic
            .checked_add(remaining)
            .ok_or_else(|| "original checkpoint Create deadline exceeds clock range".into())
    }

    // Continuation checks a pre-existing listener without binding a new identity.
    pub(super) fn verify_guest_checkpoint_control(
        &self,
        runtime: &sandbox_runtime::Runtime,
        name: &str,
        identity: &sandbox_runtime::RuntimeProcessIdentity,
        secret: &super::GuestSecret,
    ) -> NodeResult<()> {
        let Some(pin) = self.require_hot_fanout_pin(secret)? else {
            return Ok(());
        };
        let reply = runtime.observe_checkpoint_control(name, identity)?;
        require_hot_checkpoint(&reply, pin)
    }

    pub(super) fn observe_initial_guest_binding(
        &self,
        binding: &SlotBinding,
        secret: &super::GuestSecret,
        before: &Observation,
    ) -> NodeResult<()> {
        if let Some(pin) = self
            .require_hot_fanout_pin(secret)
            .during(ActivationCheck::TemplatePin)?
            && pin.checkpoint_bootstrap
        {
            let name = self.vm_name(binding.vm);
            let runtime = self
                .runtime(binding.sandbox, binding.vm)
                .during(ActivationCheck::SourceIdentity)?;
            let identity = runtime
                .source_process_identity(&name)
                .during(ActivationCheck::SourceIdentity)?;
            let initial = Self::initial_binding(&name, binding.generation, pin)
                .during(ActivationCheck::InitialRuntime)?;
            let exchange = |request: &[u8]| {
                runtime
                    .exchange_hot_fanout_control(&name, &identity, request, Duration::from_secs(2))
                    .map_err(Into::into)
            };
            initial
                .confirm(false, exchange)
                .during(ActivationCheck::InitialRuntime)?;
            Self::confirm_workspace(&initial, secret, pin, false, exchange)
                .during(ActivationCheck::WorkspaceRegistration)?;
            let after = self
                .running(binding.sandbox, binding.vm)
                .during(ActivationCheck::RunningVm)?;
            if !decisions::process_identity_matches(before, &after) {
                return Err(activation_error(
                    ActivationCheck::SourceIdentity,
                    "VM changed while observing initial guest runtime".into(),
                ));
            }
        }
        Ok(())
    }

    fn initial_binding<'a>(
        name: &'a str,
        generation: core::Generation,
        pin: &'a HotFanoutTemplate,
    ) -> NodeResult<InitialBinding<'a>> {
        Ok(InitialBinding {
            runtime_id: name,
            generation: generation.try_into()?,
            checkpoint_id: &pin.checkpoint_id,
        })
    }

    fn confirm_workspace(
        initial: &InitialBinding<'_>,
        secret: &super::GuestSecret,
        pin: &HotFanoutTemplate,
        may_install: bool,
        exchange: impl FnMut(&[u8]) -> NodeResult<Vec<u8>>,
    ) -> NodeResult<()> {
        initial.confirm_workspace(
            secret
                .workspace
                .as_ref()
                .ok_or("original Create workspace is missing")?,
            pin.checkpoint_scope
                .as_ref()
                .ok_or("protected workspace scope is missing")?,
            may_install,
            exchange,
        )
    }

    pub(super) fn requested_template_spec(
        &self,
        template: Option<&sandproof_controller_service::templates::TemplateBinding>,
    ) -> NodeResult<(u8, u32, String, String)> {
        if let Some(template) = template {
            Ok((
                template.resources.cpu_count,
                template.resources.memory_mib,
                template.kernel.sha256.clone(),
                template.rootfs.sha256.clone(),
            ))
        } else {
            let (kernel_sha256, rootfs_sha256) = self.image_sha256_digests()?;
            Ok((
                self.config.vcpu_count,
                self.config.memory_mib,
                kernel_sha256,
                rootfs_sha256,
            ))
        }
    }

    // Both callers obtain this exact immutable generation record from the
    // original VM binding. Restore keeps the same value for its final check.
    pub(super) fn initialize_guest_authorization(
        &self,
        name: &str,
        secret: &super::GuestSecret,
    ) -> NodeResult<()> {
        let total_started = Instant::now();
        let token = secret.token.clone();
        let env_vars = secret.env_vars.clone();
        let is_fork = secret.fork_target.is_some();
        let startup = secret
            .template
            .as_ref()
            .and_then(|value| value.startup.clone());

        let result = self.activate_guest_keepalive(
            name,
            &secret.token,
            total_started,
            move || -> Result<Vec<u8>, String> {
                let timestamp_unix_ms = current_unix_ms().map_err(|err| err.to_string())?;
                let entropy_seed_hex =
                    generate_entropy_seed_hex().map_err(|err| err.to_string())?;
                let init = if is_fork {
                    crate::startup::fork_init_payload_with_reseed(
                        &token,
                        &env_vars,
                        Some(timestamp_unix_ms),
                        Some(&entropy_seed_hex),
                    )
                } else {
                    crate::startup::init_payload_with_reseed(
                        &token,
                        &env_vars,
                        startup.as_ref(),
                        Some(timestamp_unix_ms),
                        Some(&entropy_seed_hex),
                    )
                };
                serde_json::to_vec(&init).map_err(|err| err.to_string())
            },
            || {
                // A debug-only crash window after envd accepted the request but
                // before the host can record authenticated readiness.
                #[cfg(debug_assertions)]
                if std::env::var("SANDPROOF_TEST_EXIT_AFTER_GUEST_INIT")
                    .ok()
                    .as_deref()
                    == Some("activate_vm")
                {
                    std::process::exit(88);
                }
            },
        );

        let timings = match result {
            Ok(timings) => timings,
            Err(super::guest_transport::ActivateGuestFailure::HttpStatus { stage, status }) => {
                let check = match stage {
                    super::guest_transport::ActivateStage::Health => ActivationCheck::EnvdHealth,
                    super::guest_transport::ActivateStage::Init => ActivationCheck::EnvdInit,
                    super::guest_transport::ActivateStage::FileAccess => {
                        ActivationCheck::EnvdFileAccess
                    }
                };
                return Err(guest_status_error(check, &status));
            }
            Err(super::guest_transport::ActivateGuestFailure::Transport { stage, message }) => {
                let check = match stage {
                    super::guest_transport::ActivateStage::Health => ActivationCheck::EnvdHealth,
                    super::guest_transport::ActivateStage::Init => ActivationCheck::EnvdInit,
                    super::guest_transport::ActivateStage::FileAccess => {
                        ActivationCheck::EnvdFileAccess
                    }
                };
                return Err(activation_error(check, message.into()));
            }
        };

        if sandbox_runtime::timing_log_enabled() {
            eprintln!(
                "[sandproof-timing] stage=activate_guest vm={name} health_polls={} health_ms={:.3} init_ms={:.3} file_ms={:.3} total_ms={:.3}",
                timings.health_polls,
                timings.health_elapsed.as_secs_f64() * 1_000.0,
                timings.init_elapsed.as_secs_f64() * 1_000.0,
                timings.file_elapsed.as_secs_f64() * 1_000.0,
                total_started.elapsed().as_secs_f64() * 1_000.0,
            );
        }
        Ok(())
    }

    pub(super) fn require_guest_file_access(&self, name: &str, token: &str) -> NodeResult<()> {
        let status = self
            .guest_file_status(name, token)
            .during(ActivationCheck::EnvdFileAccess)?;
        if status != "200" {
            return Err(guest_status_error(ActivationCheck::EnvdFileAccess, &status));
        }
        Ok(())
    }

    /// Intent is durable before dispatch. Recovery reuses confirmed dispatch,
    /// never repeats an unknown one. Start confirmation is not app readiness.
    pub(super) fn start_template_once(
        &self,
        sandbox: core::SandboxId,
        vm: core::VmId,
        observation: &Observation,
    ) -> NodeResult<()> {
        let secret = self.secret_for_vm(sandbox, vm)?;
        let Some(template) = secret.template else {
            return Ok(());
        };
        let Some(startup) = &template.startup else {
            return Ok(());
        };
        if startup.argv.is_empty() {
            return Ok(());
        }
        let path = self
            .config
            .state_dir
            .join("startup")
            .join(format!("{}.json", self.vm_name(vm)));
        let mut expected = crate::startup::StartupRecord {
            sandbox: sandbox.0,
            vm: vm.0,
            vmm_pid: observation.pid,
            start_ticks: observation.start_time_ticks,
            template: template.clone(),
            env_vars: secret.env_vars,
            guest_pid: None,
        };
        match fs::symlink_metadata(&path) {
            Ok(_) => {
                check_trusted_path(&path)?;
                Self::sync_node_record(&path)?;
                let stored: crate::startup::StartupRecord =
                    crate::json_file::from_reader(File::open(&path)?)?;
                return stored.confirmed_for(&expected);
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => return Err(error.into()),
        }
        self.write_node_json(&path, &expected)?;
        let pid = self.dispatch_startup(&self.vm_name(vm), &secret.token, startup)?;
        #[cfg(debug_assertions)]
        if std::env::var("SANDPROOF_TEST_EXIT_AFTER_TEMPLATE_START")
            .ok()
            .as_deref()
            == Some("activate_vm")
        {
            std::process::exit(88);
        }
        expected.guest_pid = Some(pid);
        self.replace_node_json(&path, &expected)
    }

    pub(super) fn dispatch_startup(
        &self,
        name: &str,
        token: &str,
        startup: &sandproof_controller_service::templates::TemplateStartup,
    ) -> NodeResult<u32> {
        // Neither the credential nor tenant argv enters host process argv.
        // Bodies are retired by the exact per-incarnation manifest.
        let payload = crate::startup::start_request(startup)?;
        let durable_path = self
            .config
            .state_dir
            .join("startup")
            .join(format!("{name}.request"));
        node_staging::write_with_lock(
            &self.config,
            &durable_path,
            &payload,
            false,
            Some(&self.node_state_lock),
        )?;
        let (gate, mut command) = self.namespace_command(name)?;
        command
            .args([
                "netns",
                "exec",
                name,
                "/usr/bin/curl",
                "-q",
                "--noproxy",
                "*",
                "-fsN",
                "--max-time",
                "5",
                "-K",
                "-",
                "-H",
                "Content-Type: application/connect+json",
                "-H",
                "Connect-Protocol-Version: 1",
                "--data-binary",
            ])
            .arg(format!("@{}", durable_path.display()))
            .arg(format!("{ENVD_URL}/process.Process/Start"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped());
        let mut child = self.spawn_namespace_command(name, &gate, &mut command)?;
        let output = child.exchange_until(
            format!("header = \"X-Access-Token: {token}\"\n").as_bytes(),
            sandbox_runtime::HelperLimits {
                stdout_bytes: 64 * 1024,
                ..sandbox_runtime::HelperLimits::CONTROL
            },
            crate::startup::first_frame_complete,
        )?;
        // envd deliberately detaches child lifetime from the HTTP stream.
        // Close the observation stream; never send a guest termination here.
        // Tracked launch execs curl in the recorded SAME PID; stopping this
        // exact child cannot orphan a supervisor's separate descendant.
        gate.finish_tracked()?;
        crate::startup::read_started(std::io::Cursor::new(output.stdout))
    }
}

fn fork_memory_compatible(
    request_memory_mib: u32,
    fork_memory_bytes: u64,
    profile_memory_max: u64,
) -> bool {
    let Some(expected_memory) = u64::from(request_memory_mib).checked_mul(1_048_576) else {
        return false;
    };
    expected_memory > 0
        && expected_memory <= profile_memory_max
        && fork_memory_bytes == expected_memory
}

/// Derive template `/snapshot/load` timeout from request VM memory and host
/// slot capacity (floor `30s`, ceiling `300s`).
pub(super) fn derive_template_load_timeout(memory_mib: u32, max_host_slots: u64) -> Duration {
    let memory_bonus_secs = u64::from(memory_mib / 1024).saturating_mul(2);
    let slot_bonus_secs = max_host_slots / 8;
    let secs = 30_u64
        .saturating_add(memory_bonus_secs)
        .saturating_add(slot_bonus_secs)
        .min(300);
    Duration::from_secs(secs)
}

#[expect(
    clippy::too_many_arguments,
    reason = "keeps launch selection explicit and testable"
)]
fn prepare_vm_launch(
    hot_parent: Option<&HotFanoutTemplate>,
    template_snapshot_dir: Option<&std::path::Path>,
    inspection: Option<sandbox_runtime::TemplateBundleInspection>,
    enable_memory_diff: bool,
    launch_hot_fanout: impl FnOnce() -> NodeResult<Observation>,
    launch_template_snapshot: impl FnOnce(
        &std::path::Path,
        bool,
    ) -> NodeResult<sandbox_runtime::LoadedSnapshotObservation>,
    launch_cold: impl FnOnce() -> NodeResult<Observation>,
    source_boot_id: impl FnOnce(&Observation) -> NodeResult<String>,
) -> NodeResult<ObservedResult> {
    let (vcpus_match, memory_match, kernel_digest_match, rootfs_digest_match, stamps_valid) =
        inspection.map_or((false, false, false, false, false), |info| {
            (
                info.vcpus_match,
                info.memory_match,
                info.kernel_digest_match,
                info.rootfs_digest_match,
                info.stamps_valid,
            )
        });
    match super::prewarm_pool::decide_template_fast_create_eligibility(
        template_snapshot_dir.is_some(),
        hot_parent.is_some(),
        vcpus_match,
        memory_match,
        kernel_digest_match,
        rootfs_digest_match,
        stamps_valid,
    ) {
        super::prewarm_pool::TemplateCreateEligibility::UseTemplateFastCreate => {
            let template_dir =
                template_snapshot_dir.ok_or("missing template_snapshot_dir for fast create")?;
            let loaded = launch_template_snapshot(template_dir, enable_memory_diff)?;
            if loaded.state != sandbox_runtime::LoadedSnapshotState::Running
                || loaded.process.pid == 0
                || loaded.process.start_time_ticks == 0
            {
                return Err("VM has not entered running state".into());
            }
            return Ok(ObservedResult::Prepared {
                pid: loaded.process.pid,
                start_ticks: loaded.process.start_time_ticks,
                boot_id: loaded.process.boot_id,
            });
        }
        super::prewarm_pool::TemplateCreateEligibility::FallbackColdBoot => {}
    }
    let observation = if hot_parent.is_some() {
        launch_hot_fanout()?
    } else {
        launch_cold()?
    };
    if observation.state != VmState::VmmRunning
        || observation.pid == 0
        || observation.start_time_ticks == 0
    {
        return Err("VM has not entered running state".into());
    }
    Ok(ObservedResult::Prepared {
        pid: observation.pid,
        start_ticks: observation.start_time_ticks,
        boot_id: source_boot_id(&observation)?,
    })
}

#[cfg(test)]
mod hot_checkpoint_tests {
    use super::*;
    use sandproof_controller_service::application::fault::FaultKind;
    use std::{
        io::Read,
        net::{TcpListener, TcpStream},
        os::unix::net::{UnixListener, UnixStream},
    };

    #[test]
    fn activation_fault_retains_the_failed_check_and_only_safe_source_fields() {
        for (stage, error, kind, code, check, guest_status) in [
            (
                FaultStage::Observe,
                guest_status_error(ActivationCheck::EnvdFileAccess, "401"),
                FaultKind::HostInvariant,
                None,
                ActivationCheck::EnvdFileAccess,
                Some(401),
            ),
            (
                FaultStage::Execute,
                activation_error(
                    ActivationCheck::DonorProbe,
                    RuntimeError::Io(std::io::Error::from_raw_os_error(111)).into(),
                ),
                FaultKind::Io,
                Some(111),
                ActivationCheck::DonorProbe,
                None,
            ),
            (
                FaultStage::Observe,
                activation_error(
                    ActivationCheck::InitialRuntime,
                    "private initial reply".into(),
                ),
                FaultKind::HostInvariant,
                None,
                ActivationCheck::InitialRuntime,
                None,
            ),
            (
                FaultStage::Execute,
                guest_status_error(ActivationCheck::WorkspaceRegistration, "private status"),
                FaultKind::HostInvariant,
                None,
                ActivationCheck::WorkspaceRegistration,
                None,
            ),
        ] {
            let record = crate::fault::project(stage, FaultContext::default(), error.as_ref());
            assert_eq!((record.kind, record.code), (kind, code));
            let activation = error.downcast_ref::<ActivationFault>().unwrap();
            assert_eq!(activation.check, check);
            assert_eq!(activation.guest_http_status, guest_status);
            let mut line = Vec::new();
            write_activation_fault(&mut line, &record, activation).unwrap();
            let line = String::from_utf8(line).unwrap();
            assert!(line.contains(&format!("stage={stage:?}")));
            assert!(line.contains(&format!("activation_check={check:?}")));
            assert!(line.contains(&format!("guest_http_status={guest_status:?}")));
            assert!(!line.contains("private"));
        }
    }

    #[test]
    fn positive_guest_probe_binds_exact_checkpoint_and_capacity() {
        let pin = HotFanoutTemplate {
            descriptor_digest: [1; 32],
            checkpoint_id: "warm-1".into(),
            max_branches: 8,
            checkpoint_bootstrap: false,
            checkpoint_scope: None,
        };
        assert!(
            require_hot_checkpoint(
                br#"{"status":"checkpoint_ready","checkpoint_id":"warm-1","max_branches":8}"#,
                &pin,
            )
            .is_ok()
        );
        for reply in [
            br#"{"status":"unavailable","checkpoint_id":"warm-1","max_branches":8}"#.as_slice(),
            br#"{"status":"checkpoint_ready","checkpoint_id":"warm-0","max_branches":8}"#,
            br#"{"status":"checkpoint_ready","checkpoint_id":"warm-1","max_branches":7}"#,
            br#"{"status":"checkpoint_ready","checkpoint_id":"warm-1","max_branches":8,"extra":1}"#,
        ] {
            assert!(require_hot_checkpoint(reply, &pin).is_err());
        }
    }

    #[test]
    #[allow(clippy::too_many_lines, reason = "single end-to-end test scenario")]
    fn eager_envd_and_delayed_donor_keep_the_original_activate() {
        let envd = TcpListener::bind("127.0.0.1:0").unwrap();
        let envd_address = envd.local_addr().unwrap();
        let ready = thread::spawn(move || {
            let (mut socket, _) = envd.accept().unwrap();
            let mut request = [0; b"GET /health HTTP/1.0\r\n\r\n".len()];
            socket.read_exact(&mut request).unwrap();
            assert_eq!(&request, b"GET /health HTTP/1.0\r\n\r\n");
            socket
                .write_all(b"HTTP/1.0 204 No Content\r\n\r\n")
                .unwrap();
        });
        let mut client = TcpStream::connect(envd_address).unwrap();
        client.write_all(b"GET /health HTTP/1.0\r\n\r\n").unwrap();
        let mut health = String::new();
        client.read_to_string(&mut health).unwrap();
        ready.join().unwrap();
        assert_eq!(health, "HTTP/1.0 204 No Content\r\n\r\n");

        let pin = HotFanoutTemplate {
            descriptor_digest: [1; 32],
            checkpoint_id: "workspace-start".into(),
            max_branches: 4,
            checkpoint_bootstrap: true,
            checkpoint_scope: Some("training-workspace".try_into().unwrap()),
        };
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("donor");
        let listener = UnixListener::bind(&path).unwrap();
        let binding = InitialBinding {
            runtime_id: "vm-990a86273577bb04-0",
            generation: 1.try_into().unwrap(),
            checkpoint_id: &pin.checkpoint_id,
        };
        let expected_binding = serde_json::to_value(&binding).unwrap();
        let worker = thread::spawn(move || {
            let mut bound = false;
            for (index, expected) in [
                "probe",
                "probe",
                "probe",
                "checkpoint_observe_initial_runtime",
                "checkpoint_bind_initial_runtime",
                "checkpoint_observe_initial_runtime",
            ]
            .into_iter()
            .enumerate()
            {
                let (mut socket, _) = listener.accept().unwrap();
                let mut connect = [0; 12];
                socket.read_exact(&mut connect).unwrap();
                assert_eq!(&connect, b"CONNECT 770\n");
                if index < 2 {
                    continue;
                }
                socket.write_all(b"OK 1\n").unwrap();
                let mut len = [0; 4];
                socket.read_exact(&mut len).unwrap();
                let mut request = vec![0; u32::from_be_bytes(len) as usize];
                socket.read_exact(&mut request).unwrap();
                let request: serde_json::Value = serde_json::from_slice(&request).unwrap();
                assert_eq!(request["operation"], expected);
                let response = if expected == "probe" {
                    serde_json::json!({
                        "status": "checkpoint_ready", "checkpoint_id": "workspace-start",
                        "max_branches": 4
                    })
                } else {
                    assert_eq!(request["binding"], expected_binding);
                    if expected == "checkpoint_bind_initial_runtime" {
                        assert!(!bound);
                        bound = true;
                    }
                    serde_json::json!({
                        "version": 1, "binding": expected_binding,
                        "status": if bound { "bound" } else { "unbound" }
                    })
                };
                let response = serde_json::to_vec(&response).unwrap();
                socket
                    .write_all(&u32::try_from(response.len()).unwrap().to_be_bytes())
                    .unwrap();
                socket.write_all(&response).unwrap();
            }
        });
        let exchange = |request: &[u8], timeout| -> NodeResult<Vec<u8>> {
            let mut socket = UnixStream::connect(&path)?;
            socket.set_read_timeout(Some(timeout))?;
            socket.write_all(b"CONNECT 770\n")?;
            let mut acknowledgement = [0; 5];
            socket
                .read_exact(&mut acknowledgement)
                .map_err(RuntimeError::Io)?;
            assert_eq!(&acknowledgement, b"OK 1\n");
            socket.write_all(&u32::try_from(request.len())?.to_be_bytes())?;
            socket.write_all(request)?;
            let mut len = [0; 4];
            socket.read_exact(&mut len)?;
            let mut response = vec![0; u32::from_be_bytes(len) as usize];
            socket.read_exact(&mut response)?;
            Ok(response)
        };
        // The old single exchange reproduces the original VM startup ordering failure.
        let first = exchange(DONOR_PROBE, DONOR_ATTEMPT).unwrap_err();
        assert!(
            matches!(first.downcast_ref::<RuntimeError>(), Some(RuntimeError::Io(err))
            if err.kind() == io::ErrorKind::UnexpectedEof)
        );
        let deadline = Instant::now() + DONOR_ATTEMPT;
        wait_for_original_donor(&pin, deadline, |timeout| exchange(DONOR_PROBE, timeout)).unwrap();
        binding
            .confirm(true, |request| {
                exchange(request, startup_remaining(deadline)?)
            })
            .unwrap();
        worker.join().unwrap();
    }

    #[test]
    fn donor_probe_refuses_bad_pin_changed_identity_and_expired_window() {
        let pin = HotFanoutTemplate {
            descriptor_digest: [1; 32],
            checkpoint_id: "workspace-start".into(),
            max_branches: 4,
            checkpoint_bootstrap: true,
            checkpoint_scope: Some("training-workspace".try_into().unwrap()),
        };
        let deadline = Instant::now() + DONOR_ATTEMPT;
        let mut attempts = 0;
        assert!(
            wait_for_original_donor(&pin, deadline, |_| {
                attempts += 1;
                Ok(
                    br#"{"status":"checkpoint_ready","checkpoint_id":"other","max_branches":4}"#
                        .to_vec(),
                )
            })
            .is_err()
        );
        assert_eq!(attempts, 1);
        assert!(
            wait_for_original_donor(&pin, deadline, |_| {
                attempts += 1;
                Err(RuntimeError::IdentityMismatch("test original VM changed").into())
            })
            .is_err()
        );
        assert_eq!(attempts, 2);
        assert!(
            wait_for_original_donor(&pin, Instant::now(), |_| {
                panic!("no probe may start after the accepted deadline");
            })
            .is_err()
        );
    }
}

#[cfg(test)]
mod template_snapshot_prepare_tests {
    use super::*;
    use sandbox_runtime::{LoadedSnapshotObservation, LoadedSnapshotState, RuntimeProcessIdentity};
    use std::path::Path;

    fn running_observation() -> Observation {
        Observation {
            resource_id: "vm-0123456789abcdef-1".into(),
            state: VmState::VmmRunning,
            pid: 101,
            start_time_ticks: 202,
        }
    }

    fn loaded_running() -> LoadedSnapshotObservation {
        LoadedSnapshotObservation {
            process: RuntimeProcessIdentity {
                pid: 303,
                start_time_ticks: 404,
                boot_id: "00000000-0000-0000-0000-000000000002".into(),
            },
            state: LoadedSnapshotState::Running,
        }
    }

    fn matching_inspection() -> sandbox_runtime::TemplateBundleInspection {
        sandbox_runtime::TemplateBundleInspection {
            vcpus_match: true,
            memory_match: true,
            kernel_digest_match: true,
            rootfs_digest_match: true,
            stamps_valid: true,
        }
    }

    #[test]
    fn template_snapshot_dir_selects_fast_create_with_enable_memory_diff() {
        let template_dir = Path::new("/var/lib/sandproof/template-snap");
        for track_dirty in [false, true] {
            let mut captured_dir = None;
            let mut captured_dirty = None;
            let result = prepare_vm_launch(
                None,
                Some(template_dir),
                Some(matching_inspection()),
                track_dirty,
                || panic!("hot fan-out must not run"),
                |dir, dirty| {
                    captured_dir = Some(dir.to_path_buf());
                    captured_dirty = Some(dirty);
                    Ok(loaded_running())
                },
                || panic!("cold boot must not run when template_snapshot_dir is set"),
                |_| panic!("template snapshot uses loaded.process.boot_id directly"),
            )
            .unwrap();
            assert_eq!(captured_dir.as_deref(), Some(template_dir));
            assert_eq!(captured_dirty, Some(track_dirty));
            assert_eq!(
                result,
                ObservedResult::Prepared {
                    pid: 303,
                    start_ticks: 404,
                    boot_id: "00000000-0000-0000-0000-000000000002".into(),
                }
            );
        }
    }

    #[test]
    fn template_snapshot_failure_or_non_running_state_does_not_fall_back_to_cold_boot() {
        let untrusted = tempfile::tempdir().unwrap();
        let err = prepare_vm_launch(
            None,
            Some(untrusted.path()),
            Some(matching_inspection()),
            true,
            || panic!("hot fan-out must not run"),
            |dir, _| Ok(check_trusted_path(dir).map(|()| loaded_running())?),
            || panic!("cold boot must never run as fallback when template_snapshot_dir fails"),
            |_| panic!("source_boot_id must not run"),
        )
        .unwrap_err();
        assert!(err.to_string().contains("symlink") || err.to_string().contains("non-root"));

        for bad in [
            LoadedSnapshotObservation {
                state: LoadedSnapshotState::Paused,
                ..loaded_running()
            },
            LoadedSnapshotObservation {
                state: LoadedSnapshotState::Exited,
                ..loaded_running()
            },
            LoadedSnapshotObservation {
                process: RuntimeProcessIdentity {
                    pid: 0,
                    ..loaded_running().process
                },
                ..loaded_running()
            },
            LoadedSnapshotObservation {
                process: RuntimeProcessIdentity {
                    start_time_ticks: 0,
                    ..loaded_running().process
                },
                ..loaded_running()
            },
        ] {
            assert!(
                prepare_vm_launch(
                    None,
                    Some(Path::new("/var/lib/sandproof/template-snap")),
                    Some(matching_inspection()),
                    true,
                    || panic!("hot fan-out must not run"),
                    |_, _| Ok(bad),
                    || panic!("cold boot must not run"),
                    |_| panic!("source_boot_id must not run"),
                )
                .is_err()
            );
        }
    }

    #[test]
    fn none_template_snapshot_dir_uses_cold_boot_and_hot_parent_takes_precedence() {
        let cold = prepare_vm_launch(
            None,
            None,
            None,
            false,
            || panic!("hot fan-out must not run"),
            |_, _| panic!("template snapshot must not run when template_snapshot_dir is None"),
            || Ok(running_observation()),
            |_| Ok("boot-cold".into()),
        )
        .unwrap();
        assert_eq!(
            cold,
            ObservedResult::Prepared {
                pid: 101,
                start_ticks: 202,
                boot_id: "boot-cold".into(),
            }
        );

        let pin = HotFanoutTemplate {
            descriptor_digest: [7; 32],
            checkpoint_id: "warm-0".into(),
            max_branches: 4,
            checkpoint_bootstrap: false,
            checkpoint_scope: None,
        };
        let hot = prepare_vm_launch(
            Some(&pin),
            Some(Path::new("/var/lib/sandproof/template-snap")),
            Some(matching_inspection()),
            true,
            || Ok(running_observation()),
            |_, _| panic!("template snapshot must not run when hot_parent is present"),
            || panic!("cold boot must not run when hot_parent is present"),
            |_| Ok("boot-hot".into()),
        )
        .unwrap();
        assert_eq!(
            hot,
            ObservedResult::Prepared {
                pid: 101,
                start_ticks: 202,
                boot_id: "boot-hot".into(),
            }
        );
    }

    #[test]
    fn template_bundle_mismatch_falls_back_to_cold_boot() {
        let template_dir = Path::new("/var/lib/sandproof/template-snap");
        for mismatch in [
            sandbox_runtime::TemplateBundleInspection {
                vcpus_match: false,
                ..matching_inspection()
            },
            sandbox_runtime::TemplateBundleInspection {
                memory_match: false,
                ..matching_inspection()
            },
            sandbox_runtime::TemplateBundleInspection {
                kernel_digest_match: false,
                ..matching_inspection()
            },
            sandbox_runtime::TemplateBundleInspection {
                rootfs_digest_match: false,
                ..matching_inspection()
            },
            sandbox_runtime::TemplateBundleInspection {
                stamps_valid: false,
                ..matching_inspection()
            },
        ] {
            let cold = prepare_vm_launch(
                None,
                Some(template_dir),
                Some(mismatch),
                true,
                || panic!("hot fan-out must not run"),
                |_, _| panic!("mismatched template bundle must fall back to cold boot"),
                || Ok(running_observation()),
                |_| Ok("boot-fallback".into()),
            )
            .unwrap();
            assert_eq!(
                cold,
                ObservedResult::Prepared {
                    pid: 101,
                    start_ticks: 202,
                    boot_id: "boot-fallback".into(),
                }
            );
        }
    }

    #[test]
    fn generate_entropy_seed_hex_and_timestamp_are_unique_and_nonzero() {
        let first = generate_entropy_seed_hex().unwrap();
        let second = generate_entropy_seed_hex().unwrap();
        assert_eq!(first.len(), 64);
        assert_eq!(second.len(), 64);
        assert!(
            first
                .bytes()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        );
        assert!(
            second
                .bytes()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        );
        assert_ne!(first, second);
        let ts = current_unix_ms().unwrap();
        assert!(ts > 0);
    }

    #[test]
    fn heterogeneous_fork_memory_and_timeout_scaling_use_request_spec() {
        let mib = 1_048_576_u64;
        // Request is 2048 MiB, host ceiling is 8192 MiB -> accepts 2048 MiB, rejects 1024 MiB.
        assert!(fork_memory_compatible(2048, 2048 * mib, 8192 * mib));
        assert!(!fork_memory_compatible(2048, 1024 * mib, 8192 * mib));
        // Request is 8192 MiB, host ceiling is 8192 MiB -> accepts exact ceiling.
        assert!(fork_memory_compatible(8192, 8192 * mib, 8192 * mib));
        // Request exceeds host safety ceiling -> rejected.
        assert!(!fork_memory_compatible(16384, 16384 * mib, 8192 * mib));
        assert!(!fork_memory_compatible(0, 0, 8192 * mib));

        assert_eq!(
            derive_template_load_timeout(512, 8),
            Duration::from_secs(31)
        );
        assert!(derive_template_load_timeout(8192, 64) > derive_template_load_timeout(512, 8));
        assert_eq!(
            derive_template_load_timeout(65536, 4096),
            Duration::from_mins(5)
        );
    }
}
