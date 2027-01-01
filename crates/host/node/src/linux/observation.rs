//! Read-only evidence collection; never dispatch execution.
use super::execution::{ActivationCheck, ActivationResult, activation_error};
use super::{
    FailureCode, HostObservation, LinuxWorker, MetadataExt, NodeResult, ObservedResult, Path,
    RuntimePhysicalObserver, VmState, WorkAction, WorkOutcome, WorkReceipt, core, fs,
    require_absent,
};
use std::os::fd::AsFd;

fn parse_route_hex(field: &str, width: usize) -> Option<u32> {
    if field.len() != width
        || !field
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'A'..=b'F').contains(&b))
    {
        return None;
    }
    u32::from_str_radix(field, 16).ok()
}

pub(crate) fn proc_net_route_has_default_ipv4(contents: &str) -> Result<bool, &'static str> {
    let mut lines = contents.lines();
    let Some(header) = lines.next() else {
        return Err("missing /proc/net/route header");
    };
    if !header.starts_with("Iface\t") {
        return Err("unexpected /proc/net/route header");
    }
    let mut has_default = false;
    for line in lines {
        if line.is_empty() {
            return Err("unexpected blank /proc/net/route row");
        }
        let cols: Vec<&str> = line.split_ascii_whitespace().collect();
        if cols.len() != 11 {
            return Err("malformed /proc/net/route row column count");
        }
        let dest = parse_route_hex(cols[1], 8).ok_or("invalid /proc/net/route destination")?;
        let flags = parse_route_hex(cols[3], 4).ok_or("invalid /proc/net/route flags")?;
        let mask = parse_route_hex(cols[7], 8).ok_or("invalid /proc/net/route mask")?;
        if dest == 0 && mask == 0 && (flags & 0x1) != 0 {
            has_default = true;
        }
    }
    Ok(has_default)
}

impl LinuxWorker {
    /// Reconstruct a receipt only from current host state. This path never
    /// launches, initializes, stops, or cleans a VM. A durable aborted-launch
    /// marker can prove a definitive failure; otherwise an observation error
    /// leaves the dispatched outcome unknown.
    /// # Errors
    /// Returns the exact failed observation check for operator diagnosis.
    pub fn observe_action(
        &self,
        action: &WorkAction<core::EffectId>,
    ) -> NodeResult<WorkReceipt<HostObservation>> {
        self.observe_action_with_listener(action, None)
    }

    pub(crate) fn observe_checkpoint_activation(
        &self,
        action: &WorkAction<core::EffectId>,
        assignment: &sandproof_controller_service::application::RestoreSdkAssignment,
    ) -> NodeResult<WorkReceipt<HostObservation>> {
        if !matches!(action.command.command(), core::Command::ActivateVm { .. }) {
            return Err("checkpoint listener requires original activation identity".into());
        }
        self.observe_action_with_listener(action, Some(assignment))
    }

    #[expect(
        clippy::too_many_lines,
        reason = "readonly physical observation follows the exact command"
    )]
    fn observe_action_with_listener(
        &self,
        action: &WorkAction<core::EffectId>,
        selected: Option<&sandproof_controller_service::application::RestoreSdkAssignment>,
    ) -> NodeResult<WorkReceipt<HostObservation>> {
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
                let observed = self.fence(*sandbox)?;
                if observed.epoch != *epoch || observed.terminal != *terminal {
                    return Err("host fence does not prove this action".into());
                }
                ObservedResult::Fence(observed)
            }
            core::Command::PrepareVm {
                sandbox,
                generation,
                vm,
                slot,
                source,
                ..
            } => {
                if source.is_some() {
                    return Err("restore observation requires original durable source work".into());
                }
                self.require_slot(*sandbox, *generation, *vm, *slot)?;
                if self
                    .runtime(*sandbox, *vm)?
                    .was_reclaimed_unlaunched(&self.vm_name(*vm))?
                    || self
                        .runtime(*sandbox, *vm)?
                        .was_reclaimed_stopped_prepare(&self.vm_name(*vm))?
                {
                    return Ok(WorkReceipt {
                        identity: action.identity.clone(),
                        outcome: WorkOutcome::DefinitiveFailure {
                            // The never-reusable VM resource was consumed by
                            // this aborted launch; retry needs a new resource.
                            code: FailureCode::InvalidResource,
                            retryable: false,
                            partial: None,
                        },
                    });
                }
                if let Some(fork_target) = self.secret(*sandbox, *generation)?.fork_target {
                    let runtime = self.runtime(*sandbox, *vm)?;
                    let observed = runtime.observe_loaded_snapshot(
                        &self.vm_name(*vm),
                        *fork_target.manifest_digest.as_bytes(),
                        *fork_target.work_binding.as_bytes(),
                    )?;
                    if !matches!(
                        observed.state,
                        sandbox_runtime::LoadedSnapshotState::Paused
                            | sandbox_runtime::LoadedSnapshotState::Running
                    ) {
                        return Err("fork candidate state does not prove prepared VM".into());
                    }
                    ObservedResult::Prepared {
                        pid: observed.process.pid,
                        start_ticks: observed.process.start_time_ticks,
                        boot_id: observed.process.boot_id,
                    }
                } else {
                    let observed = self.running(*sandbox, *vm)?;
                    ObservedResult::Prepared {
                        pid: observed.pid,
                        start_ticks: observed.start_time_ticks,
                        boot_id: self.source_boot_id(*sandbox, *vm, &observed)?,
                    }
                }
            }
            core::Command::ConfigureNetwork {
                sandbox,
                epoch,
                generation,
                vm,
                slot,
                policy,
            } => {
                if self
                    .runtime(*sandbox, *vm)?
                    .was_reclaimed_ipv4_uplink(&self.vm_name(*vm), policy)?
                {
                    return Ok(WorkReceipt {
                        identity: action.identity.clone(),
                        outcome: WorkOutcome::DefinitiveFailure {
                            code: FailureCode::InvalidResource,
                            retryable: false,
                            partial: None,
                        },
                    });
                }
                self.observe_network(*sandbox, *epoch, *generation, *vm, *slot, policy)?
            }
            core::Command::ApplyFilePolicy {
                sandbox,
                epoch,
                generation,
                policy,
                ..
            } => self.observe_file_policy(*sandbox, *epoch, *generation, *policy)?,
            core::Command::CleanupSlot {
                sandbox,
                generation,
                slot,
            } => self.observe_closed_slot(*sandbox, *generation, *slot)?,
            core::Command::ActivateVm {
                sandbox,
                generation,
                vm,
                ..
            } => {
                let binding = self
                    .binding_for_workspace(*sandbox, *generation)
                    .during(ActivationCheck::SlotBinding)?;
                if binding.vm != *vm {
                    return Err(activation_error(
                        ActivationCheck::SlotBinding,
                        "activation VM binding mismatch".into(),
                    ));
                }
                let name = self.vm_name(*vm);
                let secret = self
                    .secret(*sandbox, *generation)
                    .during(ActivationCheck::GuestCredential)?;
                if selected.is_some() && secret.fork_target.is_some() {
                    return Err(activation_error(
                        ActivationCheck::GuestCredential,
                        "fork target cannot use a checkpoint listener".into(),
                    ));
                }
                if let (None, Some(fork_target)) = (selected, secret.fork_target.as_ref()) {
                    let runtime = self
                        .runtime(*sandbox, *vm)
                        .during(ActivationCheck::SourceIdentity)?;
                    let manifest = *fork_target.manifest_digest.as_bytes();
                    let work_digest = *fork_target.work_binding.as_bytes();
                    let observed = runtime
                        .observe_loaded_snapshot(&name, manifest, work_digest)
                        .during(ActivationCheck::RunningVm)?;
                    if observed.state != sandbox_runtime::LoadedSnapshotState::Running {
                        return Err(activation_error(
                            ActivationCheck::RunningVm,
                            "fork candidate is not running".into(),
                        ));
                    }
                    self.require_guest_file_access(&name, &secret.token)?;
                    let after = runtime
                        .observe_loaded_snapshot(&name, manifest, work_digest)
                        .during(ActivationCheck::RunningVm)?;
                    if after.process != observed.process
                        || after.state != sandbox_runtime::LoadedSnapshotState::Running
                    {
                        return Err(activation_error(
                            ActivationCheck::SourceIdentity,
                            "fork candidate changed while observing guest access".into(),
                        ));
                    }
                    ObservedResult::Activated {
                        pid: after.process.pid,
                        start_ticks: after.process.start_time_ticks,
                        boot_id: after.process.boot_id,
                        branch_install: None,
                    }
                } else {
                    let observed = self
                        .running(*sandbox, *vm)
                        .during(ActivationCheck::RunningVm)?;
                    if let Some(selected) = selected {
                        let status = self
                            .guest_file_status_on(
                                &name,
                                selected.port().nonzero().get(),
                                selected.credential(),
                            )
                            .during(ActivationCheck::EnvdFileAccess)?;
                        if status != "200" {
                            return Err(super::execution::guest_status_error(
                                ActivationCheck::EnvdFileAccess,
                                &status,
                            ));
                        }
                        let after = self
                            .running(*sandbox, *vm)
                            .during(ActivationCheck::RunningVm)?;
                        if !super::decisions::process_identity_matches(&observed, &after) {
                            return Err(activation_error(
                                ActivationCheck::SourceIdentity,
                                "VM changed while observing the selected guest listener".into(),
                            ));
                        }
                    } else {
                        self.require_guest_file_access(&name, &secret.token)?;
                        self.observe_initial_guest_binding(&binding, &secret, &observed)?;
                    }
                    ObservedResult::Activated {
                        pid: observed.pid,
                        start_ticks: observed.start_time_ticks,
                        boot_id: self
                            .source_boot_id(*sandbox, *vm, &observed)
                            .during(ActivationCheck::SourceIdentity)?,
                        branch_install: None,
                    }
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
                let observed = self.runtime(*sandbox, *vm)?.observe(&self.vm_name(*vm))?;
                if observed.state != VmState::Stopped {
                    return Err("exact VM stop not observed".into());
                }
                ObservedResult::Stopped {
                    pid: observed.pid,
                    start_ticks: observed.start_time_ticks,
                }
            }
            core::Command::AbortPrepare {
                sandbox,
                epoch,
                generation,
                vm,
                slot,
            } => self.observe_aborted_prepare(*sandbox, *epoch, *generation, *vm, *slot)?,
            core::Command::CleanupVm {
                sandbox,
                generation,
                vm,
            } => {
                if !self.fence(*sandbox)?.terminal
                    || self.vm_for_workspace(*sandbox, *generation)? != *vm
                {
                    return Err("cleanup VM binding mismatch".into());
                }
                let name = self.vm_name(*vm);
                let runtime = self.runtime(*sandbox, *vm)?;
                if runtime.observe(&name)?.state != VmState::Stopped {
                    return Err("exact VM is still live".into());
                }
                let jail = self
                    .config
                    .chroot_base
                    .join(
                        self.config
                            .firecracker
                            .file_name()
                            .ok_or("invalid firecracker name")?,
                    )
                    .join(&name);
                require_absent(&jail)?;
                runtime.require_cgroup_absent(&name)?;
                require_absent(Path::new(&format!("/run/netns/{name}")))?;
                ObservedResult::VmCleaned
            }
            _ => return Err("command is outside the V1 host observer".into()),
        };
        Ok(WorkReceipt {
            identity: action.identity.clone(),
            outcome: WorkOutcome::ObservedSuccess(HostObservation {
                resource: action.identity.resource.clone(),
                command: command.clone(),
                result,
            }),
        })
    }

    pub(crate) fn observe_unlaunched_abort(
        &self,
        action: &WorkAction<core::EffectId>,
        permit: &sandproof_controller_service::application::AbortUnlaunchedPermit,
    ) -> NodeResult<WorkReceipt<HostObservation>> {
        let command = action.command.command();
        let core::Command::AbortPrepare {
            sandbox,
            epoch,
            generation,
            vm,
            slot,
        } = *command
        else {
            return Err("expected original AbortPrepare".into());
        };
        if !permit.matches(action) {
            return Err("unlaunched permit differs from original AbortPrepare".into());
        }
        let config = self.observation_config(sandbox, vm, None)?;
        RuntimePhysicalObserver::for_existing(config.clone())?.require_never_launched(
            &self.vm_name(vm),
            || -> NodeResult<()> {
                // Rebind the unchanged physical position, original owner and
                // generation while the same physical helper lock is held.
                self.validate_action(action)?;
                self.require_fence(sandbox, epoch, true)?;
                match fs::symlink_metadata(self.slot_path(slot)) {
                    Ok(_) => self.require_slot(sandbox, generation, vm, slot)?,
                    Err(error) if error.kind() == std::io::ErrorKind::NotFound => (),
                    Err(error) => return Err(error.into()),
                }
                if self.observation_config(sandbox, vm, None)? != config
                    || self.has_secret_record(sandbox, generation)?
                {
                    return Err("original unlaunched slot or credential changed".into());
                }
                Ok(())
            },
        )?;
        Ok(WorkReceipt {
            identity: action.identity.clone(),
            outcome: WorkOutcome::ObservedSuccess(HostObservation {
                resource: action.identity.resource.clone(),
                command: command.clone(),
                result: ObservedResult::PrepareAborted,
            }),
        })
    }

    pub(super) fn observe_aborted_prepare(
        &self,
        sandbox: core::SandboxId,
        epoch: core::Epoch,
        generation: core::Generation,
        vm: core::VmId,
        slot: core::NetSlotId,
    ) -> NodeResult<ObservedResult> {
        self.require_fence(sandbox, epoch, true)?;
        self.require_slot(sandbox, generation, vm, slot)?;
        let name = self.vm_name(vm);
        let runtime = self.runtime(sandbox, vm)?;
        if !runtime.was_reclaimed_unlaunched(&name)?
            && !runtime.was_reclaimed_stopped_prepare(&name)?
        {
            return Err("exact aborted prepare marker not observed".into());
        }
        require_absent(Path::new(&format!("/run/netns/{name}")))?;
        Ok(ObservedResult::PrepareAborted)
    }

    pub(super) fn observe_network(
        &self,
        sandbox: core::SandboxId,
        epoch: core::Epoch,
        generation: core::Generation,
        vm: core::VmId,
        slot: core::NetSlotId,
        policy: &core::NetworkPolicy,
    ) -> NodeResult<ObservedResult> {
        self.require_fence(sandbox, epoch, false)?;
        self.require_slot(sandbox, generation, vm, slot)?;
        if let Some(fork_target) = self.secret(sandbox, generation)?.fork_target {
            let runtime = self.runtime(sandbox, vm)?;
            let name = self.vm_name(vm);
            let manifest = *fork_target.manifest_digest.as_bytes();
            let work_digest = *fork_target.work_binding.as_bytes();
            let before = runtime.observe_loaded_snapshot(&name, manifest, work_digest)?;
            if !matches!(
                before.state,
                sandbox_runtime::LoadedSnapshotState::Paused
                    | sandbox_runtime::LoadedSnapshotState::Running
            ) {
                return Err("fork candidate state does not allow network observation".into());
            }
            let observed =
                self.observe_network_after_candidate(sandbox, generation, vm, slot, policy)?;
            let after = runtime.observe_loaded_snapshot(&name, manifest, work_digest)?;
            if after != before {
                return Err("fork candidate changed while observing network".into());
            }
            return Ok(observed);
        }
        self.running(sandbox, vm)?;
        self.observe_network_after_candidate(sandbox, generation, vm, slot, policy)
    }

    // Caller has just checked this running or loaded-paused original candidate.
    pub(super) fn observe_network_after_candidate(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        vm: core::VmId,
        slot: core::NetSlotId,
        policy: &core::NetworkPolicy,
    ) -> NodeResult<ObservedResult> {
        let position = self.physical_slot_for_vm(vm)?;
        let _permit = self.slot_namespace_lock(position.0)?.acquire()?;
        self.require_slot(sandbox, generation, vm, slot)?;
        let name = self.vm_name(vm);
        let runtime = self.runtime(sandbox, vm)?;
        let namespace_inode = match policy {
            core::NetworkPolicy::DenyAll => runtime.observe_private_network(&name)?,
            core::NetworkPolicy::Ipv4 { .. } => match runtime.observe_ipv4_uplink(&name, policy)? {
                sandbox_runtime::UplinkState::Active(inode) => inode,
                sandbox_runtime::UplinkState::Staged => {
                    return Err("IPv4 uplink has not been activated".into());
                }
            },
            core::NetworkPolicy::StaticAllowlist(_) => {
                return Err("unsupported network policy".into());
            }
        };
        let has_default_route =
            self.observe_namespace_default_ipv4_route(&name, namespace_inode)?;
        if (matches!(policy, core::NetworkPolicy::DenyAll) && has_default_route)
            || (matches!(policy, core::NetworkPolicy::Ipv4 { .. }) && !has_default_route)
        {
            return Err("namespace route does not match configured policy".into());
        }
        Ok(ObservedResult::Network { namespace_inode })
    }

    #[expect(
        clippy::unused_self,
        reason = "keeps route probe scoped to LinuxWorker alongside observe_network_after_candidate"
    )]
    fn observe_namespace_default_ipv4_route(
        &self,
        name: &str,
        expected_inode: u64,
    ) -> NodeResult<bool> {
        let netns_path = std::path::PathBuf::from("/run/netns").join(name);
        sandbox_runtime::check_trusted_path(&netns_path)?;
        let pre_meta = fs::symlink_metadata(&netns_path)?;
        if !pre_meta.is_file() || pre_meta.uid() != 0 {
            return Err("network namespace handle must be a root-owned regular file".into());
        }
        let netns_fd = std::fs::File::from(rustix::fs::open(
            &netns_path,
            rustix::fs::OFlags::RDONLY | rustix::fs::OFlags::NOFOLLOW | rustix::fs::OFlags::CLOEXEC,
            rustix::fs::Mode::empty(),
        )?);
        let fd_meta = netns_fd.metadata()?;
        if !fd_meta.is_file()
            || fd_meta.uid() != 0
            || expected_inode == 0
            || fd_meta.ino() != expected_inode
            || (fd_meta.dev(), fd_meta.ino()) != (pre_meta.dev(), pre_meta.ino())
        {
            return Err("network namespace identity mismatch".into());
        }
        let handle = std::thread::Builder::new()
            .spawn(move || -> Result<bool, String> {
                rustix::thread::move_into_link_name_space(
                    netns_fd.as_fd(),
                    Some(rustix::thread::LinkNameSpaceType::Network),
                )
                .map_err(|err| format!("setns into network namespace failed: {err}"))?;
                drop(netns_fd);
                // Must read /proc/thread-self/net/route (NOT /proc/self/net/route,
                // which resolves to the main thread's host network namespace).
                let contents = fs::read_to_string("/proc/thread-self/net/route")
                    .map_err(|err| format!("read /proc/thread-self/net/route failed: {err}"))?;
                proc_net_route_has_default_ipv4(&contents).map_err(str::to_owned)
            })
            .map_err(|err| format!("spawn network route observation thread failed: {err}"))?;
        let joined = handle
            .join()
            .map_err(|_| "network route observation thread panicked")?;
        joined.map_err(Into::into)
    }

    pub(super) fn observe_file_policy(
        &self,
        sandbox: core::SandboxId,
        epoch: core::Epoch,
        generation: core::Generation,
        policy: core::FilePolicyRef,
    ) -> NodeResult<ObservedResult> {
        self.require_fence(sandbox, epoch, false)?;
        if policy.digest != self.config.file_policy_digest {
            return Err("file policy digest is not the deployed V1 policy".into());
        }
        let vm = self.vm_for_workspace(sandbox, generation)?;
        self.running(sandbox, vm)?;
        self.observe_private_disk_after_candidate(sandbox, generation)
    }

    // No execution or policy grant; same registered disk after candidate check.
    pub(super) fn observe_private_disk_after_candidate(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
    ) -> NodeResult<ObservedResult> {
        let vm = self.vm_for_workspace(sandbox, generation)?;
        let disk = self
            .config
            .chroot_base
            .join(
                self.config
                    .firecracker
                    .file_name()
                    .ok_or("invalid firecracker name")?,
            )
            .join(self.vm_name(vm))
            .join("root/rootfs.ext4");
        let metadata = fs::symlink_metadata(&disk)?;
        let uid = self.vm_uid(vm)?;
        if !metadata.is_file()
            || metadata.file_type().is_symlink()
            || metadata.mode() & 0o777 != 0o600
            || metadata.uid() != uid
            || metadata.ino() == 0
        {
            return Err("VM private disk policy not observed".into());
        }
        Ok(ObservedResult::FilePolicy {
            disk_inode: metadata.ino(),
        })
    }

    pub(super) fn observe_closed_slot(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        slot: core::NetSlotId,
    ) -> NodeResult<ObservedResult> {
        if !self.fence(sandbox)?.terminal {
            return Err("slot cleanup requires terminal fence".into());
        }
        let binding = self.slot(slot)?;
        if binding.sandbox != sandbox || binding.generation != generation {
            return Err("slot cleanup binding mismatch".into());
        }
        require_absent(Path::new(&format!(
            "/run/netns/{}",
            self.vm_name(binding.vm)
        )))?;
        self.runtime(sandbox, binding.vm)?
            .require_cgroup_absent(&self.vm_name(binding.vm))?;
        if !self
            .runtime(sandbox, binding.vm)?
            .uplink_resources_absent(&self.vm_name(binding.vm))?
        {
            return Err("slot uplink resources remain after cleanup".into());
        }
        if self
            .runtime(sandbox, binding.vm)?
            .observe(&self.vm_name(binding.vm))?
            .state
            != VmState::Stopped
        {
            return Err("slot VM remains alive".into());
        }
        Ok(ObservedResult::SlotClosed)
    }

    pub(super) fn running(
        &self,
        sandbox: core::SandboxId,
        vm: core::VmId,
    ) -> NodeResult<sandbox_runtime::Observation> {
        let observation = self.runtime(sandbox, vm)?.observe(&self.vm_name(vm))?;
        if observation.state != VmState::VmmRunning
            || observation.pid == 0
            || observation.start_time_ticks == 0
        {
            return Err("exact VM is not running".into());
        }
        Ok(observation)
    }
}

#[cfg(test)]
mod tests {
    use super::proc_net_route_has_default_ipv4;

    const HEADER: &str =
        "Iface\tDestination\tGateway \tFlags\tRefCnt\tUse\tMetric\tMask\t\tMTU\tWindow\tIRTT";

    #[test]
    fn header_only_and_local_only_routes_return_false() {
        assert_eq!(proc_net_route_has_default_ipv4(HEADER), Ok(false));
        let local_only = format!(
            "{HEADER}\n\
             eth0\t000011AC\t00000000\t0001\t0\t0\t0\t0000FFFF\t0\t0\t0\n"
        );
        assert_eq!(proc_net_route_has_default_ipv4(&local_only), Ok(false));
    }

    #[test]
    fn active_default_ipv4_route_returns_true() {
        let active = format!(
            "{HEADER}\n\
             eth0\t00000000\t010011AC\t0003\t0\t0\t0\t00000000\t0\t0\t0\n\
             eth0\t000011AC\t00000000\t0001\t0\t0\t0\t0000FFFF\t0\t0\t0\n"
        );
        assert_eq!(proc_net_route_has_default_ipv4(&active), Ok(true));
    }

    #[test]
    fn down_default_and_nonzero_mask_routes_return_false() {
        let down = format!(
            "{HEADER}\n\
             eth0\t00000000\t010011AC\t0002\t0\t0\t0\t00000000\t0\t0\t0\n"
        );
        assert_eq!(proc_net_route_has_default_ipv4(&down), Ok(false));
        let nonzero_mask = format!(
            "{HEADER}\n\
             eth0\t00000000\t010011AC\t0003\t0\t0\t0\t00FFFFFF\t0\t0\t0\n"
        );
        assert_eq!(proc_net_route_has_default_ipv4(&nonzero_mask), Ok(false));
    }

    #[test]
    fn malformed_route_tables_fail_closed() {
        assert!(proc_net_route_has_default_ipv4("").is_err());
        assert!(proc_net_route_has_default_ipv4("Destination\tGateway\n").is_err());
        let truncated = format!("{HEADER}\neth0\t00000000\t010011AC\t0003\n");
        assert!(proc_net_route_has_default_ipv4(&truncated).is_err());
        let bad_dest =
            format!("{HEADER}\neth0\tZZZZZZZZ\t010011AC\t0003\t0\t0\t0\t00000000\t0\t0\t0\n");
        assert!(proc_net_route_has_default_ipv4(&bad_dest).is_err());
        let bad_flags =
            format!("{HEADER}\neth0\t00000000\t010011AC\t00GG\t0\t0\t0\t00000000\t0\t0\t0\n");
        assert!(proc_net_route_has_default_ipv4(&bad_flags).is_err());
        let bad_mask =
            format!("{HEADER}\neth0\t00000000\t010011AC\t0003\t0\t0\t0\t0000XXXX\t0\t0\t0\n");
        assert!(proc_net_route_has_default_ipv4(&bad_mask).is_err());
        let blank_mid =
            format!("{HEADER}\n\neth0\t00000000\t010011AC\t0003\t0\t0\t0\t00000000\t0\t0\t0\n");
        assert!(proc_net_route_has_default_ipv4(&blank_mid).is_err());
        let ten_cols =
            format!("{HEADER}\neth0\t00000000\t010011AC\t0003\t0\t0\t0\t00000000\t0\t0\n");
        assert!(proc_net_route_has_default_ipv4(&ten_cols).is_err());
        let plus_prefixed =
            format!("{HEADER}\neth0\t+0000000\t010011AC\t0003\t0\t0\t0\t00000000\t0\t0\t0\n");
        assert!(proc_net_route_has_default_ipv4(&plus_prefixed).is_err());
        let lowercase_hex =
            format!("{HEADER}\neth0\t00000000\t010011ac\t000a\t0\t0\t0\t00000000\t0\t0\t0\n");
        assert!(proc_net_route_has_default_ipv4(&lowercase_hex).is_err());
    }
}
