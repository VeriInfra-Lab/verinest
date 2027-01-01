//! Real non-mock symmetry tests binding `CenterState` (Scheme 2 capability gate)
//! with real SQLite-backed `ControllerJournal` / `ControllerApplication`.
#![cfg(unix)]

#[path = "../../../shared/protocol/tests/support/lifecycle.rs"]
mod wire;

use sandbox_controller_core as core;
use sandbox_controller_core::maintenance::{MaintenanceLimits, windows::WindowLimits};
use sandproof_center_core::{
    AvailableTemplate, Bounds, CenterState, CreateParameters, DecisionError, LifecycleSubmission,
    LifecycleWindow, NodeMode, NodeRegistration, NodeRole, TenantBudget,
};
use sandproof_controller_service::{
    AdmissionLimits, BoundedHostConfig, CapacityConfig, ConsolePolicy, ControllerJournal,
    CreateNetworking, CreateOptions, CreateReadiness, HostEvidence, HostSlotContext,
    LifecycleInboxConfig, MaintenanceConfig, NeverCrash, WorkerTransportError,
    application::{
        ApplicationConfig, ApplicationError, Clock, ControllerApplication, DataRelay, HostCapacity,
        HostSlots, LaunchConfiguration, TemplateArtifacts, WorkExecution, WorkRecovery,
    },
    capture::{
        CaptureMaterialRetirementRequest, CaptureRequestEndObservation, CaptureRequestEndOutcome,
        CaptureWorkerBinding, CommittedCaptureExpectation, FullCaptureLaunchPermit,
        FullCaptureResult, FullCaptureWorkRequest, HostEpochObservation, HostEpochRequirement,
        MaterialRetirementObservation, MaterialRetirementPermit, OriginalContinueExitObservation,
        OriginalContinueWorkRequest, PauseWorkRequest, PreparedFullCapture, RawSourceObservation,
        RestoreActivationPermit, RestoreCandidateExitObservation, RestoreWorkRequest,
        SourceObservationConfig, SourceObservationRequirement, SourceProcessIdentity,
    },
    physical_storage::{PhysicalPool, PhysicalStorageProfile, PoolRole},
    templates::{ComputeLimits, ResourceShape, TemplateArtifact, TemplateBinding},
};
use sandproof_protocol::{
    ResourceEvidence, ResourceRef, TenantId, WorkAction, WorkOutcome, WorkReceipt,
    lifecycle::{
        AcceptedLifecycleIntent, AuthenticatedCenterContext, CenterIdentity, ContentDigest,
        CreateObservation, CurrentCreateReadiness, CurrentReadyFacts, CurrentResumeReadiness,
        OperationKey, SessionId, TerminalLifecycleObservation, TerminalStatus, UnloadOutcome,
        VmCompatibility, WritableDrive,
    },
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    path::Path,
    sync::{
        Arc, Mutex,
        atomic::{AtomicI64, Ordering},
    },
};
use tempfile::TempDir;

const NAMESPACE: &str = "0123456789abcdef";
const MIB: u64 = 1024 * 1024;
const GIB: u64 = 1024 * 1024 * 1024;
const SCALAR_BYTES: u64 = 4096;
const OPTIONS_BYTES: u64 = CreateOptions::MAX_ENCODED_BYTES as u64;
const HOST_METADATA_BYTES: u64 = 768 * MIB;

struct GraphDims {
    logical: u64,
    attempts: u64,
    receipts: u64,
    records: u64,
    references: u64,
    policy_copies: u64,
    sql_rows: u64,
    operations: u64,
}

const fn ceil_mib(value: u64) -> u64 {
    value.div_ceil(MIB) * MIB
}

fn graph_dims(ops: u64) -> GraphDims {
    assert!((3..=128).contains(&ops));
    let retry = sandbox_controller_core::DEFAULT_RETRY_LIMIT;
    let logical_base = 10;
    let attempts_base = logical_base * (retry + 1);
    let receipts_base = attempts_base * 2;
    let records_base = 11 + logical_base + attempts_base;
    let references_base = 2 * attempts_base + 4 + 2;
    let policy_copies_base = 3 + 1 + 1 + 1 + 3 * (retry + 1);
    let sql_rows_base = 1 + 2 + attempts_base + receipts_base + logical_base + 7;

    let logical = logical_base + 6;
    let attempts = logical * (retry + 1);
    let receipts = attempts * 2;
    let records = records_base + (logical - logical_base) + (attempts - attempts_base) + 3;
    let references = references_base + 2 * (attempts - attempts_base) + 8;
    let sql_rows = sql_rows_base
        + (attempts - attempts_base)
        + (receipts - receipts_base)
        + (logical - logical_base)
        + 1;

    let factor = ops - 2;
    let plan_refs = if ops == 3 { 0 } else { 2 * ops * ops };
    GraphDims {
        logical: logical * factor,
        attempts: attempts * factor,
        receipts: receipts * factor,
        records: records * factor,
        references: references * factor + plan_refs,
        policy_copies: policy_copies_base * factor,
        sql_rows: sql_rows * factor,
        operations: ops,
    }
}

fn ops_py_maintenance(ops: u64, max_active: u64, retention: u64) -> (MaintenanceConfig, u64, u64) {
    let g = graph_dims(ops);
    let max_input = 8192_u64;
    let max_receipt = 16_384_u64;
    let max_tail_inputs = 1000_u64;
    let max_tail_bytes = 4 * MIB;
    let lease = g.attempts * (max_input + SCALAR_BYTES)
        + (g.attempts + g.receipts) * max_receipt
        + g.logical * (max_input + SCALAR_BYTES)
        + 4 * max_input
        + 3 * OPTIONS_BYTES
        + g.sql_rows * SCALAR_BYTES;

    let live = max_active.max(retention);
    let base = 1 + max_active + 2;
    let max_retained = 128_u64.max(retention * 8_u64.max(g.operations * 2));
    let max_records = 10_000_u64.max(base + live * g.records + max_retained + 1024);
    let max_references = 4_194_304_u64.max(live * (g.references + g.policy_copies * 16) + 1024);
    let min_single_ckpt =
        (base + 6 + g.records + g.references + 2) * SCALAR_BYTES + g.policy_copies * 9;
    let per_sb_ckpt = (g.records + g.references + 2) * SCALAR_BYTES + g.policy_copies * 256;
    let needed_ckpt = min_single_ckpt
        .max((base + 6) * SCALAR_BYTES + live * per_sb_ckpt + max_retained * SCALAR_BYTES);
    let max_ckpt = (32 * MIB).max(ceil_mib(needed_ckpt));
    let scratch = (64 * MIB).max(2 * max_ckpt);
    let inbox_sql_bytes =
        (retention * (4 * 4096 + ops * 8192 + 2 * 32_768 + 4096 + 4 * 8192) + 8192) + 48;
    let source_work_rows = retention * (ops - 2);
    let source_work_sql_bytes = (8192 + 48) + source_work_rows * 352_336;
    let max_sql_rows =
        8192_u64.max(live * g.sql_rows + source_work_rows + 2 + 10 + max_active + 1024);
    let fixed_sql =
        211 + 256 * 1024 + max_active * SCALAR_BYTES + inbox_sql_bytes + source_work_sql_bytes;
    let max_sql_bytes = (256 * MIB).max(ceil_mib(fixed_sql + live * lease));

    let page = 4096_u64;
    let logical_db = max_sql_bytes + 2 * max_ckpt + 2 * max_tail_bytes;
    let rows_db = max_sql_rows + 2 * max_tail_inputs + 2;
    let min_db = 8 * logical_db + (8 * rows_db + 64) * page;
    let max_db = (4 * GIB).max(ceil_mib(min_db));
    let frame = page + 24;
    let max_wal = ceil_mib(32 + (max_db / page) * frame + 65_536 + frame);
    let frames = max_wal.div_ceil(frame);
    let max_shm = ceil_mib(frames.div_ceil(4062).max(1) * 32_768);
    let online = max_db + max_wal + max_shm + scratch;
    let cleanup_reserve = online + HOST_METADATA_BYTES;

    let maintenance = MaintenanceConfig {
        max_operations_per_sandbox: ops,
        capacity: Some(CapacityConfig {
            max_live_sandboxes: 64_u64.max(retention * 2),
            max_sql_rows,
            max_sql_bytes,
            max_sql_value_bytes: 16 * MIB,
            max_receipt_bytes: max_receipt,
            max_transaction_inputs: 4,
            max_transaction_bytes: 32_768,
            max_database_bytes: max_db,
            max_wal_bytes: max_wal,
            max_shm_bytes: max_shm,
            checkpoint_scratch_bytes: scratch,
            max_online_storage_bytes: online,
        }),
        retention_ms: 60_000,
        max_checkpoint_bytes: max_ckpt,
        max_records,
        max_references,
        max_tail_inputs,
        max_tail_bytes,
        max_input_bytes: max_input,
        prune_batch_rows: 7,
    };
    (maintenance, max_retained, cleanup_reserve)
}

fn ops_py_bounded_host(
    db_path: &Path,
    slots: u64,
    max_retained_results: u64,
    cleanup_reserve_bytes: u64,
) -> BoundedHostConfig {
    let root = db_path.parent().expect("db parent");
    BoundedHostConfig {
        console_policy: Some(ConsolePolicy::Discard),
        uid_base: 1000,
        uplink_base: 8,
        max_data_routes_per_slot: 4,
        max_data_routes_global: 8,
        data_route_control_reserve: 1,
        maintenance: MaintenanceLimits {
            max_host_slots: slots,
            max_retained_results,
            windows: WindowLimits::new(2, 1000).unwrap(),
        },
        physical_storage: Some(PhysicalStorageProfile {
            version: 1,
            coordination_file: root.join("physical-profile"),
            pools: vec![PhysicalPool {
                role: PoolRole::Runtime,
                namespace: NAMESPACE.into(),
                database: db_path.into(),
                node_state_dir: root.join("node"),
                chroot_base: root.join("jails"),
                rootfs_budget_bytes: 2 * GIB,
                max_host_slots: slots,
                kernel_copy_bytes: 64 * MIB,
                runtime_copy_bytes: 16 * MIB,
                cleanup_reserve_bytes,
                host_metadata_bytes: HOST_METADATA_BYTES,
                host_metadata_inodes: 2048,
                jail_inodes_per_slot: 12,
            }],
            public_build: None,
            host_template_caches: vec![],
            service_data: vec![],
            filesystem_overhead_bytes: 4 * MIB,
            filesystem_overhead_inodes: 4096,
        }),
    }
}

fn inbox_config(ops: u16, sessions: u16) -> LifecycleInboxConfig {
    let node = wire::node("host-a");
    LifecycleInboxConfig {
        center: CenterIdentity {
            deployment: node.deployment_id.clone(),
            center: "center-1".try_into().unwrap(),
        },
        node,
        host_epoch: Some(
            sandproof_controller_service::capture::HostEpochRegistration {
                version: 1,
                boot_id: "sym-boot".into(),
                policy: ContentDigest::from_sha256([7; 32]),
            },
        ),
        max_sessions: sessions,
        max_operations_per_session: ops,
        max_options_bytes: 4096,
        max_profile_bytes: 4096,
        max_manifest_bytes: 32_768,
    }
}

fn source_config() -> SourceObservationConfig {
    SourceObservationConfig {
        max_work_bytes: 65_536,
        max_configuration_bytes: 16_384,
        max_executable_bytes: 64 * MIB,
        max_kernel_bytes: 256 * MIB,
        max_disk_bytes: 2 * GIB,
        max_material_bytes: 16 * GIB,
    }
}

fn host_template() -> TemplateBinding {
    TemplateBinding {
        guest: None,
        template_id: "base".into(),
        revision: "r1".into(),
        owner: None,
        kernel: TemplateArtifact {
            path: "/protected-cache/kernel".into(),
            sha256: "a".repeat(64),
            size_bytes: 4096,
        },
        rootfs: TemplateArtifact {
            path: "/protected-cache/rootfs".into(),
            sha256: "b".repeat(64),
            size_bytes: 4096,
        },
        resources: ResourceShape {
            cpu_count: 1,
            memory_mib: 128,
            host_memory_bytes: 129 * MIB,
            disk_bytes: 4096,
        },
        envd_version: "0.9.0".into(),
        startup: None,
    }
}

fn internal_template() -> sandproof_controller_service::InternalTemplate {
    let local = host_template();
    sandproof_controller_service::InternalTemplate {
        revision: "template-revision".try_into().unwrap(),
        digest: local.canonical_digest().unwrap(),
        registered: local.clone(),
        local,
    }
}

fn compute_limits() -> ComputeLimits {
    ComputeLimits {
        max_vcpus_global: 4,
        max_vcpus_per_tenant: 4,
        max_memory_bytes_global: 512 * MIB,
        max_memory_bytes_per_tenant: 512 * MIB,
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct SymmetryEvidence {
    resource: ResourceRef,
    command: core::Command,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    source: Option<SourceProcessIdentity>,
}

impl ResourceEvidence for SymmetryEvidence {
    fn resource(&self) -> &ResourceRef {
        &self.resource
    }
}

impl HostEvidence for SymmetryEvidence {
    fn validates(&self, command: &core::Command) -> bool {
        self.command == *command
    }

    fn source_process_identity(
        &self,
        command: &core::Command,
        resource: &ResourceRef,
    ) -> Option<SourceProcessIdentity> {
        (self.command == *command
            && self.resource == *resource
            && matches!(
                command,
                core::Command::PrepareVm { .. } | core::Command::ActivateVm { .. }
            ))
        .then(|| self.source.clone())
        .flatten()
    }

    fn capture_manifest_digest(&self, command: &core::Command) -> Option<ContentDigest> {
        (self.command == *command
            && matches!(
                command,
                core::Command::SealSnapshot { .. } | core::Command::CommitSnapshot { .. }
            ))
        .then_some(ContentDigest::from_sha256([9; 32]))
    }

    fn capture_material_bytes(&self, command: &core::Command) -> Option<u64> {
        self.capture_manifest_digest(command).map(|_| 4096)
    }
}

#[derive(Default)]
struct SymmetryHostState {
    configs: BTreeMap<(u64, core::Generation), (String, CreateOptions)>,
    sealed_actions: Vec<WorkAction<core::EffectId>>,
    executed: Vec<(WorkAction<core::EffectId>, Option<SourceProcessIdentity>)>,
    next_pid: u32,
    current_source: Option<SourceProcessIdentity>,
}

struct SymmetryClock(AtomicI64);
impl Clock for SymmetryClock {
    fn now_ms(&self) -> Result<i64, ApplicationError> {
        Ok(self.0.load(Ordering::SeqCst))
    }
}

struct SymmetryHost(Arc<Mutex<SymmetryHostState>>);

impl SymmetryHost {
    fn make_receipt(
        action: &WorkAction<core::EffectId>,
        source: Option<SourceProcessIdentity>,
    ) -> WorkReceipt<SymmetryEvidence> {
        WorkReceipt {
            identity: action.identity.clone(),
            outcome: WorkOutcome::ObservedSuccess(SymmetryEvidence {
                resource: action.identity.resource.clone(),
                command: action.command.command().clone(),
                source,
            }),
        }
    }

    fn record_executed(
        &self,
        action: &WorkAction<core::EffectId>,
        source: Option<SourceProcessIdentity>,
    ) -> WorkReceipt<SymmetryEvidence> {
        let mut st = self.0.lock().unwrap();
        if !st.executed.iter().any(|(a, _)| a == action) {
            st.executed.push((action.clone(), source.clone()));
        }
        Self::make_receipt(action, source)
    }

    fn lookup_executed(
        &self,
        action: &WorkAction<core::EffectId>,
    ) -> Option<WorkReceipt<SymmetryEvidence>> {
        self.0
            .lock()
            .unwrap()
            .executed
            .iter()
            .find(|(a, _)| {
                a == action
                    || (a.identity.logical_action.as_str() == "speculative-0"
                        && a.command == action.command
                        && a.identity.sandbox == action.identity.sandbox
                        && a.identity.operation == action.identity.operation
                        && a.identity.epoch == action.identity.epoch
                        && a.identity.generation == action.identity.generation
                        && a.identity.resource == action.identity.resource)
            })
            .map(|(_, src)| Self::make_receipt(action, src.clone()))
    }

    fn next_source(&self) -> SourceProcessIdentity {
        let mut st = self.0.lock().unwrap();
        st.next_pid += 1;
        let source = SourceProcessIdentity {
            pid: 4000 + st.next_pid,
            start_time_ticks: 9000 + u64::from(st.next_pid),
            boot_id: "sym-boot".into(),
        };
        st.current_source = Some(source.clone());
        source
    }
}

impl sandproof_controller_service::application::WorkEvidence for SymmetryHost {
    type Evidence = SymmetryEvidence;
}

struct PreparedSymCapture {
    action: WorkAction<core::EffectId>,
    binding: CaptureWorkerBinding,
    state: Arc<Mutex<SymmetryHostState>>,
}

impl PreparedFullCapture<SymmetryEvidence> for PreparedSymCapture {
    fn binding(&self) -> CaptureWorkerBinding {
        self.binding.clone()
    }

    fn release(
        self: Box<Self>,
        _permit: FullCaptureLaunchPermit,
    ) -> FullCaptureResult<SymmetryEvidence> {
        self.state
            .lock()
            .unwrap()
            .sealed_actions
            .push(self.action.clone());
        FullCaptureResult::Captured(SymmetryHost::make_receipt(&self.action, None))
    }
}

impl WorkExecution for SymmetryHost {
    fn propose_lifecycle_full(
        &self,
        pause: &PauseWorkRequest,
        _source: &SourceObservationRequirement,
        _has_frozen_roster: bool,
    ) -> Result<FullCaptureWorkRequest, ApplicationError> {
        Ok(FullCaptureWorkRequest {
            pause: pause.clone(),
            compatibility: VmCompatibility {
                snapshot_format: 1,
                tool: ContentDigest::from_sha256([1; 32]),
                cpu: ContentDigest::from_sha256([2; 32]),
                devices: ContentDigest::from_sha256([3; 32]),
                image_configuration: ContentDigest::from_sha256([4; 32]),
                writable_drives: vec![WritableDrive {
                    drive_id: "rootfs".try_into().unwrap(),
                    jail_relative_path: "rootfs.ext4".into(),
                }],
            },
            state_bytes: 4096,
            memory_bytes: 4096,
            disk_bytes: 4096,
            api_timeout_ms: 1000,
            worker_timeout_ms: 1000,
        })
    }

    fn prepare_lifecycle_capture_worker(
        &self,
        action: &WorkAction<core::EffectId>,
        _full: &FullCaptureWorkRequest,
        _source: &SourceObservationRequirement,
    ) -> Result<Box<dyn PreparedFullCapture<Self::Evidence>>, ApplicationError> {
        let binding = CaptureWorkerBinding::new(
            SourceProcessIdentity {
                pid: 2235,
                start_time_ticks: 6679,
                boot_id: "sym-boot".into(),
            },
            ContentDigest::from_sha256([5; 32]),
        )
        .map_err(|_| ApplicationError::Busy)?;
        Ok(Box::new(PreparedSymCapture {
            action: action.clone(),
            binding,
            state: Arc::clone(&self.0),
        }))
    }

    fn execute_lifecycle_capture_action(
        &self,
        action: &WorkAction<core::EffectId>,
        _full: &FullCaptureWorkRequest,
        _source: &SourceObservationRequirement,
        _worker: Option<&CaptureWorkerBinding>,
        committed: Option<&CommittedCaptureExpectation>,
    ) -> Result<WorkReceipt<Self::Evidence>, WorkerTransportError> {
        if matches!(
            action.command.command(),
            core::Command::StopVm { .. }
                | core::Command::CleanupVm { .. }
                | core::Command::CleanupSlot { .. }
        ) && committed.is_none()
        {
            return Err(WorkerTransportError::ConnectionLost);
        }
        Ok(Self::make_receipt(action, None))
    }

    fn execute_lifecycle_restore_action(
        &self,
        action: &WorkAction<core::EffectId>,
        _work: &RestoreWorkRequest,
        activation: Option<&RestoreActivationPermit>,
    ) -> Result<WorkReceipt<Self::Evidence>, WorkerTransportError> {
        let is_activate = matches!(action.command.command(), core::Command::ActivateVm { .. });
        if is_activate && activation.is_none() {
            return Err(WorkerTransportError::ConnectionLost);
        }
        let source = if matches!(
            action.command.command(),
            core::Command::PrepareVm { .. } | core::Command::ActivateVm { .. }
        ) {
            Some(
                self.0
                    .lock()
                    .unwrap()
                    .current_source
                    .clone()
                    .unwrap_or_else(|| SourceProcessIdentity {
                        pid: 4001,
                        start_time_ticks: 9001,
                        boot_id: "sym-boot".into(),
                    }),
            )
        } else {
            None
        };
        Ok(self.record_executed(action, source))
    }

    fn execute(
        &self,
        action: &WorkAction<core::EffectId>,
    ) -> Result<WorkReceipt<Self::Evidence>, WorkerTransportError> {
        let source = if matches!(action.command.command(), core::Command::PrepareVm { .. }) {
            Some(self.next_source())
        } else if matches!(action.command.command(), core::Command::ActivateVm { .. }) {
            self.0.lock().unwrap().current_source.clone()
        } else {
            None
        };
        Ok(self.record_executed(action, source))
    }

    fn retire_lifecycle_material(
        &self,
        request: &CaptureMaterialRetirementRequest,
        plan: &[u8],
        _permit: &MaterialRetirementPermit,
    ) -> Result<MaterialRetirementObservation, ApplicationError> {
        let work_binding = request
            .binding_digest()
            .map_err(|_| ApplicationError::Invalid)?;
        let plan_binding = ContentDigest::from_sha256(Sha256::digest(plan).into());
        Ok(MaterialRetirementObservation {
            work_binding,
            plan_binding,
        })
    }
}

impl WorkRecovery for SymmetryHost {
    fn observe_lifecycle_original_continue_exit(
        &self,
        _action: &WorkAction<core::EffectId>,
        _work: &OriginalContinueWorkRequest,
    ) -> Option<OriginalContinueExitObservation> {
        None
    }

    fn observe_lifecycle_restore_exit(
        &self,
        _action: &WorkAction<core::EffectId>,
        _work: &RestoreWorkRequest,
    ) -> Option<RestoreCandidateExitObservation> {
        None
    }

    fn prepare_lifecycle_material_retirement(
        &self,
        _request: &CaptureMaterialRetirementRequest,
    ) -> Result<Vec<u8>, ApplicationError> {
        Ok(b"symmetry-retirement-plan".to_vec())
    }

    fn observe_lifecycle_capture_request_end(
        &self,
        action: &WorkAction<core::EffectId>,
        full: &FullCaptureWorkRequest,
        source: &SourceObservationRequirement,
        worker: &CaptureWorkerBinding,
    ) -> Option<CaptureRequestEndObservation> {
        if !self.0.lock().unwrap().sealed_actions.contains(action) {
            return None;
        }
        Some(CaptureRequestEndObservation {
            action: action.clone(),
            full_work_binding: full.binding_digest().ok()?,
            worker: worker.clone(),
            source: source.source.clone(),
            outcome: CaptureRequestEndOutcome::Returned { http_status: 204 },
        })
    }

    fn observe_lifecycle_restore_action(
        &self,
        action: &WorkAction<core::EffectId>,
        _work: &RestoreWorkRequest,
    ) -> Option<WorkReceipt<Self::Evidence>> {
        self.lookup_executed(action)
    }

    fn observe(&self, action: &WorkAction<core::EffectId>) -> Option<WorkReceipt<Self::Evidence>> {
        self.lookup_executed(action)
    }

    fn reclaim_incomplete_prepare(
        &self,
        _action: &WorkAction<core::EffectId>,
    ) -> Result<(), ApplicationError> {
        Err(ApplicationError::Busy)
    }

    fn reclaim_incomplete_cleanup(
        &self,
        _action: &WorkAction<core::EffectId>,
    ) -> Result<(), ApplicationError> {
        Ok(())
    }
}

impl HostSlots for SymmetryHost {
    fn bind_host_slot(&self, _: &HostSlotContext, _: bool) -> Result<(), ApplicationError> {
        Ok(())
    }

    fn release_host_slot(&self, _: &HostSlotContext) -> Result<(), ApplicationError> {
        Ok(())
    }

    fn release_lifecycle_host_slot(
        &self,
        _: &HostSlotContext,
        _: &FullCaptureWorkRequest,
        _: &SourceObservationRequirement,
        _: &CommittedCaptureExpectation,
    ) -> Result<(), ApplicationError> {
        Ok(())
    }
}

impl DataRelay for SymmetryHost {
    fn data_gate_drained(&self, _: &HostSlotContext) -> Result<bool, ApplicationError> {
        Ok(true)
    }
}

impl HostCapacity for SymmetryHost {
    fn observe_lifecycle_source(
        &self,
        requirement: &SourceObservationRequirement,
    ) -> Result<RawSourceObservation, WorkerTransportError> {
        Ok(RawSourceObservation {
            work_binding: requirement.work_binding,
            resource: requirement.resource.clone(),
            source: requirement.source.clone(),
            configuration: br#"{"vcpu_count":1}"#.to_vec(),
            executable_sha256: [11; 32],
            kernel_sha256: [12; 32],
            kernel_bytes: 4096,
            disk_bytes: 4096,
        })
    }

    fn observe_host_epoch(
        &self,
        requirement: &HostEpochRequirement,
    ) -> Result<HostEpochObservation, WorkerTransportError> {
        Ok(HostEpochObservation {
            node: requirement.node().clone(),
            registration: requirement.registration().clone(),
        })
    }

    fn available_disk_bytes(&self) -> Result<u64, ApplicationError> {
        Ok(u64::MAX)
    }

    fn available_compute(&self) -> Result<(u64, u64), ApplicationError> {
        Ok((4, 512 * MIB))
    }

    fn validate_physical_storage(
        &self,
        profile: &PhysicalStorageProfile,
        _: &PhysicalPool,
    ) -> Result<(), ApplicationError> {
        profile.validate().map_err(|_| ApplicationError::Busy)
    }
}

impl LaunchConfiguration for SymmetryHost {
    fn put_secret(
        &self,
        _: core::SandboxId,
        _: core::Generation,
        _: &str,
    ) -> Result<(), ApplicationError> {
        Err(ApplicationError::Invalid)
    }

    fn has_secret(
        &self,
        s: core::SandboxId,
        g: core::Generation,
    ) -> Result<bool, ApplicationError> {
        Ok(self.0.lock().unwrap().configs.contains_key(&(s.0, g)))
    }

    fn token_for(
        &self,
        s: core::SandboxId,
        g: core::Generation,
    ) -> Result<String, ApplicationError> {
        self.0
            .lock()
            .unwrap()
            .configs
            .get(&(s.0, g))
            .map(|v| v.0.clone())
            .ok_or(ApplicationError::Busy)
    }

    fn put_bound_launch_config(
        &self,
        s: core::SandboxId,
        g: core::Generation,
        token: &str,
        options: &CreateOptions,
    ) -> Result<(), ApplicationError> {
        let mut st = self.0.lock().unwrap();
        if st.configs.contains_key(&(s.0, g)) {
            return Err(ApplicationError::Conflict);
        }
        st.configs.insert((s.0, g), (token.into(), options.clone()));
        Ok(())
    }

    fn has_bound_launch_config(
        &self,
        s: core::SandboxId,
        g: core::Generation,
        options: &CreateOptions,
    ) -> Result<bool, ApplicationError> {
        let st = self.0.lock().unwrap();
        match st.configs.get(&(s.0, g)) {
            None => Ok(false),
            Some((_, orig)) if orig == options => Ok(true),
            _ => Err(ApplicationError::Conflict),
        }
    }
}

impl TemplateArtifacts for SymmetryHost {
    fn validate_template(&self, template: &TemplateBinding) -> Result<(), ApplicationError> {
        if template.is_valid() {
            Ok(())
        } else {
            Err(ApplicationError::Invalid)
        }
    }
}

fn open_symmetry_app(
    ops: u16,
    slots: u64,
    sessions: u16,
) -> (
    TempDir,
    ControllerApplication<SymmetryHost>,
    Arc<SymmetryClock>,
    AuthenticatedCenterContext,
) {
    let dir = tempfile::tempdir().unwrap();
    let db_path = dir.path().join("controller.db");
    let (maint, max_retained, cleanup_reserve) =
        ops_py_maintenance(u64::from(ops), slots, u64::from(sessions));
    let bounded = ops_py_bounded_host(&db_path, slots, max_retained, cleanup_reserve);
    let mut journal =
        ControllerJournal::open_complete(&db_path, NAMESPACE, bounded, maint, 0).unwrap();
    let inbox = inbox_config(ops, sessions);
    journal
        .initialize_lifecycle_inbox(inbox.clone(), source_config(), &mut NeverCrash)
        .unwrap();
    let ctx = AuthenticatedCenterContext::from_verified_peer_registration(inbox.center, inbox.node);
    let clock = Arc::new(SymmetryClock(AtomicI64::new(100)));
    let app = ControllerApplication::new(
        journal,
        SymmetryHost(Arc::new(Mutex::new(SymmetryHostState::default()))),
        ApplicationConfig {
            public_ipv4_enabled: false,
            limits: AdmissionLimits {
                max_active_global: slots,
                max_active_per_tenant: slots,
                max_disk_bytes_global: cleanup_reserve + 2 * GIB,
                max_disk_bytes_per_tenant: 2 * GIB,
                cleanup_reserve_bytes: cleanup_reserve,
                max_timeout_secs: 600,
                max_lifetime_secs: 3600,
                startup_timeout_secs: 60,
            },
            disk_bytes: 4096,
            file_policy_digest: core::PolicyDigest(1),
            cpu_count: 1,
            memory_mb: 128,
            disk_size_mb: 1,
            envd_version: "0.9.0".into(),
            domain: "verinest.local".into(),
        },
    )
    .with_clock(Arc::clone(&clock) as Arc<dyn Clock>);
    app.establish_lifecycle_host_epoch().unwrap();
    (dir, app, clock, ctx)
}

fn center_state(ops: u16, retention_slots: u16) -> CenterState {
    let host = wire::node("host-a");
    let deployment = host.deployment_id.clone();
    let tpl = internal_template();
    let limit = sandproof_protocol::internal::lifecycle::Resources {
        instances: 2,
        cpu: 4,
        memory_bytes: 512 * MIB,
        disk_bytes: 2 * GIB,
    };
    let state = CenterState::new(
        deployment.clone(),
        Bounds {
            max_nodes: 1,
            max_templates_per_node: 2,
            max_sandboxes: retention_slots,
            operations_per_sandbox: ops,
            max_options_bytes: 4096,
            result_retention_ms: 100,
            platform: limit,
        },
        vec![NodeRegistration {
            identity: host,
            retention_slots,
            role: NodeRole::Runtime,
            limit,
            mode: NodeMode::Accepting,
            healthy_until_ms: 10_000_000,
            free: limit,
            free_execution_slots: 2,
            templates: vec![AvailableTemplate {
                revision: tpl.revision,
                digest: tpl.digest,
            }],
            protocol_version: sandproof_protocol::internal::INTERNAL_PROTOCOL_VERSION,
        }],
        vec![TenantBudget {
            tenant: "1".try_into().unwrap(),
            limit,
        }],
        CenterIdentity {
            deployment,
            center: "center-1".try_into().unwrap(),
        },
        vec![LifecycleWindow {
            owner: "1".try_into().unwrap(),
            window: 1.try_into().unwrap(),
        }],
    )
    .unwrap();
    assert!(!state.host_supports_cycle_compaction());
    state
}

struct SymmetryHarness<'a> {
    app: &'a ControllerApplication<SymmetryHost>,
    clock: &'a SymmetryClock,
    ctx: &'a AuthenticatedCenterContext,
}

fn create_in_both(
    state: &CenterState,
    harness: &SymmetryHarness<'_>,
) -> (CenterState, SessionId, core::SandboxId, u64) {
    let owner: TenantId = "1".try_into().unwrap();
    create_in_both_with_key(
        state,
        harness,
        OperationKey {
            deployment: wire::node("host-a").deployment_id,
            owner,
            window: 1.try_into().unwrap(),
            sequence: 1.try_into().unwrap(),
        },
        100,
    )
}

fn create_in_both_with_key(
    state: &CenterState,
    harness: &SymmetryHarness<'_>,
    key: OperationKey,
    now_ms: u64,
) -> (CenterState, SessionId, core::SandboxId, u64) {
    let owner: TenantId = key.owner.clone();
    let tpl = internal_template();
    let options = serde_json::to_vec(&CreateOptions {
        networking: Some(CreateNetworking {
            allow_internet_access: Some(false),
            network: None,
        }),
        ..CreateOptions::default()
    })
    .unwrap();
    let (creating, intent) = state
        .accept_lifecycle(
            &owner,
            &LifecycleSubmission::Create {
                key,
                parameters: CreateParameters {
                    template_revision: tpl.revision.clone(),
                    template_digest: tpl.digest,
                    resources: sandproof_protocol::internal::lifecycle::Resources {
                        instances: 1,
                        cpu: 1,
                        memory_bytes: 129 * MIB,
                        disk_bytes: 4096,
                    },
                    options,
                    startup_timeout_ms: 60_000,
                    timeout_ms: 600_000,
                    max_lifetime_ms: 3_600_000,
                },
            },
            now_ms,
        )
        .unwrap();
    harness
        .clock
        .0
        .store(i64::try_from(now_ms).unwrap(), Ordering::SeqCst);
    let work = harness
        .app
        .record_lifecycle_intent(&intent, harness.ctx)
        .unwrap();
    assert!(work.current);
    let created = harness
        .app
        .advance_lifecycle_create_with_verification(
            &intent,
            harness.ctx,
            Some(tpl),
            compute_limits(),
            None,
        )
        .unwrap();
    let sandbox = created.local.unwrap().sandbox;
    harness
        .clock
        .0
        .store(i64::try_from(now_ms + 10).unwrap(), Ordering::SeqCst);
    let obs = harness
        .app
        .observe_lifecycle_create(&intent, harness.ctx)
        .unwrap();
    let CreateReadiness::Observed(ready) = obs.readiness else {
        panic!(
            "expected Observed create readiness, got {:?}",
            obs.readiness
        );
    };
    let running = creating
        .accept_lifecycle_create_observation(&CreateObservation {
            request: intent.clone(),
            current_request: obs.current_request,
            historical_create_succeeded: true,
            readiness: CurrentCreateReadiness::Observed {
                facts: CurrentReadyFacts {
                    started_at_ms: ready.started_at_ms,
                    end_at_ms: ready.end_at_ms,
                    max_end_at_ms: ready.max_end_at_ms,
                    startup_deadline_ms: ready.startup_deadline_ms,
                    observed_at_ms: ready.observed_at_ms,
                },
            },
        })
        .unwrap();
    (running, intent.request.binding.session, sandbox, 1)
}

fn step_unload_both(
    state: &CenterState,
    harness: &SymmetryHarness<'_>,
    session: &SessionId,
    expected_version: u64,
    now_ms: u64,
) -> (CenterState, AcceptedLifecycleIntent) {
    let owner: TenantId = "1".try_into().unwrap();
    let (unloading, unload_intent) = state
        .accept_lifecycle(
            &owner,
            &LifecycleSubmission::Unload {
                key: state.next_sdk_operation_key(&owner).unwrap(),
                session: session.clone(),
                expected_version,
            },
            now_ms,
        )
        .unwrap();
    let work = harness
        .app
        .record_lifecycle_intent(&unload_intent, harness.ctx)
        .unwrap();
    let sandbox = work.local.unwrap().sandbox;
    let node = unload_intent.request.binding.node.clone();
    assert!(
        harness
            .app
            .advance_recorded_lifecycle_unload(&unload_intent, &node)
            .unwrap()
    );
    harness
        .clock
        .0
        .store(i64::try_from(now_ms + 5).unwrap(), Ordering::SeqCst);
    let obs = harness
        .app
        .observe_lifecycle_unloaded(&unload_intent, harness.ctx)
        .unwrap();
    assert!(matches!(obs.outcome, UnloadOutcome::Unloaded { .. }));
    // Drain PR-6 post-commit lazy reclaim so the host slot is released and
    // subsequent Create/Destroy steps proceed just as under scheduler.rs.
    let _ = harness.app.advance_current_workflow(sandbox);
    let unloaded = unloading
        .accept_lifecycle_unload_observation(&obs, now_ms + 5)
        .unwrap();
    (unloaded, unload_intent)
}

fn step_resume_both(
    state: &CenterState,
    harness: &SymmetryHarness<'_>,
    session: &SessionId,
    expected_version: u64,
    now_ms: u64,
) -> (CenterState, AcceptedLifecycleIntent) {
    let owner: TenantId = "1".try_into().unwrap();
    let (resuming, resume_intent) = state
        .accept_lifecycle(
            &owner,
            &LifecycleSubmission::Resume {
                key: state.next_sdk_operation_key(&owner).unwrap(),
                session: session.clone(),
                expected_version,
            },
            now_ms,
        )
        .unwrap();
    harness
        .app
        .record_lifecycle_intent(&resume_intent, harness.ctx)
        .unwrap();
    let node = resume_intent.request.binding.node.clone();
    assert!(
        harness
            .app
            .advance_recorded_lifecycle_resume(&resume_intent, &node, compute_limits())
            .unwrap()
    );
    harness
        .clock
        .0
        .store(i64::try_from(now_ms + 5).unwrap(), Ordering::SeqCst);
    let obs = harness
        .app
        .observe_lifecycle_resume(&resume_intent, harness.ctx)
        .unwrap();
    assert!(matches!(
        obs.readiness,
        CurrentResumeReadiness::Observed { .. }
    ));
    let running = resuming.accept_lifecycle_resume_observation(&obs).unwrap();
    (running, resume_intent)
}

fn destroy_and_settle_both(
    state: &CenterState,
    harness: &SymmetryHarness<'_>,
    session: &SessionId,
    sandbox: core::SandboxId,
    expected_version: u64,
    now_ms: u64,
) -> CenterState {
    let owner: TenantId = "1".try_into().unwrap();
    let (terminating, destroy_intent) = state
        .accept_lifecycle(
            &owner,
            &LifecycleSubmission::Destroy {
                key: state.next_sdk_operation_key(&owner).unwrap(),
                session: session.clone(),
                expected_version,
            },
            now_ms,
        )
        .unwrap();
    let work = harness
        .app
        .record_lifecycle_intent(&destroy_intent, harness.ctx)
        .unwrap();
    assert!(work.terminal);
    harness
        .clock
        .0
        .store(i64::try_from(now_ms + 5).unwrap(), Ordering::SeqCst);
    let _ = harness.app.accept_due_work();
    let _ = harness.app.advance_current_workflow(sandbox);
    for _ in 0..6 {
        let _ = harness.app.maintain().unwrap();
        if harness
            .app
            .lifecycle_destroy_cleaned(&destroy_intent, harness.ctx)
            .unwrap()
        {
            break;
        }
    }
    assert!(
        harness
            .app
            .lifecycle_destroy_cleaned(&destroy_intent, harness.ctx)
            .unwrap()
    );
    let cleaned = terminating
        .accept_lifecycle_terminal_observation(
            &TerminalLifecycleObservation {
                request: destroy_intent,
                status: TerminalStatus::Cleaned,
            },
            now_ms + 10,
        )
        .unwrap();
    assert!(cleaned.is_valid());
    assert!(cleaned.sandboxes()[0].released());
    cleaned
}

#[test]
fn ops_32_drives_fourteen_full_cycles_plus_unload_and_destroy_without_compaction() {
    let (_dir, app, clock, ctx) = open_symmetry_app(32, 2, 2);
    let harness = SymmetryHarness {
        app: &app,
        clock: &clock,
        ctx: &ctx,
    };
    let initial = center_state(32, 2);
    let (mut state, session, sandbox, mut version) = create_in_both(&initial, &harness);

    let mut now_ms = 200_u64;
    for _round in 1..=14 {
        let (unloaded, u_intent) = step_unload_both(&state, &harness, &session, version, now_ms);
        let (running, r_intent) = step_resume_both(
            &unloaded,
            &harness,
            &session,
            u_intent.accepted_version,
            now_ms + 10,
        );
        state = running;
        version = r_intent.accepted_version;
        now_ms += 20;
    }
    assert_eq!(version, 29);
    assert_eq!(state.sandboxes()[0].operations().len(), 29);
    assert!(state.sandboxes()[0].compacted_cycle_spans.is_empty());

    let (unloaded, u30) = step_unload_both(&state, &harness, &session, version, now_ms);
    assert_eq!(u30.accepted_version, 30);
    assert_eq!(unloaded.sandboxes()[0].operations().len(), 30);

    let cleaned = destroy_and_settle_both(
        &unloaded,
        &harness,
        &session,
        sandbox,
        u30.accepted_version,
        now_ms + 20,
    );
    assert_eq!(cleaned.sandboxes()[0].operations().len(), 31);
    assert_eq!(cleaned.sandboxes()[0].current_version(), Some(31));
}

#[test]
fn ops_8_symmetry_rejects_round_four_unload_and_allows_destroy_on_both() {
    let (_dir, app, clock, ctx) = open_symmetry_app(8, 2, 2);
    let harness = SymmetryHarness {
        app: &app,
        clock: &clock,
        ctx: &ctx,
    };
    let initial = center_state(8, 2);
    let (mut state, session, sandbox, mut version) = create_in_both(&initial, &harness);

    let mut now_ms = 200_u64;
    for _round in 1..=3 {
        let (unloaded, u_intent) = step_unload_both(&state, &harness, &session, version, now_ms);
        let (running, r_intent) = step_resume_both(
            &unloaded,
            &harness,
            &session,
            u_intent.accepted_version,
            now_ms + 10,
        );
        state = running;
        version = r_intent.accepted_version;
        now_ms += 20;
    }
    assert_eq!(version, 7);
    assert_eq!(state.sandboxes()[0].operations().len(), 7);

    let owner: TenantId = "1".try_into().unwrap();
    assert_eq!(
        state.accept_lifecycle(
            &owner,
            &LifecycleSubmission::Unload {
                key: state.next_sdk_operation_key(&owner).unwrap(),
                session: session.clone(),
                expected_version: 7,
            },
            now_ms,
        ),
        Err(DecisionError::Capacity)
    );

    let cleaned = destroy_and_settle_both(&state, &harness, &session, sandbox, 7, now_ms + 10);
    assert_eq!(cleaned.sandboxes()[0].operations().len(), 8);
    assert_eq!(cleaned.sandboxes()[0].current_version(), Some(8));
}

#[test]
fn ops_py_dynamic_host_config_initializes_real_sqlite_journal_for_8_16_32() {
    for ops in [8_u16, 16, 32] {
        let dir = tempfile::tempdir().unwrap();
        let db_path = dir.path().join("controller.db");
        let (maint, max_retained, cleanup_reserve) = ops_py_maintenance(u64::from(ops), 2, 4);
        let bounded = ops_py_bounded_host(&db_path, 2, max_retained, cleanup_reserve);
        let mut journal =
            ControllerJournal::open_complete(&db_path, NAMESPACE, bounded, maint, 0).unwrap();
        let inbox = inbox_config(ops, 4);
        journal
            .initialize_lifecycle_inbox(inbox, source_config(), &mut NeverCrash)
            .unwrap();
        let stored_inbox = journal.lifecycle_inbox_configuration().unwrap().unwrap();
        assert_eq!(stored_inbox.max_operations_per_session, ops);
        assert_eq!(stored_inbox.max_sessions, 4);
    }
}

fn load_ops_py_host_json(
    dir: &Path,
    ops: u16,
    slots: u64,
    ret: u16,
) -> (MaintenanceConfig, u64, u64, u64) {
    let sdk_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../sdk/python");
    let script = format!(
        "import json; from pathlib import Path; from verinest.ops import build_host_config; \
         cfg = build_host_config(state_dir=Path({st:?}), capture_layout_parent=Path('/tmp/vn-sym'), \
         deployment_id='dep-sym', center_id='center-1', max_active={slots}, retention_slots={ret}, \
         operations_per_sandbox={ops}); print(json.dumps(cfg))",
        st = dir.join("st").display().to_string(),
    );
    let output = std::process::Command::new("python3")
        .env("PYTHONPATH", &sdk_root)
        .args(["-c", &script])
        .output()
        .expect("run python3 for ops.py build_host_config");
    assert!(
        output.status.success(),
        "ops.py failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let parsed: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let native = &parsed["native"];
    let maint: MaintenanceConfig = serde_json::from_value(native["maintenance"].clone()).unwrap();
    let max_retained = native["bounded_host"]["maintenance"]["max_retained_results"]
        .as_u64()
        .unwrap();
    let cleanup_reserve = native["cleanup_reserve_bytes"].as_u64().unwrap();
    let max_material = parsed["source_observation"]["max_material_bytes"]
        .as_u64()
        .unwrap();
    (maint, max_retained, cleanup_reserve, max_material)
}

fn open_ops_py_app(
    ops: u16,
    slots: u64,
    sessions: u16,
) -> (
    TempDir,
    ControllerApplication<SymmetryHost>,
    Arc<SymmetryClock>,
    AuthenticatedCenterContext,
) {
    let dir = tempfile::tempdir().unwrap();
    let db_path = dir.path().join("controller.db");
    let (maint, max_retained, cleanup_reserve, max_material) =
        load_ops_py_host_json(dir.path(), ops, slots, sessions);
    let bounded = ops_py_bounded_host(&db_path, slots, max_retained, cleanup_reserve);
    let mut journal =
        ControllerJournal::open_complete(&db_path, NAMESPACE, bounded, maint, 0).unwrap();
    let inbox = inbox_config(ops, sessions);
    let mut src = source_config();
    src.max_material_bytes = max_material;
    journal
        .initialize_lifecycle_inbox(inbox.clone(), src, &mut NeverCrash)
        .unwrap();
    let ctx = AuthenticatedCenterContext::from_verified_peer_registration(inbox.center, inbox.node);
    let clock = Arc::new(SymmetryClock(AtomicI64::new(100)));
    let app = ControllerApplication::new(
        journal,
        SymmetryHost(Arc::new(Mutex::new(SymmetryHostState::default()))),
        ApplicationConfig {
            public_ipv4_enabled: false,
            limits: AdmissionLimits {
                max_active_global: slots,
                max_active_per_tenant: slots,
                max_disk_bytes_global: cleanup_reserve + 2 * GIB,
                max_disk_bytes_per_tenant: 2 * GIB,
                cleanup_reserve_bytes: cleanup_reserve,
                max_timeout_secs: 600,
                max_lifetime_secs: 3600,
                startup_timeout_secs: 60,
            },
            disk_bytes: 4096,
            file_policy_digest: core::PolicyDigest(1),
            cpu_count: 1,
            memory_mb: 128,
            disk_size_mb: 1,
            envd_version: "0.9.0".into(),
            domain: "verinest.local".into(),
        },
    )
    .with_clock(Arc::clone(&clock) as Arc<dyn Clock>);
    app.establish_lifecycle_host_epoch().unwrap();
    (dir, app, clock, ctx)
}

fn fill_all_retention_slots(ops: u16, slots: u64, retention: u16) {
    let (_dir, app, clock, ctx) = open_ops_py_app(ops, slots, retention);
    let harness = SymmetryHarness {
        app: &app,
        clock: &clock,
        ctx: &ctx,
    };
    let mut state = center_state(ops, retention);
    let owner: TenantId = "1".try_into().unwrap();
    let mut now_ms = 200_u64;
    for idx in 1..=retention {
        let key = state.next_sdk_operation_key(&owner).unwrap();
        let (running, session, _sandbox, version) =
            create_in_both_with_key(&state, &harness, key, now_ms);
        if u64::from(idx) <= u64::from(retention) - slots {
            let (unloaded, _) =
                step_unload_both(&running, &harness, &session, version, now_ms + 20);
            state = unloaded;
        } else {
            state = running;
        }
        now_ms += 40;
    }
    assert_eq!(state.sandboxes().len(), usize::from(retention));
}

#[test]
fn ops_py_generated_config_admits_all_retained_sandboxes_in_real_sqlite_journal() {
    fill_all_retention_slots(32, 2, 4);
    for (ops, slots, ret) in [(8, 2, 4), (16, 2, 4), (40, 2, 4), (45, 2, 4), (128, 1, 1)] {
        fill_all_retention_slots(ops, slots, ret);
    }
}
