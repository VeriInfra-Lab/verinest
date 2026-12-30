//! Only complete component-test deployments. No production compatibility mode.
#[allow(dead_code, reason = "shared original application test fixture")]
#[path = "../../tests/support/lifecycle_application.rs"]
pub(crate) mod lifecycle_application;
pub(crate) mod unload_watch;
use super::*;
pub(super) use lifecycle_application::fixture::complete_fixture as fixture;
use serde::{Deserialize, Serialize};

/// Command-specific component evidence; never used as production observation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct TestHostEvidence {
    resource: sandproof_protocol::ResourceRef,
    command: core::Command,
}
impl ResourceEvidence for TestHostEvidence {
    fn resource(&self) -> &sandproof_protocol::ResourceRef {
        &self.resource
    }
}
impl HostEvidence for TestHostEvidence {
    fn validates(&self, command: &core::Command) -> bool {
        &self.command == command
    }
}
#[expect(
    clippy::unnecessary_wraps,
    reason = "same worker signature as original workflow"
)]
pub(crate) fn worker(
    action: &WorkAction<core::EffectId>,
) -> Result<WorkReceipt<TestHostEvidence>, WorkerTransportError> {
    Ok(WorkReceipt {
        identity: action.identity.clone(),
        outcome: WorkOutcome::ObservedSuccess(TestHostEvidence {
            resource: action.identity.resource.clone(),
            command: action.command.command().clone(),
        }),
    })
}

pub(super) fn open(
    path: impl AsRef<Path>,
    namespace: &str,
) -> Result<ControllerJournal, JournalError> {
    let path = path.as_ref();
    let fresh = !path.exists();
    let mut journal = ControllerJournal::open_complete(
        path,
        namespace,
        fixture::host(path, namespace, 64, 100_000, fixture::CLEANUP_BYTES),
        fixture::maintenance(),
        0,
    )?;
    if fresh {
        journal.publish_checkpoint(&mut crate::NeverCrash)?;
    }
    Ok(journal)
}

pub(super) fn host(slots: u64) -> BoundedHostConfig {
    // Synthetic trusted host paths are never activated by journal component tests.
    fixture::host(
        Path::new("/component-fixture/db"),
        "0123456789abcdef",
        slots,
        100_000,
        fixture::CLEANUP_BYTES,
    )
}

pub(super) fn limits() -> AdmissionLimits {
    AdmissionLimits {
        max_active_global: 64,
        max_active_per_tenant: 64,
        max_disk_bytes_global: fixture::CLEANUP_BYTES + 100_000,
        max_disk_bytes_per_tenant: 100_000,
        cleanup_reserve_bytes: fixture::CLEANUP_BYTES,
        max_timeout_secs: 600,
        max_lifetime_secs: 600,
        startup_timeout_secs: 60,
    }
}

pub(super) fn admit(
    journal: &mut ControllerJournal,
    input: core::ControllerInput,
    crashes: &mut impl CrashInjector,
) -> Result<core::ControllerDecision, JournalError> {
    let core::ControllerInput::Request(core::Request::Create(request)) = input else {
        return journal.apply(input, crashes);
    };
    journal
        .admit_create(request, 0, 60, 1000, limits(), crashes)
        .map_err(|error| match error {
            AdmissionError::Journal(error) => error,
            _ => JournalError::UnsupportedInput,
        })
}

fn run_workflow<E, W, P>(
    journal: &mut ControllerJournal,
    sandbox: core::SandboxId,
    worker: &mut W,
    mut publish: P,
) -> Result<core::World, JournalError>
where
    E: HostEvidence + Serialize + serde::de::DeserializeOwned + PartialEq,
    W: FnMut(&WorkAction<core::EffectId>) -> Result<WorkReceipt<E>, WorkerTransportError>,
    P: FnMut(&mut ControllerJournal, core::SandboxId) -> Result<core::World, JournalError>,
{
    loop {
        let world = journal.world()?;
        match core::workflow::next_step(&world, sandbox) {
            core::workflow::WorkflowStep::Apply(input) => {
                journal.apply(*input, &mut crate::NeverCrash)?;
            }
            core::workflow::WorkflowStep::Claim => {
                let Some(action) = journal.claim_next(Some(sandbox), &mut crate::NeverCrash)?
                else {
                    return Err(JournalError::UnresolvedAction);
                };
                let receipt = worker(&action).map_err(|_| JournalError::UnresolvedAction)?;
                journal.complete(&receipt, &mut crate::NeverCrash)?;
            }
            core::workflow::WorkflowStep::PublishRunning => {
                return publish(journal, sandbox);
            }
            core::workflow::WorkflowStep::Complete => {
                return journal.world();
            }
            core::workflow::WorkflowStep::Blocked => {
                return Err(JournalError::UnresolvedAction);
            }
        }
    }
}

pub(crate) fn finish_admitted_create<E, W>(
    journal: &mut ControllerJournal,
    sandbox: core::SandboxId,
    id: core::OperationId,
    worker: &mut W,
) -> Result<core::World, JournalError>
where
    E: HostEvidence + Serialize + serde::de::DeserializeOwned + PartialEq,
    W: FnMut(&WorkAction<core::EffectId>) -> Result<WorkReceipt<E>, WorkerTransportError>,
{
    let world = journal.world()?;
    let record = world
        .sandbox_record(sandbox)
        .ok_or(JournalError::UnsupportedInput)?;
    let current = record
        .current_operation
        .ok_or(JournalError::UnsupportedInput)?;
    if current.id != id || current.kind != core::OperationKind::Create || record.terminal {
        return Err(JournalError::UnsupportedInput);
    }
    let next = run_workflow(journal, sandbox, worker, |journal, sandbox| {
        Ok(journal
            .apply(
                core::ControllerInput::Publication(core::PublicationInput::Running(sandbox)),
                &mut crate::NeverCrash,
            )?
            .next)
    })?;
    if next
        .sandbox_record(sandbox)
        .is_some_and(|row| row.phase == core::Phase::Destroyed)
    {
        return Err(JournalError::OperationFailed);
    }
    Ok(next)
}

pub(crate) fn finish_compensating_create<E, W>(
    journal: &mut ControllerJournal,
    sandbox: core::SandboxId,
    id: core::OperationId,
    worker: &mut W,
) -> Result<core::World, JournalError>
where
    E: HostEvidence + Serialize + serde::de::DeserializeOwned + PartialEq,
    W: FnMut(&WorkAction<core::EffectId>) -> Result<WorkReceipt<E>, WorkerTransportError>,
{
    crate::workflow::finish_compensating_create_bound(journal, sandbox, id, &mut |_, action| {
        worker(action).map_err(|_| JournalError::UnresolvedAction)
    })
}

pub(crate) fn kill<E, W>(
    journal: &mut ControllerJournal,
    request: core::KillRequest,
    worker: &mut W,
) -> Result<core::World, JournalError>
where
    E: HostEvidence + Serialize + serde::de::DeserializeOwned + PartialEq,
    W: FnMut(&WorkAction<core::EffectId>) -> Result<WorkReceipt<E>, WorkerTransportError>,
{
    let sandbox = request.sandbox;
    let id = request.operation;
    journal.apply(
        core::ControllerInput::Request(core::Request::Kill(request)),
        &mut crate::NeverCrash,
    )?;
    crate::finish_accepted_kill(journal, sandbox, id, worker)
}
