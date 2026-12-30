import Qedup
import Aeneas
import Extracted.SandproofNode.Types
import Extracted.SandproofNode.Funs

namespace Proofs.Units.HostNode.Recovery

open Aeneas Aeneas.Std Result
open Extracted.SandproofNode
open Extracted.SandproofNode.linux.recovery

/-- Exact exhaustive 5-way bidirectional classification of `classify_create_prepare_reclaim`:
- `Err true` (missing process record) ↔ `ReclaimUnlaunched`
- `Err false` (ambiguous observation/IO error) ↔ `PropagateError` (fail closed)
- `Ok VmState.Stopped` ↔ `ReclaimStopped`
- `Ok VmState.Starting` (VMM proven stuck before guest execution) ↔ `StopAndReclaimStopped`
- `Ok VmState.VmmRunning ∨ Ok VmState.ApiUnavailable` ↔ `KeepForObserve` (never stops or reclaims). -/
@[qedup.spec id := "classify_create_prepare_reclaim_exhaustive", root := "sandproof_node::linux::recovery::classify_create_prepare_reclaim"]
def ClassifyCreatePrepareReclaimExhaustive : Prop :=
  ∀ (observed : core.result.Result sandbox_runtime.linux.VmState Bool),
    (classify_create_prepare_reclaim observed = ok CreatePrepareReclaim.ReclaimUnlaunched ↔
      observed = core.result.Result.Err true) ∧
    (classify_create_prepare_reclaim observed = ok CreatePrepareReclaim.PropagateError ↔
      observed = core.result.Result.Err false) ∧
    (classify_create_prepare_reclaim observed = ok CreatePrepareReclaim.ReclaimStopped ↔
      observed = core.result.Result.Ok sandbox_runtime.linux.VmState.Stopped) ∧
    (classify_create_prepare_reclaim observed = ok CreatePrepareReclaim.StopAndReclaimStopped ↔
      observed = core.result.Result.Ok sandbox_runtime.linux.VmState.Starting) ∧
    (classify_create_prepare_reclaim observed = ok CreatePrepareReclaim.KeepForObserve ↔
      (observed = core.result.Result.Ok sandbox_runtime.linux.VmState.VmmRunning ∨
       observed = core.result.Result.Ok sandbox_runtime.linux.VmState.ApiUnavailable))

/-- Fail-closed non-destructive guard: a running (`VmmRunning`) or API-unreachable
(`ApiUnavailable`) VMM is never stopped or reclaimed by `classify_create_prepare_reclaim`,
and any non-missing-record observation error (`Err false`) strictly propagates the error
rather than reclaiming or stopping. -/
@[qedup.spec id := "classify_create_prepare_reclaim_never_stops_running_or_unknown", root := "sandproof_node::linux::recovery::classify_create_prepare_reclaim"]
def ClassifyCreatePrepareReclaimNeverStopsRunningOrUnknown : Prop :=
  (∀ (st : sandbox_runtime.linux.VmState),
    (st = sandbox_runtime.linux.VmState.VmmRunning ∨
     st = sandbox_runtime.linux.VmState.ApiUnavailable) →
      classify_create_prepare_reclaim (core.result.Result.Ok st) =
        ok CreatePrepareReclaim.KeepForObserve ∧
      classify_create_prepare_reclaim (core.result.Result.Ok st) ≠
        ok CreatePrepareReclaim.StopAndReclaimStopped ∧
      classify_create_prepare_reclaim (core.result.Result.Ok st) ≠
        ok CreatePrepareReclaim.ReclaimStopped ∧
      classify_create_prepare_reclaim (core.result.Result.Ok st) ≠
        ok CreatePrepareReclaim.ReclaimUnlaunched) ∧
  (classify_create_prepare_reclaim (core.result.Result.Err false) =
      ok CreatePrepareReclaim.PropagateError ∧
   classify_create_prepare_reclaim (core.result.Result.Err false) ≠
      ok CreatePrepareReclaim.ReclaimUnlaunched ∧
   classify_create_prepare_reclaim (core.result.Result.Err false) ≠
      ok CreatePrepareReclaim.ReclaimStopped ∧
   classify_create_prepare_reclaim (core.result.Result.Err false) ≠
      ok CreatePrepareReclaim.StopAndReclaimStopped)

/-- Exact total bidirectional characterization of `fork_network_reclaim_state_allowed`:
network teardown reclaim returns `ok true` iff the loaded snapshot state is not `Exited`,
and returns `ok false` iff the loaded snapshot state is `Exited`. -/
@[qedup.spec id := "fork_network_reclaim_state_allowed_iff", root := "sandproof_node::linux::recovery::fork_network_reclaim_state_allowed"]
def ForkNetworkReclaimStateAllowedIff : Prop :=
  ∀ (state : sandbox_runtime.linux.snapshot_restore.LoadedSnapshotState),
    (fork_network_reclaim_state_allowed state = ok true ↔
      state ≠ sandbox_runtime.linux.snapshot_restore.LoadedSnapshotState.Exited) ∧
    (fork_network_reclaim_state_allowed state = ok false ↔
      state = sandbox_runtime.linux.snapshot_restore.LoadedSnapshotState.Exited)

end Proofs.Units.HostNode.Recovery
