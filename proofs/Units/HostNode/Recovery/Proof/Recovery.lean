import Qedup
import Aeneas
import Proofs.Units.HostNode.Recovery.Contract

namespace Proofs.Units.HostNode.Recovery

open Aeneas Aeneas.Std Result
open Extracted.SandproofNode
open Extracted.SandproofNode.linux.recovery

@[qedup.proof of := ClassifyCreatePrepareReclaimExhaustive]
theorem classify_create_prepare_reclaim_exhaustive_ok :
    ClassifyCreatePrepareReclaimExhaustive := by
  intro observed
  cases observed with
  | Ok st =>
    cases st <;> simp [classify_create_prepare_reclaim]
  | Err b =>
    cases b <;> simp [classify_create_prepare_reclaim]

@[qedup.proof of := ClassifyCreatePrepareReclaimNeverStopsRunningOrUnknown]
theorem classify_create_prepare_reclaim_never_stops_running_or_unknown_ok :
    ClassifyCreatePrepareReclaimNeverStopsRunningOrUnknown := by
  refine ⟨?_, ?_⟩
  · intro st hst
    rcases hst with rfl | rfl <;> simp [classify_create_prepare_reclaim]
  · simp [classify_create_prepare_reclaim]

end Proofs.Units.HostNode.Recovery
