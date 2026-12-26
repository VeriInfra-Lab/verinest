import Qedup
import Proofs.Units.ControllerCore.CoreSteps.Contract
import Proofs.Units.ControllerCore.CoreSteps.StoreLemmas

/-!
# Proofs for `worker::handle_worker`

Provides `@[qedup.proof]` witnesses for all 10 `worker::handle_worker` contracts:
- `HandleWorkerInstallFenceContract`
- `HandleWorkerPrepareVmContract`
- `HandleWorkerConfigureNetworkContract`
- `HandleWorkerApplyFilePolicyContract`
- `HandleWorkerActivateVmContract`
- `HandleWorkerFreezeVmContract`
- `HandleWorkerSealSnapshotContract`
- `HandleWorkerCommitSnapshotContract`
- `HandleWorkerStopVmContract`
- `HandleWorkerCleanupContract`
-/

namespace Proofs.Units.ControllerCore.CoreSteps

open Aeneas Aeneas.Std Result
open Extracted.SandboxControllerCore
open Extracted.SandboxControllerCore.ids
open Extracted.SandboxControllerCore.model

/-! ## Helper lemmas -/

private theorem snapshotId_lawful_eq :
    LawfulPartialEq SnapshotId.Insts.CoreCmpPartialEqSnapshotId := by
  intro a b
  refine ⟨decide (a = b), ?_, by simp⟩
  simp [SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq]

private theorem snapshotStage_ne_ok_iff (a b : SnapshotStage) (r : Bool)
    (h : core.cmp.PartialEq.ne.trait_default
      SnapshotStage.Insts.CoreCmpPartialEqSnapshotStage a b = ok r) :
    r = true ↔ a ≠ b := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    SnapshotStage.Insts.CoreCmpPartialEqSnapshotStage.eq] at h
  cases a <;> cases b <;> simp [SnapshotStage.read_discriminant] at h <;> (subst h; simp)

private theorem sandboxId_ne_ok_iff (a b : SandboxId) (r : Bool)
    (h : core.cmp.PartialEq.ne.trait_default
      SandboxId.Insts.CoreCmpPartialEqSandboxId a b = ok r) :
    r = true ↔ a ≠ b := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    SandboxId.Insts.CoreCmpPartialEqSandboxId.eq, bind_tc_ok] at h
  have hr : r = decide (¬decide (a = b) = true) := (Result.ok_injective h).symm
  subst hr; simp

private theorem worker_current_plan_ok_spec (world : World) (sb : SandboxId)
    (rec : SandboxRecord) (key : OperationKey) (plan : OperationPlan)
    (h : worker.current_plan world sb rec = ok (core.result.Result.Ok (key, plan))) :
    ∃ op,
      rec.current_operation = some op ∧
      key = { sandbox := sb, operation := op.id } ∧
      store.Store.get OperationKey.Insts.CoreCmpPartialEqOperationKey
        world.operation_plans key = ok (some plan) := by
  unfold worker.current_plan at h
  cases hOp : rec.current_operation with
  | none => simp [hOp] at h
  | some op =>
    simp only [hOp, transition.operation_key, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨oPl, hGetPl, h⟩
    cases oPl with
    | none => simp at h
    | some p =>
      have hPair := core.result.Result.Ok.inj (Result.ok_injective h)
      have hK := congrArg Prod.fst hPair
      have hP := congrArg Prod.snd hPair
      subst hK; subst hP
      exact ⟨op, rfl, rfl, hGetPl⟩

private theorem option_and_then_observe_some (o : Option capture.CaptureHandoff)
    (h' : capture.CaptureHandoff)
    (h : core.option.Option.and_then
      P.Insts.CoreOpsFunctionFnOnceTupleCaptureHandoffOptionCaptureHandoff
      o capture.CaptureHandoff.observe_bundle = ok (some h')) :
    ∃ h0, o = some h0 ∧ capture.CaptureHandoff.observe_bundle h0 = ok (some h') := by
  cases o with
  | none => simp [core.option.Option.and_then] at h
  | some h0 => exact ⟨h0, rfl, h⟩

private theorem observe_bundle_registered (h h' : capture.CaptureHandoff)
    (hObs : capture.CaptureHandoff.observe_bundle h = ok (some h')) :
    h'.commit = capture.CaptureCommit.Registered := by
  unfold capture.CaptureHandoff.observe_bundle at hObs
  cases hCw : h.capture_work with
  | false => simp [hCw] at hObs
  | true =>
    cases hUs : h.unload_source with
    | true => simp [hCw, hUs] at hObs
    | false =>
      simp only [hCw, hUs, ↓reduceIte, Bool.false_eq_true] at hObs
      rcases bind_eq_ok hObs with ⟨b1, _, hObs⟩
      cases b1 with
      | true => simp at hObs
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hObs
        rcases bind_eq_ok hObs with ⟨b2, _, hObs⟩
        cases b2 with
        | true => simp at hObs
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hObs
          rcases bind_eq_ok hObs with ⟨b3, _, hObs⟩
          cases b3 <;> simp at hObs <;>
            (rw [← hObs])

private theorem put_vm_preserves_meta (world next : World) (vmId : VmId) (vm : Vm)
    (h : worker.put_vm world vmId vm = ok next) :
    next.sandboxes = world.sandboxes ∧
    next.operation_plans = world.operation_plans ∧
    next.controller_up = world.controller_up := by
  unfold worker.put_vm worker.register_vm at h
  rcases bind_eq_ok h with ⟨w1, hw1, hRest⟩
  repeat (rcases bind_eq_ok hw1 with ⟨_, _, hw1⟩)
  have hW1 := (Result.ok_injective hw1).symm
  rw [hW1] at hRest
  rcases bind_eq_ok hRest with ⟨_, _, hRet⟩
  rw [(Result.ok_injective hRet).symm]
  exact ⟨rfl, rfl, rfl⟩

private theorem put_slot_preserves (world next : World) (slotId : NetSlotId) (slot : NetSlot)
    (h : worker.put_slot world slotId slot = ok next) :
    next.sandboxes = world.sandboxes ∧
    next.vms = world.vms ∧
    next.operation_plans = world.operation_plans ∧
    next.controller_up = world.controller_up := by
  unfold worker.put_slot worker.register_slot at h
  rcases bind_eq_ok h with ⟨w1, hw1, hRest⟩
  repeat (rcases bind_eq_ok hw1 with ⟨_, _, hw1⟩)
  have hW1 := (Result.ok_injective hw1).symm
  rw [hW1] at hRest
  rcases bind_eq_ok hRest with ⟨_, _, hRet⟩
  rw [(Result.ok_injective hRet).symm]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem put_snapshot_spec (world next : World) (snapId : SnapshotId) (snap : Snapshot)
    (h : worker.put_snapshot world snapId snap = ok next) :
    next.sandboxes = world.sandboxes ∧
    next.vms = world.vms ∧
    next.operation_plans = world.operation_plans ∧
    next.controller_up = world.controller_up ∧
    store.Store.put SnapshotId.Insts.CoreCmpPartialEqSnapshotId world.snapshots snapId snap =
      ok next.snapshots := by
  unfold worker.put_snapshot worker.register_snapshot at h
  rcases bind_eq_ok h with ⟨w1, hw1, hRest⟩
  repeat (rcases bind_eq_ok hw1 with ⟨_, _, hw1⟩)
  have hW1 := (Result.ok_injective hw1).symm
  rw [hW1] at hRest
  rcases bind_eq_ok hRest with ⟨sSn, hPutSn, hRet⟩
  rw [(Result.ok_injective hRet).symm]
  exact ⟨rfl, rfl, rfl, rfl, hPutSn⟩

private theorem apply_revocation_fence_spec (world next : World)
    (sb : SandboxId) (record : SandboxRecord)
    (h : worker.apply_revocation_fence world sb record = ok next) :
    next.vms = world.vms ∧
    next.operation_plans = world.operation_plans ∧
    next.controller_up = world.controller_up ∧
    store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb
      { record with effective := Authority.Closed } = ok next.sandboxes := by
  unfold worker.apply_revocation_fence at h
  rw [world_clone_eq, sandbox_record_clone_eq, bind_tc_ok] at h
  simp only [bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨sSb, hPutSb, h⟩
  rcases bind_eq_ok h with ⟨s1, _, h⟩
  cases hNs : record.net_slot with
  | none =>
    simp only [hNs] at h
    have hEq := (Result.ok_injective h).symm
    rw [hEq]
    exact ⟨rfl, rfl, rfl, by rw [← hNs]; exact hPutSb⟩
  | some slotId =>
    simp only [hNs] at h
    rcases bind_eq_ok h with ⟨oSl, _, h⟩
    cases oSl with
    | none =>
      have hEq := (Result.ok_injective h).symm
      rw [hEq]
      rw [hNs] at hPutSb
      exact ⟨rfl, rfl, rfl, hPutSb⟩
    | some slot =>
      dsimp only at h
      rw [net_slot_clone_eq, bind_tc_ok] at h
      have hP := put_slot_preserves _ next slotId { slot with active := false } h
      rw [hNs] at hPutSb
      exact ⟨hP.2.1, hP.2.2.1, hP.2.2.2, by rw [hP.1]; exact hPutSb⟩

private theorem prepare_resources_spec (world next : World)
    (sb : SandboxId) (record : SandboxRecord) (vm : VmId) (slot : NetSlotId)
    (h : worker.prepare_resources world sb record vm slot = ok next) :
    ∃ w1,
      worker.put_vm world vm {
        owner := record.owner,
        sandbox := sb,
        generation := record.generation,
        status := VmStatus.Prepared
      } = ok w1 ∧
      next.vms = w1.vms ∧
      next.operation_plans = world.operation_plans ∧
      next.controller_up = world.controller_up ∧
      store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb
        { record with current_vm := some vm, net_slot := some slot } = ok next.sandboxes := by
  unfold worker.prepare_resources at h
  rw [world_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨w1, hPutVm, h⟩
  have hVmP := put_vm_preserves_meta world w1 vm _ hPutVm
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨w2, hPutSl, h⟩
  have hSlP := put_slot_preserves w1 w2 slot _ hPutSl
  rw [sandbox_record_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨sSb, hPutSb, h⟩
  cases hTerm : record.terminal with
  | true =>
    simp only [hTerm, ↓reduceIte] at h
    rw [(Result.ok_injective h).symm]
    rw [hTerm] at hPutSb
    exact ⟨w1, hPutVm, hSlP.2.1, by rw [hSlP.2.2.1, hVmP.2.1],
      by rw [hSlP.2.2.2, hVmP.2.2], by rw [← hVmP.1, ← hSlP.1]; exact hPutSb⟩
  | false =>
    simp only [hTerm, Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨w3, hEnq1, h⟩
    rcases bind_eq_ok h with ⟨w4, hEnq2, hEnq3⟩
    have hE3 := enqueue_preserves w4 next _ hEnq3
    have hE2 := enqueue_preserves w3 w4 _ hEnq2
    have hE1 := enqueue_preserves _ w3 _ hEnq1
    rw [hTerm] at hPutSb
    exact ⟨w1, hPutVm,
      by rw [hE3.2.1, hE2.2.1, hE1.2.1, hSlP.2.1],
      by rw [hE3.2.2.2.2.1, hE2.2.2.2.2.1, hE1.2.2.2.2.1, hSlP.2.2.1, hVmP.2.1],
      by rw [hE3.2.2.2.2.2.2.2, hE2.2.2.2.2.2.2.2, hE1.2.2.2.2.2.2.2, hSlP.2.2.2, hVmP.2.2],
      by rw [hE3.1, hE2.1, hE1.1, ← hVmP.1, ← hSlP.1]; exact hPutSb⟩

private theorem late_prepare_spec (world next : World)
    (sb : SandboxId) (record : SandboxRecord) (vm : VmId) (slot : NetSlotId)
    (h : terminal.late_prepare world sb record vm slot = ok (core.result.Result.Ok next)) :
    ∃ w1,
      worker.put_vm world vm {
        owner := record.owner,
        sandbox := sb,
        generation := record.generation,
        status := VmStatus.Prepared
      } = ok w1 ∧
      next.vms = w1.vms ∧
      next.controller_up = world.controller_up ∧
      store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb
        { record with current_vm := some vm, net_slot := some slot } = ok next.sandboxes ∧
      ∀ s r, transition.current_capture next s r = transition.current_capture world s r := by
  unfold terminal.late_prepare at h
  rcases bind_eq_ok h with ⟨⟨oCvm, _⟩, hoCvm, h⟩
  have hoCvmEq : oCvm = record.current_vm := by
    cases hc : record.current_vm with
    | none =>
      simp only [hc] at hoCvm
      exact (congrArg Prod.fst (Result.ok_injective hoCvm)).symm
    | some curVm =>
      simp only [hc] at hoCvm
      rcases bind_eq_ok hoCvm with ⟨_, _, hoCvm⟩
      exact (congrArg Prod.fst (Result.ok_injective hoCvm)).symm
  rcases bind_eq_ok h with ⟨⟨oSlot, _⟩, hoSlot, h⟩
  have hoSlotEq : oSlot = record.net_slot := by
    cases hs : record.net_slot with
    | none =>
      simp only [hs] at hoSlot
      exact (congrArg Prod.fst (Result.ok_injective hoSlot)).symm
    | some curSl =>
      simp only [hs] at hoSlot
      rcases bind_eq_ok hoSlot with ⟨_, _, hoSlot⟩
      exact (congrArg Prod.fst (Result.ok_injective hoSlot)).symm
  rw [hoCvmEq, hoSlotEq] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases if_err_eq_ok h with ⟨_, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨wMid, hPrep, h⟩
  rcases prepare_resources_spec world wMid sb record vm slot hPrep with
    ⟨w1, hPutVm, hMidVm, hMidPl, hMidUp, hMidSb⟩
  cases hCurOp : record.current_operation with
  | none =>
    simp [hCurOp, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
  | some cur =>
    simp only [hCurOp, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨oPl, hGetPl, h⟩
    cases oPl with
    | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
    | some plan =>
      simp only [World.operation_plan, hMidPl] at hGetPl
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        bind_tc_ok, operation_plan_clone_eq] at h
      rcases bind_eq_ok h with ⟨svms', _, h⟩
      rcases bind_eq_ok h with ⟨cslots', _, h⟩
      rcases bind_eq_ok h with ⟨sPl, hPutPl, hRet⟩
      have hNextEq := (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm
      subst hNextEq
      refine ⟨w1, hPutVm, hMidVm, hMidUp, by rw [hCurOp] at hMidSb; exact hMidSb, ?_⟩
      intro s r
      unfold transition.current_capture
      cases hROp : r.current_operation with
      | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch]
      | some rOp =>
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
        by_cases hKeyEq : ({ sandbox := s, operation := rOp.id } : OperationKey) =
            { sandbox := sb, operation := cur.id }
        · have hGetNew := store_get_put_same OperationKey.Insts.CoreCmpPartialEqOperationKey
            operationKey_lawful_eq world.operation_plans sPl
            { sandbox := sb, operation := cur.id }
            { plan with stop_vms := svms', close_slots := cslots' } (by rw [← hMidPl]; exact hPutPl)
          simp only [transition.operation_key, hKeyEq, hGetPl, hGetNew, bind_tc_ok,
            core.option.Option.Insts.CoreOpsTry_traitTry.branch]
        · have hGetOther := store_get_put_other OperationKey.Insts.CoreCmpPartialEqOperationKey
            operationKey_lawful_eq world.operation_plans sPl
            { sandbox := sb, operation := cur.id }
            { sandbox := s, operation := rOp.id }
            { plan with stop_vms := svms', close_slots := cslots' } hKeyEq
            (by rw [← hMidPl]; exact hPutPl)
          simp only [transition.operation_key, hGetOther, bind_tc_ok]

private theorem activation_in_abort_revoking_term (world : World) (eff : EffectId)
    (sb : SandboxId) (row : SandboxRecord)
    (hCmdSb : Command.sandbox eff.logical.command = ok sb)
    (hGet : store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb =
      ok (some row))
    (hAct : capture.continuation.activation_in_current_abort world eff = ok true) :
    row.phase = Phase.Revoking ∧ row.terminal = true := by
  unfold capture.continuation.activation_in_current_abort at hAct
  rcases bind_eq_ok hAct with ⟨bB, hbB, hAct⟩
  cases bB with
  | true =>
    unfold capture.continuation.activation_bound_in_current_abort at hbB
    cases hC : eff.logical.command with
    | ActivateVm csb _ _ _ =>
      simp only [hC, Command.sandbox] at hCmdSb
      have hSameSb : csb = sb := Result.ok_injective hCmdSb
      subst hSameSb
      simp only [hC, EffectId.command, bind_tc_ok] at hbB
      rcases bind_eq_ok hbB with ⟨oR, hGR, hbB⟩
      cases oR with
      | none => simp at hbB
      | some r =>
        simp only [World.sandbox_record] at hGR
        have hEqR : r = row := Option.some.inj (Result.ok_injective (hGR.symm.trans hGet))
        subst hEqR
        cases hOp : r.current_operation with
        | none => simp [hOp] at hbB
        | some _ =>
          simp only [hOp] at hbB
          rcases bind_eq_ok hbB with ⟨oL, _, hbB⟩
          cases oL with
          | none => simp at hbB
          | some l =>
            cases hOr : l.origin with
            | Maintenance _ => simp [hOr] at hbB
            | Operation _ =>
              simp only [hOr] at hbB
              cases hT : r.terminal with
              | false => simp [hT] at hbB
              | true =>
                simp only [hT, ↓reduceIte] at hbB
                rcases bind_eq_ok hbB with ⟨bPh, hbPh, hbB⟩
                cases bPh with
                | true => simp at hbB
                | false =>
                  refine ⟨?_, rfl⟩
                  by_contra hne
                  exact Bool.false_ne_true
                    ((phase_ne_ok_iff r.phase Phase.Revoking false hbPh).mpr hne)
    | _ => simp [hC, EffectId.command] at hbB
  | false =>
    simp at hAct

private theorem startup_abort_implies_revoking_term (world : World) (eff : EffectId)
    (sb : SandboxId) (row : SandboxRecord)
    (hCmdSb : Command.sandbox eff.logical.command = ok sb)
    (hGet : store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb =
      ok (some row))
    (hAbort : terminal.startup_effect_in_current_abort world eff = ok true) :
    row.phase = Phase.Revoking ∧ row.terminal = true := by
  unfold terminal.startup_effect_in_current_abort at hAbort
  rcases bind_eq_ok hAbort with ⟨bAct, hbAct, hAbort⟩
  cases bAct with
  | true => exact activation_in_abort_revoking_term world eff sb row hCmdSb hGet hbAct
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hAbort
    unfold terminal.startup_effect_in_current_abort_direct at hAbort
    rcases bind_eq_ok hAbort with ⟨cmd, hCmdVal, hAbort⟩
    have hCmdEq : cmd = eff.logical.command := (Result.ok_injective hCmdVal).symm
    subst hCmdEq
    rcases bind_eq_ok hAbort with ⟨oSc, hSc, hAbort⟩
    cases oSc with
    | none => simp at hAbort
    | some sc =>
      rcases sc with ⟨csb, _, _⟩
      have hSameSb : csb = sb := by
        unfold terminal.startup_command_scope at hSc
        cases hC : eff.logical.command with
        | InstallFence csb' _ bTerm =>
          simp only [hC, Command.sandbox] at hSc hCmdSb
          have h1 := Result.ok_injective hCmdSb
          cases bTerm with
          | true => simp at hSc
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hSc
            rcases bind_eq_ok hSc with ⟨oR, _, hSc⟩
            cases oR with
            | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at hSc
            | some _ =>
              simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok] at hSc
              have h2 := Option.some.inj (Result.ok_injective hSc)
              exact (congrArg Prod.fst h2).symm.trans h1
        | PrepareVm csb' _ _ _ _ _ =>
          simp only [hC, Command.sandbox] at hSc hCmdSb
          have h1 := Result.ok_injective hCmdSb
          have h2 := Option.some.inj (Result.ok_injective hSc)
          exact (congrArg Prod.fst h2).symm.trans h1
        | ConfigureNetwork csb' _ _ _ _ _ =>
          simp only [hC, Command.sandbox] at hSc hCmdSb
          have h1 := Result.ok_injective hCmdSb
          have h2 := Option.some.inj (Result.ok_injective hSc)
          exact (congrArg Prod.fst h2).symm.trans h1
        | ActivateVm csb' _ _ _ =>
          simp only [hC, Command.sandbox] at hSc hCmdSb
          have h1 := Result.ok_injective hCmdSb
          have h2 := Option.some.inj (Result.ok_injective hSc)
          exact (congrArg Prod.fst h2).symm.trans h1
        | ApplyFilePolicy csb' _ _ _ _ =>
          simp only [hC, Command.sandbox] at hSc hCmdSb
          have h1 := Result.ok_injective hCmdSb
          have h2 := Option.some.inj (Result.ok_injective hSc)
          exact (congrArg Prod.fst h2).symm.trans h1
        | FreezeVm _ _ _ _ | SealSnapshot _ _ _ _ _ _ _ | CommitSnapshot _ _ _ _ _
        | StopVm _ _ _ _ | AbortPrepare _ _ _ _ _ | CleanupVm _ _ _ | CleanupSlot _ _ _ =>
          simp [hC] at hSc
      subst hSameSb
      rcases bind_eq_ok hAbort with ⟨oR, hGR, hAbort⟩
      cases oR with
      | none => simp at hAbort
      | some r =>
        simp only [World.sandbox_record] at hGR
        have hEqR : r = row := Option.some.inj (Result.ok_injective (hGR.symm.trans hGet))
        subst r
        cases hOp : row.current_operation with
        | none => simp [hOp] at hAbort
        | some _ =>
          simp only [hOp] at hAbort
          rcases bind_eq_ok hAbort with ⟨oL, _, hAbort⟩
          cases oL with
          | none => simp at hAbort
          | some l =>
            cases hOr : l.origin with
            | Maintenance _ => simp [hOr] at hAbort
            | Operation _ =>
              simp only [hOr] at hAbort
              rcases bind_eq_ok hAbort with ⟨oOrig, _, hAbort⟩
              cases oOrig with
              | none => simp at hAbort
              | some _ =>
                rcases bind_eq_ok hAbort with ⟨oPlan, _, hAbort⟩
                cases oPlan with
                | none => simp at hAbort
                | some plan =>
                  have hTermRev : ∀ (k : Result Bool),
                      (if row.terminal = true then do
                         let b ← core.cmp.PartialEq.ne.trait_default
                           Phase.Insts.CoreCmpPartialEqPhase row.phase Phase.Revoking
                         if b = true then ok false else k
                       else ok false) = ok true →
                      row.phase = Phase.Revoking ∧ row.terminal = true := by
                    intro k hk
                    cases hT : row.terminal with
                    | false => simp [hT] at hk
                    | true =>
                      simp only [hT, ↓reduceIte] at hk
                      rcases bind_eq_ok hk with ⟨b, hb, hk⟩
                      cases b with
                      | true => simp at hk
                      | false =>
                        refine ⟨?_, rfl⟩
                        by_contra hne
                        exact Bool.false_ne_true
                          ((phase_ne_ok_iff row.phase Phase.Revoking false hb).mpr hne)
                  have hTail : ∀ (bNt : Bool) (k1 k2 : Result Bool),
                      (if bNt = true then
                         if row.terminal = true then do
                           let b ← core.cmp.PartialEq.ne.trait_default
                             Phase.Insts.CoreCmpPartialEqPhase row.phase Phase.Revoking
                           if b = true then ok false else k1
                         else ok false
                       else if plan.sealed = true then
                         if row.terminal = true then do
                           let b ← core.cmp.PartialEq.ne.trait_default
                             Phase.Insts.CoreCmpPartialEqPhase row.phase Phase.Revoking
                           if b = true then ok false else k2
                         else ok false
                       else ok false) = ok true →
                      row.phase = Phase.Revoking ∧ row.terminal = true := by
                    intro bNt k1 k2 hk
                    cases bNt with
                    | true => simp only [↓reduceIte] at hk; exact hTermRev k1 hk
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hk
                      cases hS : plan.sealed with
                      | true => simp only [hS, ↓reduceIte] at hk; exact hTermRev k2 hk
                      | false => simp [hS] at hk
                  rcases bind_eq_ok hAbort with ⟨bKind, _, hAbort⟩
                  cases bKind with
                  | true =>
                    simp only [↓reduceIte] at hAbort
                    rcases bind_eq_ok hAbort with ⟨bPrep, _, hAbort⟩
                    cases bPrep with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hAbort
                      rcases bind_eq_ok hAbort with ⟨_, _, hAbort⟩
                      rcases bind_eq_ok hAbort with ⟨_, _, hAbort⟩
                      rcases bind_eq_ok hAbort with ⟨bNt, _, hAbort⟩
                      exact hTail bNt _ _ hAbort
                    | true =>
                      simp only [↓reduceIte] at hAbort
                      rcases bind_eq_ok hAbort with ⟨bRes, _, hAbort⟩
                      cases bRes with
                      | false => simp at hAbort
                      | true =>
                        simp only [↓reduceIte] at hAbort
                        rcases bind_eq_ok hAbort with ⟨_, _, hAbort⟩
                        rcases bind_eq_ok hAbort with ⟨_, _, hAbort⟩
                        rcases bind_eq_ok hAbort with ⟨bNt, _, hAbort⟩
                        exact hTail bNt _ _ hAbort
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hAbort
                    rcases bind_eq_ok hAbort with ⟨_, _, hAbort⟩
                    rcases bind_eq_ok hAbort with ⟨_, _, hAbort⟩
                    rcases bind_eq_ok hAbort with ⟨bNt, _, hAbort⟩
                    exact hTail bNt _ _ hAbort

private theorem record_late_startup_ok_spec (world : World) (eff : EffectId)
    (dec : worker.WorkerDecision)
    (h : terminal.record_late_startup world eff = ok (core.result.Result.Ok dec)) :
    terminal.startup_effect_in_current_abort world eff = ok true ∧
    ∃ sb row,
      Command.sandbox eff.logical.command = ok sb ∧
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb =
        ok (some row) ∧
      dec.next.controller_up = world.controller_up ∧
      match eff.logical.command with
      | Command.InstallFence csb _ _ =>
        csb = sb ∧ dec.next.sandboxes = world.sandboxes ∧ dec.next.vms = world.vms ∧
        dec.next.operation_plans = world.operation_plans ∧
        dec.event = worker.WorkerEvent.InstallFence sb
      | Command.PrepareVm csb _ _ vm slot src =>
        csb = sb ∧ ∃ w1,
          worker.put_vm world vm {
            owner := row.owner,
            sandbox := sb,
            generation := row.generation,
            status := VmStatus.Prepared
          } = ok w1 ∧
          dec.next.vms = w1.vms ∧
          store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb
            { row with current_vm := some vm, net_slot := some slot } = ok dec.next.sandboxes ∧
          (∀ s r, transition.current_capture dec.next s r = transition.current_capture world s r) ∧
          dec.event = worker.WorkerEvent.PrepareVm sb vm slot src
      | Command.ConfigureNetwork csb _ _ _ slot _ =>
        csb = sb ∧ dec.next.sandboxes = world.sandboxes ∧ dec.next.vms = world.vms ∧
        dec.next.operation_plans = world.operation_plans ∧
        dec.event = worker.WorkerEvent.ConfigureNetwork sb slot
      | Command.ActivateVm csb _ _ vm =>
        csb = sb ∧ ∃ stored,
          store.Store.get VmId.Insts.CoreCmpPartialEqVmId world.vms vm = ok (some stored) ∧
          stored.sandbox = sb ∧
          store.Store.put VmId.Insts.CoreCmpPartialEqVmId world.vms vm
            { stored with status := VmStatus.Executing } = ok dec.next.vms ∧
          dec.next.sandboxes = world.sandboxes ∧
          dec.next.operation_plans = world.operation_plans ∧
          dec.event = worker.WorkerEvent.ActivateVm sb vm
      | Command.ApplyFilePolicy csb _ gen _ _ =>
        csb = sb ∧ dec.next.sandboxes = world.sandboxes ∧ dec.next.vms = world.vms ∧
        dec.next.operation_plans = world.operation_plans ∧
        dec.event = worker.WorkerEvent.ApplyFilePolicy sb gen
      | _ => False := by
  unfold terminal.record_late_startup at h
  rcases bind_eq_ok h with ⟨bAb, hbAb, h⟩
  cases bAb with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    rcases bind_eq_ok h with ⟨cmd, hCmdEq, h⟩
    have hCmdVal : cmd = eff.logical.command := (Result.ok_injective hCmdEq).symm
    subst hCmdVal
    rcases bind_eq_ok h with ⟨sb, hSb, h⟩
    rcases bind_eq_ok h with ⟨oRow, hGetRow, h⟩
    cases oRow with
    | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
    | some row =>
      simp only [World.sandbox_record] at hGetRow
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        bind_tc_ok, world_clone_eq] at h
      refine ⟨hbAb, sb, row, hSb, hGetRow, ?_⟩
      cases hC : eff.logical.command with
      | InstallFence csb ep b1 =>
        simp only [hC] at h hSb
        have hSbEq : csb = sb := Result.ok_injective hSb
        cases b1 with
        | true => simp at h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨rep, _, h⟩
          cases rep with
          | true =>
            simp only [↓reduceIte] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            have hOk := core.result.Result.Ok.inj (Result.ok_injective h)
            subst hOk; exact ⟨rfl, hSbEq, rfl, rfl, rfl, rfl⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            have hOk := core.result.Result.Ok.inj (Result.ok_injective h)
            subst hOk; exact ⟨rfl, hSbEq, rfl, rfl, rfl, rfl⟩
      | PrepareVm csb ep gen vm slot src =>
        simp only [hC] at h hSb
        have hSbEq : csb = sb := Result.ok_injective hSb
        rcases bind_eq_ok h with ⟨rLP, hLP, h⟩
        cases rLP with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
        | Ok wNext =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
          have hOk := core.result.Result.Ok.inj (Result.ok_injective h)
          subst hOk
          rcases late_prepare_spec world wNext sb row vm slot hLP with
            ⟨w1, hPutVm, hVm, hUp, hPutSb, hCap⟩
          exact ⟨hUp, hSbEq, w1, hPutVm, hVm, hPutSb, hCap, rfl⟩
      | ConfigureNetwork csb ep gen vm slot pol =>
        simp only [hC] at h hSb
        have hSbEq : csb = sb := Result.ok_injective hSb
        rcases bind_eq_ok h with ⟨oSl, _, h⟩
        cases oSl with
        | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
        | some slotRec =>
          simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            bind_tc_ok] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          by_cases hg : slotRec.generation != gen
          · simp [hg] at h
          · simp only [hg, ↓reduceIte] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rw [net_slot_clone_eq, bind_tc_ok] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            have hOk := core.result.Result.Ok.inj (Result.ok_injective h)
            subst hOk; exact ⟨rfl, hSbEq, rfl, rfl, rfl, rfl⟩
      | ActivateVm csb ep gen vm =>
        simp only [hC] at h hSb
        have hSbEq : csb = sb := Result.ok_injective hSb
        rcases bind_eq_ok h with ⟨rLA, hLA, h⟩
        cases rLA with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
        | Ok updatedVm =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
          rcases bind_eq_ok h with ⟨sVms, hPutVms, hRet⟩
          have hOk := core.result.Result.Ok.inj (Result.ok_injective hRet)
          subst hOk
          unfold terminal.late_activated_vm at hLA
          rcases bind_eq_ok hLA with ⟨oVm, hGetVm, hLA⟩
          cases oVm with
          | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hLA
          | some stored =>
            simp only [World.vm_record] at hGetVm
            simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
              bind_tc_ok] at hLA
            rcases bind_eq_ok hLA with ⟨_, _, hLA⟩; rcases if_err_eq_ok hLA with ⟨_, hLA⟩
            rcases bind_eq_ok hLA with ⟨cLA, hcLA, hLA⟩
            have hcLAEq : cLA = Command.ActivateVm csb ep gen vm := by
              rw [EffectId.command, hC] at hcLA
              exact (Result.ok_injective hcLA).symm
            subst hcLAEq
            rcases bind_eq_ok hLA with ⟨siLA, hsiLA, hLA⟩
            have hsiLAEq : siLA = sb := by
              rw [Command.sandbox] at hsiLA
              exact (Result.ok_injective hsiLA).symm.trans hSbEq
            rcases bind_eq_ok hLA with ⟨bSsb, hbSsb, hLA⟩; rcases if_err_eq_ok hLA with ⟨hSsbF, hLA⟩
            rw [hsiLAEq] at hbSsb
            have hSsbEq : stored.sandbox = sb := by
              by_contra hne
              exact Bool.false_ne_true (hSsbF.symm.trans ((sandboxId_ne_ok_iff stored.sandbox sb bSsb hbSsb).mpr hne))
            by_cases hg : stored.generation != gen
            · simp [hg] at hLA
            · simp only [hg, ↓reduceIte] at hLA
              rcases bind_eq_ok hLA with ⟨b2, _, hLA⟩
              have hUpdEq : updatedVm = { stored with status := VmStatus.Executing } := by
                cases b2 with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hLA
                  exact (core.result.Result.Ok.inj (Result.ok_injective hLA)).symm
                | true =>
                  simp only [↓reduceIte] at hLA
                  rcases bind_eq_ok hLA with ⟨b3, _, hLA⟩
                  rcases if_not_err_eq_ok hLA with ⟨_, hLA⟩
                  rcases bind_eq_ok hLA with ⟨b4, _, hLA⟩
                  rcases if_not_err_eq_ok hLA with ⟨_, hLA⟩
                  exact (core.result.Result.Ok.inj (Result.ok_injective hLA)).symm
              subst hUpdEq
              exact ⟨rfl, hSbEq, stored, hGetVm, hSsbEq, hPutVms, rfl, rfl, rfl⟩
      | ApplyFilePolicy csb ep gen ws pol =>
        simp only [hC] at h hSb
        have hSbEq : csb = sb := Result.ok_injective hSb
        rcases bind_eq_ok h with ⟨_, _, h⟩
        have hOk := core.result.Result.Ok.inj (Result.ok_injective h)
        subst hOk; exact ⟨rfl, hSbEq, rfl, rfl, rfl, rfl⟩
      | FreezeVm _ _ _ _ | SealSnapshot _ _ _ _ _ _ _ | CommitSnapshot _ _ _ _ _
      | StopVm _ _ _ _ | AbortPrepare _ _ _ _ _ | CleanupVm _ _ _ | CleanupSlot _ _ _ =>
        simp only [hC] at h; simp at h

private theorem late_capture_record_some_spec (world : World) (eff : EffectId)
    (dec : worker.WorkerDecision)
    (h : worker.late_capture.record world eff = ok (some (core.result.Result.Ok dec))) :
    ∃ sb row,
      Command.sandbox eff.logical.command = ok sb ∧
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb =
        ok (some row) ∧
      row.terminal = true ∧
      row.phase = Phase.Revoking ∧
      match eff.logical.command with
      | Command.FreezeVm csb _ _ vm =>
        csb = sb ∧ ∃ stored w1,
          store.Store.get VmId.Insts.CoreCmpPartialEqVmId world.vms vm = ok (some stored) ∧
          stored.sandbox = sb ∧
          stored.status = VmStatus.Executing ∧
          worker.put_vm world vm { stored with status := VmStatus.Frozen } = ok w1 ∧
          dec.next.vms = w1.vms ∧
          dec.next.sandboxes = world.sandboxes ∧
          dec.next.operation_plans = world.operation_plans ∧
          dec.next.controller_up = world.controller_up ∧
          dec.event = worker.WorkerEvent.FreezeVm sb vm
      | Command.SealSnapshot csb _ _ _ _ snap man =>
        csb = sb ∧
        dec.next.sandboxes = world.sandboxes ∧
        dec.next.vms = world.vms ∧
        dec.next.operation_plans = world.operation_plans ∧
        dec.next.controller_up = world.controller_up ∧
        dec.event = worker.WorkerEvent.SealSnapshot sb snap man
      | Command.CommitSnapshot csb _ _ snap man =>
        csb = sb ∧ ∃ storedSnap hCap hCap',
          store.Store.get SnapshotId.Insts.CoreCmpPartialEqSnapshotId world.snapshots snap =
            ok (some storedSnap) ∧
          storedSnap.stage = SnapshotStage.LocalSealed ∧
          dec.next.sandboxes = world.sandboxes ∧
          dec.next.vms = world.vms ∧
          dec.next.controller_up = world.controller_up ∧
          store.Store.get SnapshotId.Insts.CoreCmpPartialEqSnapshotId dec.next.snapshots snap =
            ok (some { storedSnap with stage := SnapshotStage.Durable, immutable := true }) ∧
          capture.CaptureHandoff.observe_bundle hCap = ok (some hCap') ∧
          hCap'.commit = capture.CaptureCommit.Registered ∧
          transition.current_capture dec.next sb row = transition.current_capture world sb row ∧
          dec.event = worker.WorkerEvent.CommitSnapshot snap
      | _ => False := by
  unfold worker.late_capture.record at h
  simp only [EffectId.command, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨sb, hSb, h⟩
  rcases bind_eq_ok h with ⟨oRow, hGetRow, h⟩
  cases oRow with
  | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at h
  | some row =>
    simp only [World.sandbox_record] at hGetRow
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok] at h
    cases hT : row.terminal with
    | false => simp [hT] at h
    | true =>
      simp only [hT, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨bPh, hbPh, h⟩
      cases bPh with
      | true => simp at h
      | false =>
        have hRev : row.phase = Phase.Revoking := by
          by_contra hne
          exact Bool.false_ne_true ((phase_ne_ok_iff row.phase Phase.Revoking false hbPh).mpr hne)
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨bMatch, hbMatch, h⟩
        cases bMatch with
        | false => simp at h
        | true =>
          simp only [↓reduceIte] at h
          rcases bind_eq_ok h with ⟨rIn, hIn, hRet⟩
          have hInOk : rIn = core.result.Result.Ok dec := Option.some.inj (Result.ok_injective hRet)
          subst hInOk
          unfold worker.late_capture.record_inner at hIn
          simp only [EffectId.command, hSb, bind_tc_ok] at hIn
          rcases bind_eq_ok hIn with ⟨oLog, _, hIn⟩
          cases oLog with
          | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hIn
          | some log =>
            simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
              bind_tc_ok] at hIn
            cases hOr : log.origin with
            | Maintenance _ => simp [hOr] at hIn
            | Operation key =>
              simp only [hOr] at hIn
              rcases bind_eq_ok hIn with ⟨oPl, _, hIn⟩
              cases oPl with
              | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hIn
              | some plan =>
                simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                  bind_tc_ok] at hIn
                rcases bind_eq_ok hIn with ⟨bPlanKey, hbPlanKey, hIn⟩
                rcases if_err_eq_ok hIn with ⟨hPlanKeyF, hIn⟩
                have hPlanKeyEq : plan.key = key := by
                  by_contra hne
                  have hT := (opKey_ne_ok_iff plan.key key bPlanKey hbPlanKey).mpr hne
                  rw [hT] at hPlanKeyF; cases hPlanKeyF
                rcases bind_eq_ok hIn with ⟨bKSb, hbKSb, hIn⟩; rcases if_err_eq_ok hIn with ⟨hKSbF, hIn⟩
                have hKSbEq : key.sandbox = sb := by
                  by_contra hne
                  have hT := (sandboxId_ne_ok_iff key.sandbox sb bKSb hbKSb).mpr hne
                  rw [hT] at hKSbF; cases hKSbF
                cases hCurOp : row.current_operation with
                | none => simp [hCurOp, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hIn
                | some curOp =>
                  simp only [hCurOp, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                    bind_tc_ok] at hIn
                  rcases bind_eq_ok hIn with ⟨bEqOp, hbEqOp, hIn⟩
                  rcases if_err_eq_ok hIn with ⟨hEqOpF, hIn⟩
                  have hOpNe : key.operation ≠ curOp.id := by
                    intro he
                    simp only [OperationId.Insts.CoreCmpPartialEqOperationId.eq, he] at hbEqOp
                    have : bEqOp = true := (Result.ok_injective hbEqOp).symm
                    rw [this] at hEqOpF; exact Bool.false_ne_true hEqOpF.symm
                  by_cases hPg : plan.generation != row.generation
                  · simp [hPg] at hIn
                  · simp only [hPg, ↓reduceIte] at hIn
                    rcases bind_eq_ok hIn with ⟨_, _, hIn⟩
                    rcases bind_eq_ok hIn with ⟨_, _, hIn⟩; rcases if_err_eq_ok hIn with ⟨_, hIn⟩
                    rcases bind_eq_ok hIn with ⟨_, _, hIn⟩; rcases if_not_err_eq_ok hIn with ⟨_, hIn⟩
                    refine ⟨sb, row, hSb, hGetRow, hT, hRev, ?_⟩
                    cases hC : eff.logical.command with
                    | FreezeVm csb ep gen vm =>
                      simp only [hC] at hIn hSb
                      have hSbEq : csb = sb := Result.ok_injective hSb
                      unfold worker.late_capture.freeze at hIn
                      simp only [Command.sandbox, bind_tc_ok] at hIn
                      rcases bind_eq_ok hIn with ⟨oVm, hGetVm, hIn⟩
                      cases oVm with
                      | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hIn
                      | some stored =>
                        simp only [World.vm_record] at hGetVm
                        simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                          bind_tc_ok] at hIn
                        rcases bind_eq_ok hIn with ⟨bSsb, hbSsb, hIn⟩; rcases if_err_eq_ok hIn with ⟨hSsbF, hIn⟩
                        have hSsbEq : stored.sandbox = sb := by
                          rw [← hSbEq]
                          by_contra hne
                          exact Bool.false_ne_true (hSsbF.symm.trans ((sandboxId_ne_ok_iff stored.sandbox csb bSsb hbSsb).mpr hne))
                        rcases bind_eq_ok hIn with ⟨_, _, hIn⟩; rcases if_err_eq_ok hIn with ⟨_, hIn⟩
                        by_cases hg1 : stored.generation != gen
                        · simp [hg1] at hIn
                        · simp only [hg1, ↓reduceIte] at hIn
                          by_cases hg2 : gen != plan.generation
                          · simp [hg2] at hIn
                          · simp only [hg2, ↓reduceIte] at hIn
                            rcases bind_eq_ok hIn with ⟨_, _, hIn⟩; rcases if_err_eq_ok hIn with ⟨_, hIn⟩
                            rcases bind_eq_ok hIn with ⟨bSt, hbSt, hIn⟩; rcases if_err_eq_ok hIn with ⟨hStF, hIn⟩
                            have hStExec : stored.status = VmStatus.Executing := by
                              by_contra hne
                              exact Bool.false_ne_true (hStF.symm.trans ((vmStatus_ne_ok_iff stored.status VmStatus.Executing bSt hbSt).mpr hne))
                            rw [world_clone_eq, bind_tc_ok] at hIn
                            rcases bind_eq_ok hIn with ⟨w1, hPutVm, hRet⟩
                            have hOk := core.result.Result.Ok.inj (Result.ok_injective hRet)
                            subst hOk
                            have hVP := put_vm_preserves_meta world w1 vm _ hPutVm
                            exact ⟨hSbEq, stored, w1, hGetVm, hSsbEq, hStExec, hPutVm, rfl,
                              hVP.1, hVP.2.1, hVP.2.2, by rw [hSbEq]⟩
                    | SealSnapshot csb ep gen vm ws snap man =>
                      simp only [hC] at hIn hSb
                      have hSbEq : csb = sb := Result.ok_injective hSb
                      unfold worker.late_capture.seal at hIn
                      simp only [Command.sandbox, bind_tc_ok] at hIn
                      by_cases hg : gen != plan.generation
                      · simp [hg] at hIn
                      · simp only [hg, ↓reduceIte] at hIn
                        rcases bind_eq_ok hIn with ⟨_, _, hIn⟩; rcases if_err_eq_ok hIn with ⟨_, hIn⟩
                        rcases bind_eq_ok hIn with ⟨_, _, hIn⟩; rcases if_err_eq_ok hIn with ⟨_, hIn⟩
                        rcases bind_eq_ok hIn with ⟨_, _, hIn⟩; rcases if_err_eq_ok hIn with ⟨_, hIn⟩
                        rcases bind_eq_ok hIn with ⟨oSn, _, hIn⟩
                        cases oSn with
                        | some _ => simp at hIn
                        | none =>
                          rcases bind_eq_ok hIn with ⟨oVm, _, hIn⟩
                          cases oVm with
                          | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hIn
                          | some storedVm =>
                            simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                              bind_tc_ok] at hIn
                            rcases bind_eq_ok hIn with ⟨_, _, hIn⟩; rcases if_err_eq_ok hIn with ⟨_, hIn⟩
                            rcases bind_eq_ok hIn with ⟨_, _, hIn⟩; rcases if_err_eq_ok hIn with ⟨_, hIn⟩
                            by_cases hg2 : storedVm.generation != gen
                            · simp [hg2] at hIn
                            · simp only [hg2, ↓reduceIte] at hIn
                              rcases bind_eq_ok hIn with ⟨_, _, hIn⟩; rcases if_err_eq_ok hIn with ⟨_, hIn⟩
                              rw [world_clone_eq, bind_tc_ok] at hIn
                              rcases bind_eq_ok hIn with ⟨wNext, hPutSn, hRet⟩
                              have hOk := core.result.Result.Ok.inj (Result.ok_injective hRet)
                              subst hOk
                              have hSP := put_snapshot_spec world wNext snap _ hPutSn
                              exact ⟨hSbEq, hSP.1, hSP.2.1, hSP.2.2.1, hSP.2.2.2.1, by rw [hSbEq]⟩
                    | CommitSnapshot csb ep gen snap man =>
                      simp only [hC] at hIn hSb
                      have hSbEq : csb = sb := Result.ok_injective hSb
                      unfold worker.late_capture.commit at hIn
                      simp only [Command.sandbox, bind_tc_ok] at hIn
                      by_cases hg : gen != plan.generation
                      · simp [hg] at hIn
                      · simp only [hg, ↓reduceIte] at hIn
                        rcases bind_eq_ok hIn with ⟨_, _, hIn⟩; rcases if_err_eq_ok hIn with ⟨_, hIn⟩
                        rcases bind_eq_ok hIn with ⟨oSn, hGetSn, hIn⟩
                        cases oSn with
                        | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hIn
                        | some storedSnap =>
                          simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                            bind_tc_ok] at hIn
                          rcases bind_eq_ok hIn with ⟨_, _, hIn⟩; rcases if_err_eq_ok hIn with ⟨_, hIn⟩
                          rcases bind_eq_ok hIn with ⟨_, _, hIn⟩; rcases if_err_eq_ok hIn with ⟨_, hIn⟩
                          by_cases hg2 : storedSnap.source_generation != gen
                          · simp [hg2] at hIn
                          · simp only [hg2, ↓reduceIte] at hIn
                            rcases bind_eq_ok hIn with ⟨_, _, hIn⟩; rcases if_err_eq_ok hIn with ⟨_, hIn⟩
                            rcases bind_eq_ok hIn with ⟨_, _, hIn⟩; rcases if_err_eq_ok hIn with ⟨_, hIn⟩
                            rcases bind_eq_ok hIn with ⟨bSt, hbSt, hIn⟩; rcases if_err_eq_ok hIn with ⟨hStF, hIn⟩
                            have hLocal : storedSnap.stage = SnapshotStage.LocalSealed := by
                              by_contra hne
                              exact Bool.false_ne_true
                                (hStF.symm.trans ((snapshotStage_ne_ok_iff storedSnap.stage SnapshotStage.LocalSealed bSt hbSt).mpr hne))
                            simp only [world_clone_eq, operation_plan_clone_eq, bind_tc_ok] at hIn
                            rcases bind_eq_ok hIn with ⟨o1, hAndThen, hIn⟩
                            cases o1 with
                            | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hIn
                            | some hCap' =>
                              simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                                bind_tc_ok] at hIn
                              rcases option_and_then_observe_some plan.capture hCap' hAndThen with
                                ⟨hCap, _, hObs⟩
                              rcases bind_eq_ok hIn with ⟨sPl, hPutPl, hIn⟩
                              rcases bind_eq_ok hIn with ⟨wNext, hPutSn, hRet⟩
                              have hOk := core.result.Result.Ok.inj (Result.ok_injective hRet)
                              subst hOk
                              have hSP := put_snapshot_spec { world with operation_plans := sPl }
                                wNext snap _ hPutSn
                              have hGetSnNew := store_get_put_same
                                SnapshotId.Insts.CoreCmpPartialEqSnapshotId snapshotId_lawful_eq
                                world.snapshots wNext.snapshots snap _ hSP.2.2.2.2
                              have hCurSame : transition.current_capture wNext sb row =
                                  transition.current_capture world sb row := by
                                rw [current_capture_congr wNext { world with operation_plans := sPl } sb row hSP.2.2.1]
                                unfold transition.current_capture
                                simp only [hCurOp, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                                  transition.operation_key, bind_tc_ok]
                                have hKeyNe : ({ sandbox := sb, operation := curOp.id } : OperationKey) ≠ plan.key := by
                                  intro he
                                  rw [hPlanKeyEq] at he
                                  exact hOpNe (congrArg OperationKey.operation he).symm
                                have hOther := store_get_put_other
                                  OperationKey.Insts.CoreCmpPartialEqOperationKey
                                  operationKey_lawful_eq world.operation_plans sPl
                                  plan.key { sandbox := sb, operation := curOp.id }
                                  { plan with capture := some hCap' } hKeyNe hPutPl
                                simp only [hOther]
                              exact ⟨hSbEq, storedSnap, hCap, hCap', hGetSn, hLocal,
                                hSP.1, hSP.2.1, hSP.2.2.2.1, hGetSnNew, hObs,
                                observe_bundle_registered hCap hCap' hObs, hCurSame, rfl⟩
                    | _ => simp [hC] at hbMatch

/-! ## Helper extractor for the general `handle_worker` body -/

private theorem handle_worker_unfold_non_pause (world : World) (eff : EffectId)
    (dec : worker.WorkerDecision)
    (hPNone : worker.pause_stop.record world eff = ok none)
    (h : worker.handle_worker world eff = ok (core.result.Result.Ok dec)) :
    terminal.record_late_startup world eff = ok (core.result.Result.Ok dec) ∨
    worker.late_capture.record world eff = ok (some (core.result.Result.Ok dec)) ∨
    (match eff.logical.command with
     | Command.InstallFence sandbox epoch terminal =>
       (do
         let o3 ← store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sandbox
         match o3 with
         | none => ok (core.result.Result.Err worker.WorkerReject.SandboxNotFound)
         | some record =>
           if epoch != record.epoch then ok (core.result.Result.Err worker.WorkerReject.IdentityMismatch)
           else if terminal != record.terminal then ok (core.result.Result.Err worker.WorkerReject.IdentityMismatch)
           else
             let o4 ← store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.worker_fences sandbox
             let b5 ← worker.fence_can_advance o4 epoch terminal
             if b5 then
               let b6 ← Phase.Insts.CoreCmpPartialEqPhase.eq record.phase Phase.Starting
               if b6 then
                 if record.terminal then ok (core.result.Result.Err worker.WorkerReject.Terminal)
                 else let next ← worker.apply_start_fence world sandbox record
                      ok (core.result.Result.Ok { event := worker.WorkerEvent.InstallFence sandbox, next })
               else
                 let b7 ← worker.revocation_phase record.phase
                 if b7 then
                   match record.net_slot with
                   | none => let next ← worker.apply_revocation_fence world sandbox record
                             ok (core.result.Result.Ok { event := worker.WorkerEvent.InstallFence sandbox, next })
                   | some slot_id =>
                     let o5 ← store.Store.get NetSlotId.Insts.CoreCmpPartialEqNetSlotId world.net_slots slot_id
                     match o5 with
                     | none => ok (core.result.Result.Err worker.WorkerReject.ResourceNotFound)
                     | some slot =>
                       let b8 ← core.cmp.PartialEq.ne.trait_default SandboxId.Insts.CoreCmpPartialEqSandboxId slot.sandbox sandbox
                       if b8 then ok (core.result.Result.Err worker.WorkerReject.IdentityMismatch)
                       else let next ← worker.apply_revocation_fence world sandbox record
                            ok (core.result.Result.Ok { event := worker.WorkerEvent.InstallFence sandbox, next })
                 else ok (core.result.Result.Err worker.WorkerReject.WrongPhase)
             else ok (core.result.Result.Err worker.WorkerReject.FenceNotReady)) =
         ok (core.result.Result.Ok dec)
     | _ => True) := by
  unfold worker.handle_worker at h
  rw [hPNone, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rw [command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨bAb, _, h⟩
  cases bAb with
  | true => exact Or.inl (by simpa using h)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
    cases oLC with
    | some r => exact Or.inr (Or.inl (by rw [← Result.ok_injective h]; exact hLC))
    | none =>
      simp only [] at h
      refine Or.inr (Or.inr ?_)
      cases hC : eff.logical.command with
      | InstallFence _ _ _ => simp only [hC] at h; exact h
      | _ => trivial

/-! ## 1. `InstallFence` -/

@[qedup.proof of := HandleWorkerInstallFenceContract]
theorem handle_worker_install_fence_contract_proof : HandleWorkerInstallFenceContract := by
  intro world eff sb ep term dec hCmd h
  have hPNone : worker.pause_stop.record world eff = ok none := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rcases handle_worker_unfold_non_pause world eff dec hPNone h with hLate | hLC | hBody
  · rcases record_late_startup_ok_spec world eff dec hLate with ⟨_, sb', row, hSb, _, hUp, hM⟩
    simp only [hCmd, Command.sandbox] at hSb hM
    have hSbEq : sb = sb' := Result.ok_injective hSb
    subst hSbEq
    rcases hM with ⟨_, hSbs, hVms, hPls, hEv⟩
    exact ⟨hVms, hUp, Or.inl hSbs, fun s r => current_capture_congr dec.next world s r hPls, hEv⟩
  · rcases late_capture_record_some_spec world eff dec hLC with ⟨_, _, _, _, _, _, hM⟩
    simp only [hCmd] at hM
  · simp only [hCmd] at hBody
    rcases bind_eq_ok hBody with ⟨o3, hGetSb, hBody⟩
    cases o3 with
    | none => simp at hBody
    | some record =>
      by_cases c1 : ep != record.epoch
      · simp [c1] at hBody
      · simp only [c1, ↓reduceIte] at hBody
        by_cases c2 : term != record.terminal
        · simp [c2] at hBody
        · simp only [c2, ↓reduceIte] at hBody
          rcases bind_eq_ok hBody with ⟨_, _, hBody⟩
          rcases bind_eq_ok hBody with ⟨_, _, hBody⟩
          rcases if_not_err_eq_ok hBody with ⟨_, hBody⟩
          rcases bind_eq_ok hBody with ⟨b6, _, hBody⟩
          cases b6 with
          | true =>
            simp only [↓reduceIte] at hBody
            rcases if_err_eq_ok hBody with ⟨_, hBody⟩
            rcases bind_eq_ok hBody with ⟨wNext, hASF, hRet⟩
            have hOk := core.result.Result.Ok.inj (Result.ok_injective hRet)
            subst hOk
            unfold worker.apply_start_fence at hASF
            rw [world_clone_eq, bind_tc_ok] at hASF
            rcases bind_eq_ok hASF with ⟨_, _, hASF⟩
            rw [← Result.ok_injective hASF]
            exact ⟨rfl, rfl, Or.inl rfl, fun _ _ => rfl, rfl⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hBody
            rcases bind_eq_ok hBody with ⟨b7, _, hBody⟩
            rcases if_not_err_eq_ok hBody with ⟨_, hBody⟩
            cases hNs : record.net_slot with
            | none =>
              simp only [hNs] at hBody
              rcases bind_eq_ok hBody with ⟨wNext, hARF, hRet⟩
              have hOk := core.result.Result.Ok.inj (Result.ok_injective hRet)
              subst hOk
              rcases apply_revocation_fence_spec world wNext sb record hARF with ⟨hV, hP, hU, hPut⟩
              exact ⟨hV, hU, Or.inr ⟨record, hGetSb, hPut⟩,
                fun s r => current_capture_congr wNext world s r hP, rfl⟩
            | some slotId =>
              simp only [hNs] at hBody
              rcases bind_eq_ok hBody with ⟨o5, _, hBody⟩
              cases o5 with
              | none => simp at hBody
              | some _ =>
                rcases bind_eq_ok hBody with ⟨_, _, hBody⟩
                rcases if_err_eq_ok hBody with ⟨_, hBody⟩
                rcases bind_eq_ok hBody with ⟨wNext, hARF, hRet⟩
                have hOk := core.result.Result.Ok.inj (Result.ok_injective hRet)
                subst hOk
                rcases apply_revocation_fence_spec world wNext sb record hARF with ⟨hV, hP, hU, hPut⟩
                exact ⟨hV, hU, Or.inr ⟨record, hGetSb, hPut⟩,
                  fun s r => current_capture_congr wNext world s r hP, rfl⟩

/-! ## 2–7. Remaining general `handle_worker` commands -/

@[qedup.proof of := HandleWorkerPrepareVmContract]
theorem handle_worker_prepare_vm_contract_proof : HandleWorkerPrepareVmContract := by
  intro world eff sb ep gen vm slot src dec hCmd h
  unfold worker.handle_worker at h
  have hPNone : worker.pause_stop.record world eff = ok none := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rw [hPNone, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rw [hCmd, command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨bAb, hbAb, h⟩
  cases bAb with
  | true =>
    simp only [↓reduceIte] at h
    rcases record_late_startup_ok_spec world eff dec h with ⟨hAbort, sb', row, hSb, hGetRow, hUp, hM⟩
    have hRT := startup_abort_implies_revoking_term world eff sb' row hSb hGetRow hAbort
    simp only [hCmd, Command.sandbox] at hSb hM
    have hSbEq : sb = sb' := Result.ok_injective hSb
    subst hSbEq
    rcases hM with ⟨_, w1, hPutVm, hVms, hPutSb, hCap, hEv⟩
    exact ⟨row, w1, { row with current_vm := some vm, net_slot := some slot },
      hGetRow, hUp, hPutVm, hVms, rfl, hPutSb, Or.inr hRT, hCap, hEv⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
    cases oLC with
    | some r =>
      have hrEq : r = core.result.Result.Ok dec := Result.ok_injective h
      subst hrEq
      rcases late_capture_record_some_spec world eff dec hLC with ⟨_, _, _, _, _, _, hM⟩
      simp only [hCmd] at hM
    | none =>
      rcases bind_eq_ok h with ⟨o3, hGetSb, h⟩
      cases o3 with
      | none => simp at h
      | some record =>
        rcases bind_eq_ok h with ⟨b5, hb5, h⟩; rcases if_err_eq_ok h with ⟨h5F, h⟩
        have hStart : record.phase = Phase.Starting := by
          by_contra hne
          exact Bool.false_ne_true (h5F.symm.trans ((phase_ne_ok_iff record.phase Phase.Starting b5 hb5).mpr hne))
        rcases if_err_eq_ok h with ⟨hTerm, h⟩
        by_cases ce : ep != record.epoch
        · simp [ce] at h
        · simp only [ce, ↓reduceIte] at h
          by_cases cg : gen != record.generation
          · simp [cg] at h
          · simp only [cg, ↓reduceIte] at h
            rcases bind_eq_ok h with ⟨rPlan, _, h⟩
            cases rPlan with
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
            | Ok p =>
              cases p with
              | mk _ plan =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                by_cases cp1 : plan.epoch != record.epoch
                · simp [cp1] at h
                · simp only [cp1, ↓reduceIte] at h
                  by_cases cp2 : plan.generation != record.generation
                  · simp [cp2] at h
                  · simp only [cp2, ↓reduceIte] at h
                    rcases if_not_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                    have hRes :
                        ∃ wNext,
                          worker.prepare_resources world sb record vm slot = ok wNext ∧
                          dec = { event := worker.WorkerEvent.PrepareVm sb vm slot src, next := wNext } := by
                      cases src with
                      | none =>
                        rcases bind_eq_ok h with ⟨wNext, hPrep, hRet⟩
                        exact ⟨wNext, hPrep, (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm⟩
                      | some _ =>
                        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                        rcases bind_eq_ok h with ⟨wNext, hPrep, hRet⟩
                        exact ⟨wNext, hPrep, (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm⟩
                    rcases hRes with ⟨wNext, hPrep, hDecEq⟩
                    subst hDecEq
                    rcases prepare_resources_spec world wNext sb record vm slot hPrep with
                      ⟨w1, hPutVm, hVms, hPls, hUp, hPutSb⟩
                    exact ⟨record, w1, { record with current_vm := some vm, net_slot := some slot },
                      hGetSb, hUp, hPutVm, hVms, rfl, hPutSb,
                      Or.inl ⟨hStart, hTerm, hPls⟩,
                      fun s r => current_capture_congr wNext world s r hPls, rfl⟩

@[qedup.proof of := HandleWorkerConfigureNetworkContract]
theorem handle_worker_configure_network_contract_proof : HandleWorkerConfigureNetworkContract := by
  intro world eff sb ep gen vm slot pol dec hCmd h
  unfold worker.handle_worker at h
  have hPNone : worker.pause_stop.record world eff = ok none := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rw [hPNone, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rw [hCmd, command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨bAb, _, h⟩
  cases bAb with
  | true =>
    simp only [↓reduceIte] at h
    rcases record_late_startup_ok_spec world eff dec h with ⟨_, sb', _, hSb, _, hUp, hM⟩
    simp only [hCmd, Command.sandbox] at hSb hM
    have hSbEq : sb = sb' := Result.ok_injective hSb
    subst hSbEq
    exact ⟨hM.2.1, hM.2.2.1, hM.2.2.2.1, hUp, hM.2.2.2.2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
    cases oLC with
    | some r =>
      have hrEq : r = core.result.Result.Ok dec := Result.ok_injective h
      subst hrEq
      rcases late_capture_record_some_spec world eff dec hLC with ⟨_, _, _, _, _, _, hM⟩
      simp only [hCmd] at hM
    | none =>
      rcases bind_eq_ok h with ⟨o3, _, h⟩
      cases o3 with
      | none => simp at h
      | some record =>
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        rcases if_err_eq_ok h with ⟨_, h⟩
        by_cases c1 : ep != record.epoch
        · simp [c1] at h
        · simp only [c1, ↓reduceIte] at h
          by_cases c2 : gen != record.generation
          · simp [c2] at h
          · simp only [c2, ↓reduceIte] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨o4, _, h⟩
            cases o4 with
            | none => simp at h
            | some stored =>
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
              by_cases hg : stored.generation != record.generation
              · simp [hg] at h
              · simp only [hg, ↓reduceIte] at h
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                simp only [world_clone_eq, net_slot_clone_eq, bind_tc_ok] at h
                rcases bind_eq_ok h with ⟨wNext, hPutSl, hRet⟩
                have hOk := (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm
                subst hOk
                have hP := put_slot_preserves world wNext slot _ hPutSl
                exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, rfl⟩

@[qedup.proof of := HandleWorkerApplyFilePolicyContract]
theorem handle_worker_apply_file_policy_contract_proof : HandleWorkerApplyFilePolicyContract := by
  intro world eff sb ep gen ws pol dec hCmd h
  unfold worker.handle_worker at h
  have hPNone : worker.pause_stop.record world eff = ok none := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rw [hPNone, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rw [hCmd, command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨bAb, _, h⟩
  cases bAb with
  | true =>
    simp only [↓reduceIte] at h
    rcases record_late_startup_ok_spec world eff dec h with ⟨_, sb', _, hSb, _, hUp, hM⟩
    simp only [hCmd, Command.sandbox] at hSb hM
    have hSbEq : sb = sb' := Result.ok_injective hSb
    subst hSbEq
    exact ⟨hM.2.1, hM.2.2.1, hM.2.2.2.1, hUp, gen, hM.2.2.2.2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
    cases oLC with
    | some r =>
      have hrEq : r = core.result.Result.Ok dec := Result.ok_injective h
      subst hrEq
      rcases late_capture_record_some_spec world eff dec hLC with ⟨_, _, _, _, _, _, hM⟩
      simp only [hCmd] at hM
    | none =>
      rcases bind_eq_ok h with ⟨o3, _, h⟩
      cases o3 with
      | none => simp at h
      | some record =>
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        rcases if_err_eq_ok h with ⟨_, h⟩
        by_cases c1 : ep != record.epoch
        · simp [c1] at h
        · simp only [c1, ↓reduceIte] at h
          by_cases c2 : gen != record.generation
          · simp [c2] at h
          · simp only [c2, ↓reduceIte] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            simp only [world_clone_eq, bind_tc_ok] at h
            rcases bind_eq_ok h with ⟨_, _, hRet⟩
            have hOk := (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm
            subst hOk
            exact ⟨rfl, rfl, rfl, rfl, record.generation, rfl⟩

@[qedup.proof of := HandleWorkerActivateVmContract]
theorem handle_worker_activate_vm_contract_proof : HandleWorkerActivateVmContract := by
  intro world eff sb ep gen vm dec hCmd h
  unfold worker.handle_worker at h
  have hPNone : worker.pause_stop.record world eff = ok none := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rw [hPNone, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rw [hCmd, command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨bAb, _, h⟩
  cases bAb with
  | true =>
    simp only [↓reduceIte] at h
    rcases record_late_startup_ok_spec world eff dec h with ⟨hAbort, sb', row, hSb, hGetRow, hUp, hM⟩
    have hRT := startup_abort_implies_revoking_term world eff sb' row hSb hGetRow hAbort
    simp only [hCmd, Command.sandbox] at hSb hM
    have hSbEq : sb = sb' := Result.ok_injective hSb
    subst hSbEq
    rcases hM with ⟨_, stored, hGetVm, hSsb, hPutVms, hSbs, hPls, hEv⟩
    exact ⟨row, stored, hGetRow, hGetVm, hSsb, hSbs, hPls, hUp, hEv,
      Or.inr ⟨hRT.2, hRT.1, hPutVms⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
    cases oLC with
    | some r =>
      have hrEq : r = core.result.Result.Ok dec := Result.ok_injective h
      subst hrEq
      rcases late_capture_record_some_spec world eff dec hLC with ⟨_, _, _, _, _, _, hM⟩
      simp only [hCmd] at hM
    | none =>
      rcases bind_eq_ok h with ⟨o3, hGetSb, h⟩
      cases o3 with
      | none => simp at h
      | some record =>
        rcases bind_eq_ok h with ⟨cont, hCont, h⟩
        rcases bind_eq_ok h with ⟨b5, hb5, h⟩
        have hPhIff := phase_ne_ok_iff record.phase Phase.Starting b5 hb5
        cases b5 with
        | true =>
          simp only [↓reduceIte] at h
          cases cont with
          | false => simp at h
          | true =>
            simp only [↓reduceIte] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases if_err_eq_ok h with ⟨hTerm, h⟩
            by_cases ce : ep != record.epoch
            · simp [ce] at h
            · simp only [ce, ↓reduceIte] at h
              by_cases cg : gen != record.generation
              · simp [cg] at h
              · simp only [cg, ↓reduceIte] at h
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                rcases bind_eq_ok h with ⟨o4, hGetVm, h⟩
                cases o4 with
                | none => simp at h
                | some storedVm =>
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨b9, hb9, h⟩; rcases if_err_eq_ok h with ⟨h9F, h⟩
                  have hSsb : storedVm.sandbox = sb := by
                    by_contra hne
                    exact Bool.false_ne_true (h9F.symm.trans ((sandboxId_ne_ok_iff storedVm.sandbox sb b9 hb9).mpr hne))
                  by_cases c10 : storedVm.generation != record.generation
                  · simp [c10] at h
                  · simp only [c10, ↓reduceIte] at h
                    rcases bind_eq_ok h with ⟨b10, hb10, h⟩
                    have hSlotExec :
                        (match record.net_slot with
                          | none => ok (core.result.Result.Err worker.WorkerReject.ResourceNotFound)
                          | some slot_id => do
                            let o5 ← store.Store.get NetSlotId.Insts.CoreCmpPartialEqNetSlotId world.net_slots slot_id
                            match o5 with
                            | none => ok (core.result.Result.Err worker.WorkerReject.ResourceNotFound)
                            | some slot => do
                              let b12 ← core.cmp.PartialEq.ne.trait_default VmId.Insts.CoreCmpPartialEqVmId slot.vm vm
                              if b12 = true then ok (core.result.Result.Err worker.WorkerReject.IdentityMismatch)
                              else if slot.configured = true then do
                                let o6 ← store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.worker_fences sb
                                let b13 ← core.cmp.PartialEq.ne.trait_default
                                  (core.option.Option.Insts.CoreCmpPartialEqOption
                                    (core.cmp.PartialEqShared WorkerFence.Insts.CoreCmpPartialEqWorkerFence))
                                  o6 (some { epoch := record.epoch, terminal := false })
                                if b13 = true then ok (core.result.Result.Err worker.WorkerReject.FenceNotReady)
                                else do
                                  let b14 ← worker.indexed_no_executing_vm world sb
                                  if b14 = true then do
                                    let next ← World.Insts.CoreCloneClone.clone world
                                    let next1 ← worker.put_vm next vm { storedVm with status := VmStatus.Executing }
                                    ok (core.result.Result.Ok { event := worker.WorkerEvent.ActivateVm sb vm, next := next1 })
                                  else do
                                    let next ← World.Insts.CoreCloneClone.clone world
                                    let next1 ← worker.put_vm next vm { storedVm with status := VmStatus.Executing }
                                    ok (core.result.Result.Ok { event := worker.WorkerEvent.ActivateVm sb vm, next := next1 })
                              else ok (core.result.Result.Err worker.WorkerReject.IdentityMismatch)) =
                          ok (core.result.Result.Ok dec) →
                        storedVm.status = VmStatus.Frozen ∨ storedVm.status = VmStatus.Executing →
                        ∃ oldRec stored,
                          store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb =
                            ok (some oldRec) ∧
                          store.Store.get VmId.Insts.CoreCmpPartialEqVmId world.vms vm = ok (some stored) ∧
                          stored.sandbox = sb ∧
                          dec.next.sandboxes = world.sandboxes ∧
                          dec.next.operation_plans = world.operation_plans ∧
                          dec.next.controller_up = world.controller_up ∧
                          dec.event = worker.WorkerEvent.ActivateVm sb vm ∧
                          ((oldRec.terminal = false ∧
                            (∃ w1,
                              worker.put_vm world vm { stored with status := VmStatus.Executing } = ok w1 ∧
                              dec.next.vms = w1.vms) ∧
                            ((oldRec.phase = Phase.Starting ∧
                              stored.status = VmStatus.Prepared ∧
                              worker.indexed_no_executing_vm world sb = ok true) ∨
                             (capture.continuation.continuation_activation_pending world eff.logical.command = ok true ∧
                              (stored.status = VmStatus.Frozen ∨ stored.status = VmStatus.Executing)))) ∨
                           (oldRec.terminal = true ∧
                            oldRec.phase = Phase.Revoking ∧
                            store.Store.put VmId.Insts.CoreCmpPartialEqVmId world.vms vm
                              { stored with status := VmStatus.Executing } = ok dec.next.vms)) := by
                      intro hk hFrOrEx
                      cases hNs : record.net_slot with
                      | none => simp [hNs] at hk
                      | some _ =>
                        simp only [hNs] at hk
                        rcases bind_eq_ok hk with ⟨o5, _, hk⟩
                        cases o5 with
                        | none => simp at hk
                        | some slot =>
                          rcases bind_eq_ok hk with ⟨_, _, hk⟩; rcases if_err_eq_ok hk with ⟨_, hk⟩
                          rcases if_not_err_eq_ok hk with ⟨_, hk⟩
                          rcases bind_eq_ok hk with ⟨_, _, hk⟩
                          rcases bind_eq_ok hk with ⟨_, _, hk⟩; rcases if_err_eq_ok hk with ⟨_, hk⟩
                          rcases bind_eq_ok hk with ⟨b14, _, hk⟩
                          cases b14 <;> simp only [Bool.false_eq_true, ↓reduceIte, world_clone_eq, bind_tc_ok] at hk
                          all_goals
                            rcases bind_eq_ok hk with ⟨w1, hPutVm, hRet⟩
                            have hOk := (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm
                            subst hOk
                            have hP := put_vm_preserves_meta world w1 vm _ hPutVm
                            exact ⟨record, storedVm, hGetSb, hGetVm, hSsb, hP.1, hP.2.1, hP.2.2, rfl,
                              Or.inl ⟨hTerm, ⟨w1, hPutVm, rfl⟩, Or.inr ⟨by simpa [hCmd] using hCont, hFrOrEx⟩⟩⟩
                    cases b10 with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at h
                      exact hSlotExec h (Or.inl (by
                        by_contra hne
                        exact Bool.false_ne_true ((vmStatus_ne_ok_iff storedVm.status VmStatus.Frozen false hb10).mpr hne)))
                    | true =>
                      simp only [↓reduceIte] at h
                      rcases bind_eq_ok h with ⟨b11, hb11, h⟩
                      rcases if_err_eq_ok h with ⟨h11F, h⟩
                      exact hSlotExec h (Or.inr (by
                        by_contra hne
                        exact Bool.false_ne_true (h11F.symm.trans ((vmStatus_ne_ok_iff storedVm.status VmStatus.Executing b11 hb11).mpr hne))))
        | false =>
          have hStart : record.phase = Phase.Starting := by
            by_contra hne; exact Bool.false_ne_true (hPhIff.mpr hne)
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases cont with
          | true =>
            simp only [↓reduceIte] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases if_err_eq_ok h with ⟨hTerm, _⟩
            unfold capture.continuation.continuation_activation_pending at hCont
            simp only [hCmd] at hCont
            rcases bind_eq_ok hCont with ⟨oR, hGR, hCont⟩
            cases oR with
            | none => simp at hCont
            | some r =>
              simp only [World.sandbox_record] at hGR
              have hEqR : r = record := Option.some.inj (Result.ok_injective (hGR.symm.trans hGetSb))
              subst r
              cases hOp : record.current_operation with
              | none => simp [hOp] at hCont
              | some _ =>
                simp only [hOp, hTerm, hStart] at hCont
                simp [Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant] at hCont
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            rcases if_err_eq_ok h with ⟨hTerm, h⟩
            by_cases ce : ep != record.epoch
            · simp [ce] at h
            · simp only [ce, ↓reduceIte] at h
              by_cases cg : gen != record.generation
              · simp [cg] at h
              · simp only [cg, ↓reduceIte] at h
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                rcases bind_eq_ok h with ⟨o4, hGetVm, h⟩
                cases o4 with
                | none => simp at h
                | some storedVm =>
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨b9, hb9, h⟩; rcases if_err_eq_ok h with ⟨h9F, h⟩
                  have hSsb : storedVm.sandbox = sb := by
                    by_contra hne
                    exact Bool.false_ne_true (h9F.symm.trans ((sandboxId_ne_ok_iff storedVm.sandbox sb b9 hb9).mpr hne))
                  by_cases c10 : storedVm.generation != record.generation
                  · simp [c10] at h
                  · simp only [c10, ↓reduceIte] at h
                    rcases bind_eq_ok h with ⟨bPrep, hbPrep, h⟩; rcases if_err_eq_ok h with ⟨hPrepF, h⟩
                    have hPrep : storedVm.status = VmStatus.Prepared := by
                      by_contra hne
                      exact Bool.false_ne_true (hPrepF.symm.trans ((vmStatus_ne_ok_iff storedVm.status VmStatus.Prepared bPrep hbPrep).mpr hne))
                    cases hNs : record.net_slot with
                    | none => simp [hNs] at h
                    | some _ =>
                      simp only [hNs] at h
                      rcases bind_eq_ok h with ⟨o5, _, h⟩
                      cases o5 with
                      | none => simp at h
                      | some _ =>
                        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                        rcases if_not_err_eq_ok h with ⟨_, h⟩
                        rcases bind_eq_ok h with ⟨_, _, h⟩
                        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                        rcases bind_eq_ok h with ⟨b14, hb14, h⟩
                        cases b14 with
                        | false => simp at h
                        | true =>
                          simp only [↓reduceIte, world_clone_eq, bind_tc_ok] at h
                          rcases bind_eq_ok h with ⟨w1, hPutVm, hRet⟩
                          have hOk := (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm
                          subst hOk
                          have hP := put_vm_preserves_meta world w1 vm _ hPutVm
                          exact ⟨record, storedVm, hGetSb, hGetVm, hSsb, hP.1, hP.2.1, hP.2.2, rfl,
                            Or.inl ⟨hTerm, ⟨w1, hPutVm, rfl⟩, Or.inl ⟨hStart, hPrep, hb14⟩⟩⟩

@[qedup.proof of := HandleWorkerFreezeVmContract]
theorem handle_worker_freeze_vm_contract_proof : HandleWorkerFreezeVmContract := by
  intro world eff sb ep gen vm dec hCmd h
  unfold worker.handle_worker at h
  have hPNone : worker.pause_stop.record world eff = ok none := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rw [hPNone, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rw [hCmd, command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨bAb, _, h⟩
  cases bAb with
  | true =>
    simp only [↓reduceIte] at h
    rcases record_late_startup_ok_spec world eff dec h with ⟨_, _, _, _, _, _, hM⟩
    simp only [hCmd] at hM
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
    cases oLC with
    | some r =>
      have hrEq : r = core.result.Result.Ok dec := Result.ok_injective h
      subst hrEq
      rcases late_capture_record_some_spec world eff dec hLC with ⟨sb', row, hSb, hGetRow, hT, hRev, hM⟩
      simp only [hCmd, Command.sandbox] at hSb hM
      have hSbEq : sb = sb' := Result.ok_injective hSb; subst hSbEq
      rcases hM with ⟨_, stored, w1, hGetVm, hSsb, hExec, hPutVm, hVms, hSbs, hPls, hUp, hEv⟩
      exact ⟨row, stored, w1, hGetRow, hGetVm, hSsb, hExec, Or.inr ⟨hRev, hT⟩,
        hPutVm, hVms, hSbs, hPls, hUp, hEv⟩
    | none =>
      rcases bind_eq_ok h with ⟨o3, hGetSb, h⟩
      cases o3 with
      | none => simp at h
      | some record =>
        rcases bind_eq_ok h with ⟨b5, hb5, h⟩; rcases if_err_eq_ok h with ⟨h5F, h⟩
        have hPausing : record.phase = Phase.Pausing := by
          by_contra hne
          exact Bool.false_ne_true (h5F.symm.trans ((phase_ne_ok_iff record.phase Phase.Pausing b5 hb5).mpr hne))
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
        by_cases ce : ep != record.epoch
        · simp [ce] at h
        · simp only [ce, ↓reduceIte] at h
          by_cases cg : gen != record.generation
          · simp [cg] at h
          · simp only [cg, ↓reduceIte] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨o4, hGetVm, h⟩
            cases o4 with
            | none => simp at h
            | some storedVm =>
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
              rcases bind_eq_ok h with ⟨b9, hb9, h⟩; rcases if_err_eq_ok h with ⟨h9F, h⟩
              have hSsb : storedVm.sandbox = sb := by
                by_contra hne
                exact Bool.false_ne_true (h9F.symm.trans ((sandboxId_ne_ok_iff storedVm.sandbox sb b9 hb9).mpr hne))
              by_cases c10 : storedVm.generation != record.generation
              · simp [c10] at h
              · simp only [c10, ↓reduceIte] at h
                rcases bind_eq_ok h with ⟨bSt, hbSt, h⟩; rcases if_err_eq_ok h with ⟨hStF, h⟩
                have hExec : storedVm.status = VmStatus.Executing := by
                  by_contra hne
                  exact Bool.false_ne_true (hStF.symm.trans ((vmStatus_ne_ok_iff storedVm.status VmStatus.Executing bSt hbSt).mpr hne))
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                rw [world_clone_eq, bind_tc_ok] at h
                rcases bind_eq_ok h with ⟨w1, hPutVm, hRet⟩
                have hOk := core.result.Result.Ok.inj (Result.ok_injective hRet)
                subst hOk
                have hP := put_vm_preserves_meta world w1 vm _ hPutVm
                exact ⟨record, storedVm, w1, hGetSb, hGetVm, hSsb, hExec, Or.inl hPausing,
                  hPutVm, rfl, hP.1, hP.2.1, hP.2.2, rfl⟩

@[qedup.proof of := HandleWorkerSealSnapshotContract]
theorem handle_worker_seal_snapshot_contract_proof : HandleWorkerSealSnapshotContract := by
  intro world eff sb ep gen vm ws snap man dec hCmd h
  unfold worker.handle_worker at h
  have hPNone : worker.pause_stop.record world eff = ok none := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rw [hPNone, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rw [hCmd, command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨bAb, _, h⟩
  cases bAb with
  | true =>
    simp only [↓reduceIte] at h
    rcases record_late_startup_ok_spec world eff dec h with ⟨_, _, _, _, _, _, hM⟩
    simp only [hCmd] at hM
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
    cases oLC with
    | some r =>
      have hrEq : r = core.result.Result.Ok dec := Result.ok_injective h
      subst hrEq
      rcases late_capture_record_some_spec world eff dec hLC with ⟨sb', _, hSb, _, _, _, hM⟩
      simp only [hCmd, Command.sandbox] at hSb hM
      have hSbEq : sb = sb' := Result.ok_injective hSb; subst hSbEq
      exact hM.2
    | none =>
      rcases bind_eq_ok h with ⟨o3, _, h⟩
      cases o3 with
      | none => simp at h
      | some record =>
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        by_cases ce : ep != record.epoch
        · simp [ce] at h
        · simp only [ce, ↓reduceIte] at h
          by_cases cg : gen != record.generation
          · simp [cg] at h
          · simp only [cg, ↓reduceIte] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨rPl, _, h⟩
            cases rPl with
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
            | Ok p =>
              cases p with
              | mk _ plan =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                by_cases cp1 : plan.epoch != record.epoch
                · simp [cp1] at h
                · simp only [cp1, ↓reduceIte] at h
                  by_cases cp2 : plan.generation != record.generation
                  · simp [cp2] at h
                  · simp only [cp2, ↓reduceIte] at h
                    rcases if_not_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨o4, _, h⟩
                    cases o4 with
                    | none => simp at h
                    | some storedVm =>
                      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                      by_cases cvm : storedVm.generation != record.generation
                      · simp [cvm] at h
                      · simp only [cvm, ↓reduceIte] at h
                        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                        rcases bind_eq_ok h with ⟨_, _, h⟩
                        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                        simp only [world_clone_eq, bind_tc_ok] at h
                        rcases bind_eq_ok h with ⟨wNext, hPutSn, hRet⟩
                        have hOk := (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm
                        subst hOk
                        have hSP := put_snapshot_spec world wNext snap _ hPutSn
                        exact ⟨hSP.1, hSP.2.1, hSP.2.2.1, hSP.2.2.2.1, rfl⟩

/-! ## 8–9. `pause_stop` commands (`CommitSnapshot`, `StopVm`) -/

@[qedup.proof of := HandleWorkerCommitSnapshotContract]
theorem handle_worker_commit_snapshot_contract_proof : HandleWorkerCommitSnapshotContract := by
  intro world eff sb ep gen snap man dec hCmd h
  unfold worker.handle_worker at h
  have hPRec : worker.pause_stop.record world eff =
      worker.pause_stop.execute world eff >>= fun r => ok (some r) := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rw [hPRec, bind_assoc] at h
  rcases bind_eq_ok h with ⟨rExec, hExec, h⟩
  simp only [bind_tc_ok] at h
  have hRExecOk : rExec = core.result.Result.Ok dec := Result.ok_injective h
  subst hRExecOk
  unfold worker.pause_stop.execute at hExec
  rw [hCmd, command_clone_eq, bind_tc_ok] at hExec
  rcases bind_eq_ok hExec with ⟨_, _, hExec⟩
  rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_err_eq_ok hExec with ⟨_, hExec⟩
  rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_not_err_eq_ok hExec with ⟨_, hExec⟩
  rcases bind_eq_ok hExec with ⟨_, _, hExec⟩
  rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_not_err_eq_ok hExec with ⟨_, hExec⟩
  rcases bind_eq_ok hExec with ⟨oLC, hLC, hExec⟩
  cases oLC with
  | some r =>
    have hrEq : r = core.result.Result.Ok dec := Result.ok_injective hExec
    subst hrEq
    rcases late_capture_record_some_spec world eff dec hLC with ⟨sb', row, hSb, hGetRow, hT, hRev, hM⟩
    simp only [hCmd, Command.sandbox] at hSb hM
    have hSbEq : sb = sb' := Result.ok_injective hSb; subst hSbEq
    rcases hM with ⟨_, storedSnap, hCap, hCap', hGetSn, hLocal, hSbs, hVms, hUp, hGetSnNew, hObs, hReg, hCurSame, hEv⟩
    exact ⟨row, storedSnap, hCap, hCap', hGetRow, hGetSn, hLocal, hSbs, hVms, hUp,
      hGetSnNew, hObs, hReg, Or.inr ⟨hRev, hT, hCurSame⟩, hEv⟩
  | none =>
    unfold worker.pause_stop.commit_snapshot at hExec
    rcases bind_eq_ok hExec with ⟨oSn, hGetSn, hExec⟩
    cases oSn with
    | none => simp at hExec
    | some storedSnap =>
      rcases bind_eq_ok hExec with ⟨oSb, hGetSb, hExec⟩
      cases oSb with
      | none => simp at hExec
      | some record =>
        by_cases ce : ep != record.epoch
        · simp [ce] at hExec
        · simp only [ce, ↓reduceIte] at hExec
          by_cases cg : gen != record.generation
          · simp [cg] at hExec
          · simp only [cg, ↓reduceIte] at hExec
            rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_err_eq_ok hExec with ⟨_, hExec⟩
            rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_err_eq_ok hExec with ⟨_, hExec⟩
            rcases bind_eq_ok hExec with ⟨bPh, hbPh, hExec⟩; rcases if_err_eq_ok hExec with ⟨hPhF, hExec⟩
            have hPausing : record.phase = Phase.Pausing := by
              by_contra hne
              exact Bool.false_ne_true (hPhF.symm.trans ((phase_ne_ok_iff record.phase Phase.Pausing bPh hbPh).mpr hne))
            cases hCvm : record.current_vm with
            | none => simp [hCvm] at hExec
            | some vm =>
              simp only [hCvm] at hExec
              by_cases csg : storedSnap.source_generation != record.generation
              · simp [csg] at hExec
              · simp only [csg, ↓reduceIte] at hExec
                rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_err_eq_ok hExec with ⟨_, hExec⟩
                rcases bind_eq_ok hExec with ⟨bSt, hbSt, hExec⟩; rcases if_err_eq_ok hExec with ⟨hStF, hExec⟩
                have hLocal : storedSnap.stage = SnapshotStage.LocalSealed := by
                  by_contra hne
                  exact Bool.false_ne_true
                    (hStF.symm.trans ((snapshotStage_ne_ok_iff storedSnap.stage SnapshotStage.LocalSealed bSt hbSt).mpr hne))
                rcases bind_eq_ok hExec with ⟨rPlan, hRPlan, hExec⟩
                cases rPlan with
                | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hExec
                | Ok p =>
                  cases p with
                  | mk key plan =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hExec
                    rcases worker_current_plan_ok_spec world sb record key plan hRPlan with
                      ⟨opW, hOpW, hKeyW, hGetPlW⟩
                    rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_err_eq_ok hExec with ⟨_, hExec⟩
                    rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_err_eq_ok hExec with ⟨_, hExec⟩
                    rcases bind_eq_ok hExec with ⟨o2, hCurOld, hExec⟩
                    rcases bind_eq_ok hExec with ⟨o3, hAndThen, hExec⟩
                    cases hO3 : o3 with
                    | none => rw [hO3] at hExec; simp at hExec
                    | some hCap' =>
                      rw [hO3] at hAndThen hExec
                      rcases option_and_then_observe_some o2 hCap' hAndThen with ⟨hCap, hO2Eq, hObs⟩
                      subst hO2Eq
                      have hAndThen' :
                          core.option.Option.and_then
                            P.Insts.CoreOpsFunctionFnOnceTupleCaptureHandoffOptionCaptureHandoff
                            (some hCap) capture.CaptureHandoff.observe_bundle = ok (some hCap') := hAndThen
                      simp only [world_clone_eq, operation_plan_clone_eq, bind_tc_ok] at hExec
                      rcases bind_eq_ok hExec with ⟨o3', hAndThen2, hExec⟩
                      have hO3'Eq : o3' = some hCap' := Result.ok_injective (hAndThen2.symm.trans hAndThen')
                      rw [hO3'Eq] at hExec
                      dsimp only at hExec
                      rcases bind_eq_ok hExec with ⟨sPl, hPutPl, hExec⟩
                      rcases bind_eq_ok hExec with ⟨w1, hPutSn, hExec⟩
                      rcases bind_eq_ok hExec with ⟨bMayStop, _, hExec⟩
                      have hFinal :
                          ∃ wNext,
                            dec = { event := worker.WorkerEvent.CommitSnapshot snap, next := wNext } ∧
                            wNext.sandboxes = w1.sandboxes ∧
                            wNext.vms = w1.vms ∧
                            wNext.snapshots = w1.snapshots ∧
                            wNext.operation_plans = w1.operation_plans ∧
                            wNext.controller_up = w1.controller_up := by
                        cases bMayStop with
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hExec
                          exact ⟨w1, (core.result.Result.Ok.inj (Result.ok_injective hExec)).symm,
                            rfl, rfl, rfl, rfl, rfl⟩
                        | true =>
                          simp only [↓reduceIte] at hExec
                          rcases bind_eq_ok hExec with ⟨w2, hEnq, hRet⟩
                          have hEP := enqueue_preserves w1 w2 _ hEnq
                          exact ⟨w2, (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm,
                            hEP.1, hEP.2.1, hEP.2.2.1, hEP.2.2.2.2.1, hEP.2.2.2.2.2.2.2⟩
                      rcases hFinal with ⟨wNext, hDecEq, hFSb, hFVm, hFSn, hFPl, hFUp⟩
                      subst hDecEq
                      have hSP := put_snapshot_spec { world with operation_plans := sPl } w1 snap _ hPutSn
                      have hGetSnNew := store_get_put_same
                        SnapshotId.Insts.CoreCmpPartialEqSnapshotId snapshotId_lawful_eq
                        world.snapshots w1.snapshots snap _ hSP.2.2.2.2
                      rcases current_capture_some_spec world sb record hCap hCurOld with
                        ⟨op', plan', hOp', hKind', hEp', hGetPl', hK', hPEp', hPGen', _⟩
                      have hGetPlNew := store_get_put_same
                        OperationKey.Insts.CoreCmpPartialEqOperationKey operationKey_lawful_eq
                        world.operation_plans sPl key { plan with capture := some hCap' } hPutPl
                      have hCurNew : transition.current_capture wNext sb record = ok (some hCap') := by
                        rw [current_capture_congr wNext { world with operation_plans := sPl } sb record
                          (by rw [hFPl, hSP.2.2.1])]
                        have hOpEqW : opW = op' := by
                          rw [hOp'] at hOpW; exact Option.some.inj hOpW.symm
                        subst hOpEqW
                        have hKeyEq : key = { sandbox := sb, operation := opW.id } := hKeyW
                        rw [hKeyEq] at hGetPlW hGetPlNew
                        have hPlanEq : plan = plan' :=
                          Option.some.inj (Result.ok_injective (hGetPlW.symm.trans hGetPl'))
                        subst hPlanEq
                        exact current_capture_of_plan _ sb record opW { plan with capture := some hCap' }
                          hOp' hKind' hEp' hGetPlNew hK' hPEp' hPGen'
                      exact ⟨record, storedSnap, hCap, hCap', hGetSb, hGetSn, hLocal,
                        by rw [hFSb, hSP.1], by rw [hFVm, hSP.2.1], by rw [hFUp, hSP.2.2.2.1],
                        by rw [hFSn]; exact hGetSnNew, hObs,
                        observe_bundle_registered hCap hCap' hObs,
                        Or.inl ⟨hPausing, hCurOld, hCurNew⟩, rfl⟩

@[qedup.proof of := HandleWorkerStopVmContract]
theorem handle_worker_stop_vm_contract_proof : HandleWorkerStopVmContract := by
  intro world eff sb ep gen vm dec hCmd h
  unfold worker.handle_worker at h
  have hPRec : worker.pause_stop.record world eff =
      worker.pause_stop.execute world eff >>= fun r => ok (some r) := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rw [hPRec, bind_assoc] at h
  rcases bind_eq_ok h with ⟨rExec, hExec, h⟩
  simp only [bind_tc_ok] at h
  have hRExecOk : rExec = core.result.Result.Ok dec := Result.ok_injective h
  subst hRExecOk
  unfold worker.pause_stop.execute at hExec
  rw [hCmd, command_clone_eq, bind_tc_ok] at hExec
  rcases bind_eq_ok hExec with ⟨_, _, hExec⟩
  rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_err_eq_ok hExec with ⟨_, hExec⟩
  rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_not_err_eq_ok hExec with ⟨_, hExec⟩
  rcases bind_eq_ok hExec with ⟨_, _, hExec⟩
  rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_not_err_eq_ok hExec with ⟨_, hExec⟩
  rcases bind_eq_ok hExec with ⟨oLC, hLC, hExec⟩
  cases oLC with
  | some r =>
    have hrEq : r = core.result.Result.Ok dec := Result.ok_injective hExec
    subst hrEq
    rcases late_capture_record_some_spec world eff dec hLC with ⟨_, _, _, _, _, _, hM⟩
    simp only [hCmd] at hM
  | none =>
    unfold worker.pause_stop.stop_vm at hExec
    rcases bind_eq_ok hExec with ⟨oSb, hGetSb, hExec⟩
    cases oSb with
    | none => simp at hExec
    | some record =>
      rcases bind_eq_ok hExec with ⟨oVm, hGetVm, hExec⟩
      cases oVm with
      | none => simp at hExec
      | some storedVm =>
        by_cases ce : ep != record.epoch
        · simp [ce] at hExec
        · simp only [ce, ↓reduceIte] at hExec
          by_cases cg : gen != storedVm.generation
          · simp [cg] at hExec
          · simp only [cg, ↓reduceIte] at hExec
            rcases bind_eq_ok hExec with ⟨bSsb, hbSsb, hExec⟩; rcases if_err_eq_ok hExec with ⟨hSsbF, hExec⟩
            have hSsb : storedVm.sandbox = sb := by
              by_contra hne
              exact Bool.false_ne_true (hSsbF.symm.trans ((sandboxId_ne_ok_iff storedVm.sandbox sb bSsb hbSsb).mpr hne))
            rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_not_err_eq_ok hExec with ⟨_, hExec⟩
            rcases bind_eq_ok hExec with ⟨bPaus, hbPaus, hExec⟩
            have hPausIff := phase_eq_ok_iff record.phase Phase.Pausing bPaus hbPaus
            cases bPaus with
            | true =>
              have hPausing : record.phase = Phase.Pausing := hPausIff.mp rfl
              simp only [↓reduceIte] at hExec
              rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_err_eq_ok hExec with ⟨_, hExec⟩
              rcases if_err_eq_ok hExec with ⟨hTerm, hExec⟩
              rcases bind_eq_ok hExec with ⟨bFr, hbFr, hExec⟩; rcases if_err_eq_ok hExec with ⟨hFrF, hExec⟩
              have hFrozen : storedVm.status = VmStatus.Frozen := by
                by_contra hne
                exact Bool.false_ne_true (hFrF.symm.trans ((vmStatus_ne_ok_iff storedVm.status VmStatus.Frozen bFr hbFr).mpr hne))
              rcases bind_eq_ok hExec with ⟨_, _, hExec⟩
              rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_err_eq_ok hExec with ⟨_, hExec⟩
              rcases bind_eq_ok hExec with ⟨rPlan, _, hExec⟩
              cases rPlan with
              | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hExec
              | Ok p =>
                cases p with
                | mk _ plan =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hExec
                  rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_err_eq_ok hExec with ⟨_, hExec⟩
                  rcases bind_eq_ok hExec with ⟨oCap, hCurCap, hExec⟩
                  cases oCap with
                  | none => simp [core.option.Option.is_some_and] at hExec
                  | some handoff =>
                    rcases bind_eq_ok hExec with ⟨bStop, hbStop, hExec⟩
                    cases bStop with
                    | false => simp at hExec
                    | true =>
                      simp only [↓reduceIte] at hExec
                      cases hTgt : plan.target_snapshot with
                      | none => simp [hTgt] at hExec
                      | some _ =>
                        simp only [hTgt] at hExec
                        rcases bind_eq_ok hExec with ⟨oSn, _, hExec⟩
                        cases oSn with
                        | none => simp at hExec
                        | some sn =>
                          rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_err_eq_ok hExec with ⟨_, hExec⟩
                          rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_err_eq_ok hExec with ⟨_, hExec⟩
                          by_cases csg : sn.source_generation != record.generation
                          · simp [csg] at hExec
                          · simp only [csg, ↓reduceIte] at hExec
                            rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_err_eq_ok hExec with ⟨_, hExec⟩
                            rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_err_eq_ok hExec with ⟨_, hExec⟩
                            rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_err_eq_ok hExec with ⟨_, hExec⟩
                            rcases if_not_err_eq_ok hExec with ⟨_, hExec⟩
                            simp only [world_clone_eq, bind_tc_ok] at hExec
                            rcases bind_eq_ok hExec with ⟨w1, hPutVm, hRet⟩
                            have hOk := (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm
                            subst hOk
                            have hP := put_vm_preserves_meta world w1 vm _ hPutVm
                            exact ⟨record, storedVm, w1, hGetSb, hGetVm, hSsb,
                              Or.inl ⟨hPausing, hTerm, hFrozen, handoff, hCurCap, hbStop⟩,
                              hPutVm, rfl, hP.1, hP.2.1, hP.2.2, rfl⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hExec
              rcases bind_eq_ok hExec with ⟨bRev, hbRev, hExec⟩; rcases if_not_err_eq_ok hExec with ⟨hbRevT, hExec⟩
              have hRev : record.phase = Phase.Revoking := (phase_eq_ok_iff record.phase Phase.Revoking bRev hbRev).mp hbRevT
              rcases if_not_err_eq_ok hExec with ⟨hTerm, hExec⟩
              rcases bind_eq_ok hExec with ⟨_, _, hExec⟩
              rcases bind_eq_ok hExec with ⟨_, _, hExec⟩; rcases if_err_eq_ok hExec with ⟨_, hExec⟩
              simp only [world_clone_eq, bind_tc_ok] at hExec
              rcases bind_eq_ok hExec with ⟨w1, hPutVm, hRet⟩
              have hOk := (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm
              subst hOk
              have hP := put_vm_preserves_meta world w1 vm _ hPutVm
              exact ⟨record, storedVm, w1, hGetSb, hGetVm, hSsb,
                Or.inr ⟨hRev, hTerm⟩, hPutVm, rfl, hP.1, hP.2.1, hP.2.2, rfl⟩

/-! ## 10. Cleanup (`AbortPrepare`, `CleanupVm`, `CleanupSlot`) -/

@[qedup.proof of := HandleWorkerCleanupContract]
theorem handle_worker_cleanup_contract_proof : HandleWorkerCleanupContract := by
  refine ⟨?_, ?_, ?_⟩
  · intro world eff sb ep gen vm slot dec hCmd h
    unfold worker.handle_worker at h
    have hPNone : worker.pause_stop.record world eff = ok none := by
      simp [worker.pause_stop.record, EffectId.command, hCmd]
    rw [hPNone, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
    rw [hCmd, command_clone_eq, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
    rcases bind_eq_ok h with ⟨bAb, _, h⟩
    cases bAb with
    | true =>
      simp only [↓reduceIte] at h
      rcases record_late_startup_ok_spec world eff dec h with ⟨_, _, _, _, _, _, hM⟩
      simp only [hCmd] at hM
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
      cases oLC with
      | some r =>
        have hrEq : r = core.result.Result.Ok dec := Result.ok_injective h
        subst hrEq
        rcases late_capture_record_some_spec world eff dec hLC with ⟨_, _, _, _, _, _, hM⟩
        simp only [hCmd] at hM
      | none =>
        rcases bind_eq_ok h with ⟨o3, hGetSb, h⟩
        cases o3 with
        | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
        | some record =>
          simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            bind_tc_ok] at h
          rcases bind_eq_ok h with ⟨rPlan, _, h⟩
          cases rPlan with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
          | Ok p =>
            cases p with
            | mk key plan =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
              cases hOp : record.current_operation with
              | none => simp [hOp, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
              | some curOp =>
                simp only [hOp, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                  bind_tc_ok] at h
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                rcases if_not_err_eq_ok h with ⟨_, h⟩
                have hPutPair : ∀ (w1 w2 : World) (np : NetworkPolicy),
                    worker.put_vm world vm {
                      owner := record.owner, sandbox := sb, generation := gen, status := VmStatus.Reclaimed
                    } = ok w1 →
                    worker.put_slot w1 slot {
                      owner := record.owner, sandbox := sb, generation := gen, vm := vm,
                      policy := np, configured := false, active := false, reclaimed := true
                    } = ok w2 →
                    dec = { event := worker.WorkerEvent.AbortPrepare sb vm slot, next := w2 } →
                    ∃ oldRec w1',
                      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb = ok (some oldRec) ∧
                      worker.put_vm world vm {
                        owner := oldRec.owner, sandbox := sb, generation := gen, status := VmStatus.Reclaimed
                      } = ok w1' ∧
                      dec.next.vms = w1'.vms ∧
                      dec.next.sandboxes = world.sandboxes ∧
                      dec.next.operation_plans = world.operation_plans ∧
                      dec.next.controller_up = world.controller_up ∧
                      dec.event = worker.WorkerEvent.AbortPrepare sb vm slot := by
                  intro w1 w2 np hPutVm hPutSl hDecEq
                  subst hDecEq
                  have hVP := put_vm_preserves_meta world w1 vm _ hPutVm
                  have hSP := put_slot_preserves w1 w2 slot _ hPutSl
                  exact ⟨record, w1, hGetSb, hPutVm, hSP.2.1,
                    by rw [hSP.1, hVP.1], by rw [hSP.2.2.1, hVP.2.1], by rw [hSP.2.2.2, hVP.2.2], rfl⟩
                rcases bind_eq_ok h with ⟨b6, _, h⟩
                have hAfterB6 :
                    (if (ep != record.epoch) = true then ok (core.result.Result.Err worker.WorkerReject.PlanMismatch)
                     else if (gen != record.generation) = true then ok (core.result.Result.Err worker.WorkerReject.PlanMismatch)
                     else do
                       let b9 ← core.cmp.PartialEq.ne.trait_default OperationKey.Insts.CoreCmpPartialEqOperationKey plan.key key
                       if b9 = true then ok (core.result.Result.Err worker.WorkerReject.PlanMismatch)
                       else if (plan.epoch != ep) = true then ok (core.result.Result.Err worker.WorkerReject.PlanMismatch)
                       else if (plan.generation != gen) = true then ok (core.result.Result.Err worker.WorkerReject.PlanMismatch)
                       else if plan.sealed = true then do
                         let b10 ← core.cmp.PartialEq.ne.trait_default
                           (core.option.Option.Insts.CoreCmpPartialEqOption VmId.Insts.CoreCmpPartialEqVmId)
                           plan.vm (some vm)
                         if b10 = true then ok (core.result.Result.Err worker.WorkerReject.PlanMismatch)
                         else do
                           let b11 ← core.cmp.PartialEq.ne.trait_default
                             (core.option.Option.Insts.CoreCmpPartialEqOption NetSlotId.Insts.CoreCmpPartialEqNetSlotId)
                             plan.slot (some slot)
                           if b11 = true then ok (core.result.Result.Err worker.WorkerReject.PlanMismatch)
                           else do
                             let b12 ← core.slice.Slice.contains VmId.Insts.CoreCmpPartialEqVmId (alloc.vec.Vec.deref plan.stop_vms) vm
                             if b12 = true then do
                               let b13 ← core.slice.Slice.contains NetSlotId.Insts.CoreCmpPartialEqNetSlotId (alloc.vec.Vec.deref plan.close_slots) slot
                               if b13 = true then do
                                 let o4 ← store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.worker_fences sb
                                 let b14 ← core.cmp.PartialEq.ne.trait_default
                                   (core.option.Option.Insts.CoreCmpPartialEqOption
                                     (core.cmp.PartialEqShared WorkerFence.Insts.CoreCmpPartialEqWorkerFence))
                                   o4 (some { epoch := ep, terminal := true })
                                 if b14 = true then ok (core.result.Result.Err worker.WorkerReject.FenceNotReady)
                                 else do
                                   let b15 ← store.Store.contains_key VmId.Insts.CoreCmpPartialEqVmId world.vms vm
                                   if b15 = true then ok (core.result.Result.Err worker.WorkerReject.ResultAlreadyPresent)
                                   else do
                                     let b16 ← store.Store.contains_key NetSlotId.Insts.CoreCmpPartialEqNetSlotId world.net_slots slot
                                     if b16 = true then ok (core.result.Result.Err worker.WorkerReject.ResultAlreadyPresent)
                                     else do
                                       let b17 ← OperationKind.Insts.CoreCmpPartialEqOperationKind.eq curOp.kind OperationKind.Resume
                                       if b17 = true then do
                                         let b18 ← scheduler.resume_prepare_unresolved world sb plan
                                         if b18 = true then ok (core.result.Result.Err worker.WorkerReject.ResourceBusy)
                                         else do
                                           let next ← World.Insts.CoreCloneClone.clone world
                                           let next1 ← worker.put_vm next vm ({ owner := record.owner, sandbox := sb, generation := gen, status := VmStatus.Reclaimed } : Vm)
                                           let np ← NetworkPolicy.Insts.CoreCloneClone.clone record.policy
                                           let next2 ← worker.put_slot next1 slot ({ owner := record.owner, sandbox := sb, generation := gen, vm := vm, policy := np, configured := false, active := false, reclaimed := true } : NetSlot)
                                           ok (core.result.Result.Ok ({ event := worker.WorkerEvent.AbortPrepare sb vm slot, next := next2 } : worker.WorkerDecision))
                                       else do
                                         let next ← World.Insts.CoreCloneClone.clone world
                                         let next1 ← worker.put_vm next vm ({ owner := record.owner, sandbox := sb, generation := gen, status := VmStatus.Reclaimed } : Vm)
                                         let np ← NetworkPolicy.Insts.CoreCloneClone.clone record.policy
                                         let next2 ← worker.put_slot next1 slot ({ owner := record.owner, sandbox := sb, generation := gen, vm := vm, policy := np, configured := false, active := false, reclaimed := true } : NetSlot)
                                         ok (core.result.Result.Ok ({ event := worker.WorkerEvent.AbortPrepare sb vm slot, next := next2 } : worker.WorkerDecision))
                               else ok (core.result.Result.Err worker.WorkerReject.PlanMismatch)
                             else ok (core.result.Result.Err worker.WorkerReject.PlanMismatch)
                       else ok (core.result.Result.Err worker.WorkerReject.PlanMismatch)) =
                      ok (core.result.Result.Ok dec) →
                    ∃ oldRec w1',
                      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb = ok (some oldRec) ∧
                      worker.put_vm world vm {
                        owner := oldRec.owner, sandbox := sb, generation := gen, status := VmStatus.Reclaimed
                      } = ok w1' ∧
                      dec.next.vms = w1'.vms ∧
                      dec.next.sandboxes = world.sandboxes ∧
                      dec.next.operation_plans = world.operation_plans ∧
                      dec.next.controller_up = world.controller_up ∧
                      dec.event = worker.WorkerEvent.AbortPrepare sb vm slot := by
                  intro hA
                  by_cases ce : ep != record.epoch
                  · simp [ce] at hA
                  · simp only [ce, ↓reduceIte] at hA
                    by_cases cg : gen != record.generation
                    · simp [cg] at hA
                    · simp only [cg, ↓reduceIte] at hA
                      rcases bind_eq_ok hA with ⟨_, _, hA⟩; rcases if_err_eq_ok hA with ⟨_, hA⟩
                      by_cases cp1 : plan.epoch != ep
                      · simp [cp1] at hA
                      · simp only [cp1, ↓reduceIte] at hA
                        by_cases cp2 : plan.generation != gen
                        · simp [cp2] at hA
                        · simp only [cp2, ↓reduceIte] at hA
                          rcases if_not_err_eq_ok hA with ⟨_, hA⟩
                          rcases bind_eq_ok hA with ⟨_, _, hA⟩; rcases if_err_eq_ok hA with ⟨_, hA⟩
                          rcases bind_eq_ok hA with ⟨_, _, hA⟩; rcases if_err_eq_ok hA with ⟨_, hA⟩
                          rcases bind_eq_ok hA with ⟨_, _, hA⟩; rcases if_not_err_eq_ok hA with ⟨_, hA⟩
                          rcases bind_eq_ok hA with ⟨_, _, hA⟩; rcases if_not_err_eq_ok hA with ⟨_, hA⟩
                          rcases bind_eq_ok hA with ⟨_, _, hA⟩
                          rcases bind_eq_ok hA with ⟨_, _, hA⟩; rcases if_err_eq_ok hA with ⟨_, hA⟩
                          rcases bind_eq_ok hA with ⟨_, _, hA⟩; rcases if_err_eq_ok hA with ⟨_, hA⟩
                          rcases bind_eq_ok hA with ⟨_, _, hA⟩; rcases if_err_eq_ok hA with ⟨_, hA⟩
                          rcases bind_eq_ok hA with ⟨b17, _, hA⟩
                          cases b17 with
                          | true =>
                            simp only [↓reduceIte] at hA
                            rcases bind_eq_ok hA with ⟨_, _, hA⟩; rcases if_err_eq_ok hA with ⟨_, hA⟩
                            simp only [world_clone_eq, bind_tc_ok] at hA
                            rcases bind_eq_ok hA with ⟨w1, hPutVm, hA⟩
                            rcases bind_eq_ok hA with ⟨np, _, hA⟩
                            rcases bind_eq_ok hA with ⟨w2, hPutSl, hRet⟩
                            have hOk := (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm
                            exact hPutPair w1 w2 np hPutVm hPutSl hOk
                          | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte, world_clone_eq, bind_tc_ok] at hA
                            rcases bind_eq_ok hA with ⟨w1, hPutVm, hA⟩
                            rcases bind_eq_ok hA with ⟨np, _, hA⟩
                            rcases bind_eq_ok hA with ⟨w2, hPutSl, hRet⟩
                            have hOk := (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm
                            exact hPutPair w1 w2 np hPutVm hPutSl hOk
                cases b6 with
                | true =>
                  simp only [↓reduceIte] at h
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                  exact hAfterB6 h
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                  exact hAfterB6 h
  · intro world eff sb gen vm dec hCmd h
    unfold worker.handle_worker at h
    have hPNone : worker.pause_stop.record world eff = ok none := by
      simp [worker.pause_stop.record, EffectId.command, hCmd]
    rw [hPNone, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
    rw [hCmd, command_clone_eq, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
    rcases bind_eq_ok h with ⟨bAb, _, h⟩
    cases bAb with
    | true =>
      simp only [↓reduceIte] at h
      rcases record_late_startup_ok_spec world eff dec h with ⟨_, _, _, _, _, _, hM⟩
      simp only [hCmd] at hM
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
      cases oLC with
      | some r =>
        have hrEq : r = core.result.Result.Ok dec := Result.ok_injective h
        subst hrEq
        rcases late_capture_record_some_spec world eff dec hLC with ⟨_, _, _, _, _, _, hM⟩
        simp only [hCmd] at hM
      | none =>
        rcases bind_eq_ok h with ⟨o3, hGetVm, h⟩
        cases o3 with
        | none => simp at h
        | some stored =>
          rcases bind_eq_ok h with ⟨bSsb, hbSsb, h⟩; rcases if_err_eq_ok h with ⟨hSsbF, h⟩
          have hSsb : stored.sandbox = sb := by
            by_contra hne
            exact Bool.false_ne_true (hSsbF.symm.trans ((sandboxId_ne_ok_iff stored.sandbox sb bSsb hbSsb).mpr hne))
          by_cases cg : stored.generation != gen
          · simp [cg] at h
          · simp only [cg, ↓reduceIte] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨oSb, _, h⟩
            have hTail :
                ∃ w1,
                  worker.put_vm world vm { stored with status := VmStatus.Reclaimed } = ok w1 ∧
                  dec = { event := worker.WorkerEvent.CleanupVm sb gen vm, next := w1 } := by
              cases oSb with
              | none =>
                rw [world_clone_eq, bind_tc_ok] at h
                rcases bind_eq_ok h with ⟨w1, hPutVm, hRet⟩
                exact ⟨w1, hPutVm, (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm⟩
              | some _ =>
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                rw [world_clone_eq, bind_tc_ok] at h
                rcases bind_eq_ok h with ⟨w1, hPutVm, hRet⟩
                exact ⟨w1, hPutVm, (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm⟩
            rcases hTail with ⟨w1, hPutVm, hDecEq⟩
            subst hDecEq
            have hP := put_vm_preserves_meta world w1 vm _ hPutVm
            exact ⟨stored, w1, hGetVm, hSsb, hPutVm, rfl, hP.1, hP.2.1, hP.2.2, rfl⟩
  · intro world eff sb gen slot dec hCmd h
    unfold worker.handle_worker at h
    have hPNone : worker.pause_stop.record world eff = ok none := by
      simp [worker.pause_stop.record, EffectId.command, hCmd]
    rw [hPNone, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
    rw [hCmd, command_clone_eq, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
    rcases bind_eq_ok h with ⟨bAb, _, h⟩
    cases bAb with
    | true =>
      simp only [↓reduceIte] at h
      rcases record_late_startup_ok_spec world eff dec h with ⟨_, _, _, _, _, _, hM⟩
      simp only [hCmd] at hM
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
      cases oLC with
      | some r =>
        have hrEq : r = core.result.Result.Ok dec := Result.ok_injective h
        subst hrEq
        rcases late_capture_record_some_spec world eff dec hLC with ⟨_, _, _, _, _, _, hM⟩
        simp only [hCmd] at hM
      | none =>
        rcases bind_eq_ok h with ⟨o3, _, h⟩
        cases o3 with
        | none => simp at h
        | some stored =>
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          by_cases cg : stored.generation != gen
          · simp [cg] at h
          · simp only [cg, ↓reduceIte] at h
            rcases if_err_eq_ok h with ⟨_, h⟩
            rcases if_err_eq_ok h with ⟨_, h⟩
            rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨oSb, _, h⟩
            have hTail :
                ∃ w1,
                  worker.put_slot world slot { stored with active := false, reclaimed := true } = ok w1 ∧
                  dec = { event := worker.WorkerEvent.CleanupSlot sb gen slot, next := w1 } := by
              cases oSb with
              | none =>
                simp only [world_clone_eq, net_slot_clone_eq, bind_tc_ok] at h
                rcases bind_eq_ok h with ⟨w1, hPutSl, hRet⟩
                exact ⟨w1, hPutSl, (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm⟩
              | some _ =>
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                simp only [world_clone_eq, net_slot_clone_eq, bind_tc_ok] at h
                rcases bind_eq_ok h with ⟨w1, hPutSl, hRet⟩
                exact ⟨w1, hPutSl, (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm⟩
            rcases hTail with ⟨w1, hPutSl, hDecEq⟩
            subst hDecEq
            have hP := put_slot_preserves world w1 slot _ hPutSl
            exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, rfl⟩

end Proofs.Units.ControllerCore.CoreSteps
