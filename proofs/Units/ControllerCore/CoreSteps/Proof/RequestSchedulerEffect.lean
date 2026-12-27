import Qedup
import Proofs.Units.ControllerCore.CoreSteps.Contract
import Proofs.Units.ControllerCore.CoreSteps.StoreLemmas

/-!
# Proofs for `request::handle`, `scheduler::handle_scheduler`, and `effect::handle_effect`

Provides `@[qedup.proof]` witnesses for:
- `HandleRequestPauseContract`
- `HandleRequestResumeContract`
- `HandleRequestKillContract`
- `HandleRequestCompensateContract`
- `HandleSchedulerPreservesSandboxAndVms`
- `HandleEffectPreservesSandboxAndVms`
-/

namespace Proofs.Units.ControllerCore.CoreSteps

open Aeneas Aeneas.Std Result
open Extracted.SandboxControllerCore
open Extracted.SandboxControllerCore.ids
open Extracted.SandboxControllerCore.model

/-! ## Helper lemmas for `request::handle` -/

private theorem revoke_capture_eligibility_loop_preserves
    (sb : SandboxId) :
    ∀ (fuel : Nat) (iter : core.slice.iter.Iter (OperationKey × OperationPlan))
      (next out : World),
      iter.slice.val.length - iter.i ≤ fuel →
      transition.revoke_capture_eligibility_loop iter next sb = ok out →
      out.sandboxes = next.sandboxes ∧
      out.vms = next.vms ∧
      out.controller_up = next.controller_up := by
  intro fuel
  induction fuel with
  | zero =>
    intro iter next out hFuel hLoop
    unfold transition.revoke_capture_eligibility_loop loop at hLoop
    dsimp only at hLoop
    rcases bind_eq_ok hLoop with ⟨r, hr, hNext⟩
    unfold transition.revoke_capture_eligibility_loop.body at hr
    rcases bind_eq_ok hr with ⟨⟨o, iter1⟩, hIt, hr⟩
    cases o with
    | none =>
      have hrEq : r = ControlFlow.done next := (Result.ok_injective hr).symm
      subst hrEq
      have hOut := Result.ok_injective hNext
      rw [← hOut]; exact ⟨rfl, rfl, rfl⟩
    | some _ =>
      have hLen : iter.slice.val.length ≤ iter.i := by omega
      unfold core.slice.iter.IteratorSliceIter.next at hIt
      have hNotLt : ¬ iter.i < iter.slice.len := by
        change ¬ iter.i < iter.slice.val.length
        omega
      simp only [hNotLt, ↓reduceDIte] at hIt
      cases Result.ok_injective hIt
  | succ n ih =>
    intro iter next out hFuel hLoop
    unfold transition.revoke_capture_eligibility_loop loop at hLoop
    dsimp only at hLoop
    rcases bind_eq_ok hLoop with ⟨r, hr, hNext⟩
    unfold transition.revoke_capture_eligibility_loop.body at hr
    rcases bind_eq_ok hr with ⟨⟨o, iter1⟩, hIt, hr⟩
    cases o with
    | none =>
      have hrEq : r = ControlFlow.done next := (Result.ok_injective hr).symm
      subst hrEq
      have hOut := Result.ok_injective hNext
      rw [← hOut]; exact ⟨rfl, rfl, rfl⟩
    | some pair =>
      have hLt : iter.i < iter.slice.len := by
        unfold core.slice.iter.IteratorSliceIter.next at hIt
        by_contra hGe
        simp only [hGe, ↓reduceDIte] at hIt
        cases Result.ok_injective hIt
      have hIter1 : iter1.slice = iter.slice ∧ iter1.i = iter.i + 1 := by
        unfold core.slice.iter.IteratorSliceIter.next at hIt
        simp only [hLt, ↓reduceDIte] at hIt
        have hEq := (Result.ok_injective hIt).symm
        have hI := congrArg Prod.snd hEq
        dsimp only at hI
        rw [hI]; exact ⟨rfl, rfl⟩
      have hFuel' : iter1.slice.val.length - iter1.i ≤ n := by
        rw [hIter1.1, hIter1.2]
        change iter.i < iter.slice.val.length at hLt
        omega
      rcases bind_eq_ok hr with ⟨b1, _, hr⟩
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        have hrEq : r = ControlFlow.cont (iter1, next) := (Result.ok_injective hr).symm
        subst hrEq
        exact ih iter1 next out hFuel' hNext
      | true =>
        simp only [↓reduceIte] at hr
        cases hCap : pair.2.capture with
        | some _ =>
          simp only [hCap, core.option.Option.is_some] at hr
          rcases bind_eq_ok hr with ⟨_, _, hr⟩
          rcases bind_eq_ok hr with ⟨_, _, hr⟩
          rcases bind_eq_ok hr with ⟨sPl, _, hr⟩
          have hrEq : r = ControlFlow.cont (iter1, { next with operation_plans := sPl }) :=
            (Result.ok_injective hr).symm
          subst hrEq
          exact ih iter1 { next with operation_plans := sPl } out hFuel' hNext
        | none =>
          simp only [hCap, core.option.Option.is_some] at hr
          have hrEq : r = ControlFlow.cont (iter1, next) := (Result.ok_injective hr).symm
          subst hrEq
          exact ih iter1 next out hFuel' hNext

private theorem revoke_capture_eligibility_preserves (world next out : World) (sb : SandboxId)
    (h : transition.revoke_capture_eligibility world next sb = ok out) :
    out.sandboxes = next.sandboxes ∧
    out.vms = next.vms ∧
    out.controller_up = next.controller_up := by
  unfold transition.revoke_capture_eligibility at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨iter, _, h⟩
  exact revoke_capture_eligibility_loop_preserves sb (iter.slice.val.length - iter.i)
    iter next out (Nat.le_refl _) h

private theorem supersede_current_operation_preserves (world out : World)
    (sb : SandboxId) (cur : Option Operation)
    (h : transition.supersede_current_operation world sb cur = ok out) :
    out.sandboxes = world.sandboxes ∧
    out.vms = world.vms ∧
    out.operation_plans = world.operation_plans ∧
    out.controller_up = world.controller_up := by
  unfold transition.supersede_current_operation at h
  cases cur with
  | none =>
    have hEq := Result.ok_injective h
    rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
  | some op =>
    cases hSt : op.status with
    | Pending | OutcomeUnknown =>
      simp only [hSt] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨oLed, _, h⟩
      cases oLed with
      | none =>
        have hEq := Result.ok_injective h
        rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
      | some ledger =>
        rcases bind_eq_ok h with ⟨b, _, h⟩
        cases b with
        | true =>
          simp only [↓reduceIte] at h
          have hEq := Result.ok_injective h
          rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hRes : ledger.result with
          | some _ =>
            simp only [hRes, core.option.Option.is_some] at h
            have hEq := Result.ok_injective h
            rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
          | none =>
            simp only [hRes, core.option.Option.is_some] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            have hEq := Result.ok_injective h
            rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
    | Compensating fk =>
      simp only [hSt] at h
      rcases bind_eq_ok h with ⟨b, _, h⟩
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hEq := Result.ok_injective h
        rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
      | true =>
        simp only [↓reduceIte] at h
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨oLed, _, h⟩
        cases oLed with
        | none =>
          have hEq := Result.ok_injective h
          rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
        | some ledger =>
          rcases bind_eq_ok h with ⟨b1, _, h⟩
          cases b1 with
          | true =>
            simp only [↓reduceIte] at h
            have hEq := Result.ok_injective h
            rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases hRes : ledger.result with
            | some _ =>
              simp only [hRes, core.option.Option.is_some] at h
              have hEq := Result.ok_injective h
              rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
            | none =>
              simp only [hRes, core.option.Option.is_some] at h
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              have hEq := Result.ok_injective h
              rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
    | Succeeded | Failed _ =>
      simp only [hSt] at h
      have hEq := Result.ok_injective h
      rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem store_new_operation_spec (world next : World)
    (sb : SandboxId) (op : Operation) (inp : OperationInput)
    (h : transition.store_new_operation world sb op inp = ok next) :
    ∃ plan,
      transition.initial_operation_plan world sb op inp = ok plan ∧
      store.Store.put OperationKey.Insts.CoreCmpPartialEqOperationKey
        world.operation_plans { sandbox := sb, operation := op.id } plan = ok next.operation_plans ∧
      next.sandboxes = world.sandboxes ∧
      next.vms = world.vms ∧
      next.controller_up = world.controller_up := by
  unfold transition.store_new_operation at h
  simp only [transition.operation_key, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨plan, hInit, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨sPl, hPutPl, hRet⟩
  have hEq := Result.ok_injective hRet
  rw [← hEq]
  exact ⟨plan, hInit, hPutPl, rfl, rfl, rfl⟩

private theorem initial_plan_pause_spec (world : World) (sb : SandboxId)
    (op : Operation) (gen : Std.U64) (plan : OperationPlan) (hAcc : capture.CaptureHandoff)
    (hKind : op.kind = OperationKind.Pause)
    (hAccEq : capture.CaptureHandoff.accepted = ok hAcc)
    (h : transition.initial_operation_plan world sb op (OperationInput.Pause gen) = ok plan) :
    plan.key = { sandbox := sb, operation := op.id } ∧
    plan.epoch = op.epoch ∧
    plan.generation = gen ∧
    plan.capture = some hAcc := by
  unfold transition.initial_operation_plan at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  simp only [transition.operation_key, hKind,
    OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
    OperationKind.read_discriminant, hAccEq, bind_tc_ok] at h
  simp only [decide_true, ↓reduceIte, bind_tc_ok] at h
  have hEq := Result.ok_injective h
  rw [← hEq]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem u64_add_one_val (x y : Std.U64) (hNotMax : x ≠ core.num.U64.MAX)
    (hAdd : x + 1#u64 = ok y) :
    y.val = x.val + 1 := by
  have hBound : x.val + (1#u64).val ≤ UScalar.max UScalarTy.U64 := by
    have hMaxEq : core.num.U64.MAX.val = 2 ^ UScalarTy.U64.numBits - 1 := by
      unfold core.num.U64.MAX U64.rMax
      rfl
    have hNeVal : x.val ≠ 2 ^ UScalarTy.U64.numBits - 1 := fun he =>
      hNotMax (UScalar.eq_of_val_eq (by rw [he, hMaxEq]))
    have hLtPow : x.val < 2 ^ UScalarTy.U64.numBits := x.hBounds
    have hOne : (1#u64).val = 1 := by simp
    simp only [UScalar.max]
    omega
  rcases wp_spec_exists (UScalar.add_spec (x := x) (y := 1#u64) hBound) with ⟨y', hy', hyVal⟩
  have hSame : y = y' := Result.ok_injective (hAdd.symm.trans hy')
  rw [hSame]
  simpa using hyVal

private theorem capture_ordinary_failure_spec (h h' : capture.CaptureHandoff)
    (hOrd : capture.CaptureHandoff.ordinary_failure h = ok h') :
    (h.commit ≠ capture.CaptureCommit.Registered →
      h'.eligibility = capture.RestoreEligibility.Revoked ∧
      capture.CaptureHandoff.may_stop_original h' = ok false) ∧
    (h.commit = capture.CaptureCommit.Registered → h' = h) := by
  unfold capture.CaptureHandoff.ordinary_failure at hOrd
  constructor
  · intro hNe
    have hNeTrue :
        core.cmp.PartialEq.ne.trait_default
          capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit
          h.commit capture.CaptureCommit.Registered = ok true := by
      cases hc : h.commit <;>
        simp [hc, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
          capture.CaptureCommit.read_discriminant] at hNe ⊢
    simp only [hNeTrue, bind_tc_ok, ↓reduceIte] at hOrd
    have hEq := Result.ok_injective hOrd
    rw [← hEq]
    refine ⟨rfl, ?_⟩
    unfold capture.CaptureHandoff.may_stop_original
    cases hc : h.commit <;>
      simp [hc, capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
        capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq,
        capture.CaptureCommit.read_discriminant,
        capture.RestoreEligibility.read_discriminant] at hNe ⊢
  · intro hEqReg
    rw [hEqReg] at hOrd
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
      capture.CaptureCommit.read_discriminant] at hOrd
    exact hOrd.symm

/-! ## 1. `request::handle` proofs -/

@[qedup.proof of := HandleRequestPauseContract]
theorem handle_request_pause_contract_proof : HandleRequestPauseContract := by
  refine ⟨?_, ?_⟩
  · intro world req hDown
    unfold request.handle request.handle_pause
    simp [hDown]
  · intro world req dec h
    unfold request.handle request.handle_pause at h
    cases hUp : world.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oSb, hGetSb, h⟩
      cases oSb with
      | none => simp at h
      | some oldRec =>
        rcases bind_eq_ok h with ⟨bPh, hbPh, h⟩
        rcases if_err_eq_ok h with ⟨hPhF, h⟩
        have hPhase : oldRec.phase = Phase.Running := by
          by_contra hne
          have := (phase_ne_ok_iff oldRec.phase Phase.Running bPh hbPh).mpr hne
          rw [this] at hPhF; cases hPhF
        rcases if_err_eq_ok h with ⟨hTerm, h⟩
        cases hVm : oldRec.current_vm with
        | none => simp [hVm] at h
        | some vm =>
          simp only [hVm] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_not_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          by_cases hMax : oldRec.epoch = core.num.U64.MAX
          · simp [hMax] at h
          · simp only [hMax, ↓reduceIte] at h
            rcases bind_eq_ok h with ⟨epoch, hAddEp, h⟩
            have hEpVal : epoch.val = oldRec.epoch.val + 1 := u64_add_one_val oldRec.epoch epoch hMax hAddEp
            rcases bind_eq_ok h with ⟨wNext, hBegin, hRet⟩
            have hOkDec : dec = {
              event := Event.AcceptPause req.actor req.sandbox req.operation,
              next := wNext
            } := core.result.Result.Ok.inj (Result.ok_injective hRet).symm
            subst hOkDec
            unfold transition.begin_pause at hBegin
            rw [world_clone_eq, sandbox_record_clone_eq, bind_tc_ok] at hBegin
            simp only [bind_tc_ok] at hBegin
            rcases bind_eq_ok hBegin with ⟨sSb, hPutSb, hBegin⟩
            rcases bind_eq_ok hBegin with ⟨w1, hStoreOp, hBegin⟩
            rcases bind_eq_ok hBegin with ⟨w2, hEnq1, hEnq2⟩
            have hE2P := enqueue_preserves w2 wNext _ hEnq2
            have hE1P := enqueue_preserves w1 w2 _ hEnq1
            rcases store_new_operation_spec _ w1 _ _ _ hStoreOp with
              ⟨plan, hInitPl, hPutPl, hW1Sb, hW1Vm, hW1Up⟩
            have hAccEq : ∃ hAcc, capture.CaptureHandoff.accepted = ok hAcc := ⟨_, rfl⟩
            rcases hAccEq with ⟨hAcc, hAccOk⟩
            rcases initial_plan_pause_spec _ req.sandbox _ oldRec.generation plan hAcc rfl hAccOk hInitPl with
              ⟨hPKey, hPEp, hPGen, hPCap⟩
            have hNextSb : wNext.sandboxes = sSb := by rw [hE2P.1, hE1P.1, hW1Sb]
            have hNextVm : wNext.vms = world.vms := by rw [hE2P.2.1, hE1P.2.1, hW1Vm]
            have hNextUp : wNext.controller_up = true := by
              rw [hE2P.2.2.2.2.2.2.2, hE1P.2.2.2.2.2.2.2, hW1Up, hUp]
            have hNextPl : wNext.operation_plans = w1.operation_plans := by
              rw [hE2P.2.2.2.2.1, hE1P.2.2.2.2.1]
            let updated : SandboxRecord := {
              oldRec with
              phase := Phase.Pausing,
              epoch := epoch,
              desired := Authority.Closed,
              current_operation := some {
                id := req.operation,
                epoch := epoch,
                kind := OperationKind.Pause,
                status := OperationStatus.Pending
              }
            }
            have hCurCap : transition.current_capture wNext req.sandbox updated = ok (some hAcc) := by
              rw [current_capture_congr wNext w1 _ _ hNextPl]
              have hGetPl := store_get_put_same OperationKey.Insts.CoreCmpPartialEqOperationKey
                operationKey_lawful_eq world.operation_plans w1.operation_plans
                { sandbox := req.sandbox, operation := req.operation } plan hPutPl
              have h := current_capture_of_plan w1 req.sandbox updated
                { id := req.operation, epoch := epoch, kind := OperationKind.Pause, status := OperationStatus.Pending }
                plan rfl rfl rfl hGetPl hPKey hPEp hPGen
              simpa [hPCap] using h
            exact ⟨oldRec, updated, hAcc, rfl, hGetSb, hPhase, hTerm, hNextVm, hNextUp,
              by rw [hNextSb]; exact hPutSb, rfl, hTerm, rfl, rfl, rfl, hEpVal, hAccOk, hCurCap, rfl⟩

@[qedup.proof of := HandleRequestResumeContract]
theorem handle_request_resume_contract_proof : HandleRequestResumeContract := by
  refine ⟨?_, ?_⟩
  · intro world req hDown
    unfold request.handle request.handle_resume
    simp [hDown]
  · intro world req dec h
    unfold request.handle request.handle_resume at h
    cases hUp : world.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oSb, hGetSb, h⟩
      cases oSb with
      | none => simp at h
      | some oldRec =>
        rcases bind_eq_ok h with ⟨bPh, hbPh, h⟩
        rcases if_err_eq_ok h with ⟨hPhF, h⟩
        have hPhase : oldRec.phase = Phase.Paused := by
          by_contra hne
          have := (phase_ne_ok_iff oldRec.phase Phase.Paused bPh hbPh).mpr hne
          rw [this] at hPhF; cases hPhF
        rcases if_err_eq_ok h with ⟨hTerm, h⟩
        cases hDs : oldRec.durable_snapshot with
        | none => simp [hDs] at h
        | some src =>
          simp only [hDs] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_not_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_not_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          by_cases hEpMax : oldRec.epoch = core.num.U64.MAX
          · simp [hEpMax] at h
          · simp only [hEpMax, ↓reduceIte] at h
            by_cases hGenMax : oldRec.generation = core.num.U64.MAX
            · simp [hGenMax] at h
            · simp only [hGenMax, ↓reduceIte] at h
              rcases bind_eq_ok h with ⟨epoch, _, h⟩
              rcases bind_eq_ok h with ⟨gen, hAddGen, h⟩
              have hGenVal : gen.val = oldRec.generation.val + 1 :=
                u64_add_one_val oldRec.generation gen hGenMax hAddGen
              rcases bind_eq_ok h with ⟨wNext, hBegin, hRet⟩
              have hOkDec : dec = {
                event := Event.AcceptResume req.actor req.sandbox req.operation,
                next := wNext
              } := core.result.Result.Ok.inj (Result.ok_injective hRet).symm
              subst hOkDec
              unfold transition.begin_resume at hBegin
              rw [world_clone_eq, sandbox_record_clone_eq, bind_tc_ok] at hBegin
              simp only [bind_tc_ok] at hBegin
              rcases bind_eq_ok hBegin with ⟨sSb, hPutSb, hBegin⟩
              rcases bind_eq_ok hBegin with ⟨w1, hStoreOp, hEnq⟩
              have hEP := enqueue_preserves w1 wNext _ hEnq
              rcases store_new_operation_spec _ w1 _ _ _ hStoreOp with
                ⟨_, _, _, hW1Sb, hW1Vm, hW1Up⟩
              let updated : SandboxRecord := {
                oldRec with
                phase := Phase.Starting,
                epoch := epoch,
                generation := gen,
                current_vm := none,
                restore_from := some src,
                net_slot := none,
                desired := Authority.Closed,
                effective := Authority.Closed,
                current_operation := some {
                  id := req.operation,
                  epoch := epoch,
                  kind := OperationKind.Resume,
                  status := OperationStatus.Pending
                }
              }
              have hCurNone : transition.current_capture wNext req.sandbox updated = ok none :=
                current_capture_none_of_kind_ne_pause wNext req.sandbox updated _ rfl (by simp)
              exact ⟨oldRec, src, updated, rfl, hGetSb, hPhase, hTerm, hDs,
                by rw [hEP.2.1, hW1Vm],
                by rw [hEP.2.2.2.2.2.2.2, hW1Up, hUp],
                by rw [hEP.1, hW1Sb]; exact hPutSb,
                rfl, hTerm, rfl, rfl, hDs, rfl, rfl, rfl, hGenVal, hCurNone, rfl⟩

@[qedup.proof of := HandleRequestKillContract]
theorem handle_request_kill_contract_proof : HandleRequestKillContract := by
  refine ⟨?_, ?_, ?_⟩
  · intro world req hDown
    unfold request.handle request.handle_kill
    simp [hDown]
  · intro world req oldRec hUp hGetSb hTermOrDest
    unfold request.handle request.handle_kill
    simp only [hUp, ↓reduceIte, hGetSb, bind_tc_ok]
    rcases hTermOrDest with hDest | hTerm
    · simp [hDest, Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant]
    · by_cases hDest : oldRec.phase = Phase.Destroyed
      · simp [hDest, Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant]
      · cases hPh : oldRec.phase <;>
          simp [hPh, hTerm, Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant] at hDest ⊢
  · intro world req dec h
    unfold request.handle request.handle_kill at h
    cases hUp : world.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oSb, hGetSb, h⟩
      cases oSb with
      | none => simp at h
      | some oldRec =>
        rcases bind_eq_ok h with ⟨bDest, hbDest, h⟩
        rcases if_err_eq_ok h with ⟨hDestF, h⟩
        have hNotDest : oldRec.phase ≠ Phase.Destroyed := by
          intro hEq
          have : bDest = true := by
            simp only [Phase.Insts.CoreCmpPartialEqPhase.eq, hEq, Phase.read_discriminant] at hbDest
            exact (Result.ok_injective hbDest).symm
          rw [this] at hDestF; cases hDestF
        rcases if_err_eq_ok h with ⟨hTerm, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases if_not_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases if_not_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases if_err_eq_ok h with ⟨_, h⟩
        by_cases hEpMax : oldRec.epoch = core.num.U64.MAX
        · simp [hEpMax] at h
        · simp only [hEpMax, ↓reduceIte] at h
          rcases bind_eq_ok h with ⟨epoch, _, h⟩
          rcases bind_eq_ok h with ⟨wNext, hBegin, hRet⟩
          have hOkDec : dec = {
            event := Event.AcceptKill req.actor req.sandbox req.operation,
            next := wNext
          } := core.result.Result.Ok.inj (Result.ok_injective hRet).symm
          subst hOkDec
          unfold transition.begin_kill at hBegin
          rw [world_clone_eq, bind_tc_ok] at hBegin
          rcases bind_eq_ok hBegin with ⟨w1, hRev, hBegin⟩
          rcases bind_eq_ok hBegin with ⟨w2, hSup, hBegin⟩
          rw [sandbox_record_clone_eq, bind_tc_ok] at hBegin
          rcases bind_eq_ok hBegin with ⟨eff, _, hBegin⟩
          rcases bind_eq_ok hBegin with ⟨sSb, hPutSb, hBegin⟩
          rcases bind_eq_ok hBegin with ⟨w3, hStoreOp, hEnq⟩
          have hEP := enqueue_preserves w3 wNext _ hEnq
          rcases store_new_operation_spec _ w3 _ _ _ hStoreOp with
            ⟨_, _, _, hW3Sb, hW3Vm, hW3Up⟩
          have hSupP := supersede_current_operation_preserves w1 w2 req.sandbox _ hSup
          have hRevP := revoke_capture_eligibility_preserves world world w1 req.sandbox hRev
          let updated : SandboxRecord := {
            oldRec with
            phase := Phase.Revoking,
            terminal := true,
            epoch := epoch,
            desired := Authority.Closed,
            effective := eff,
            current_operation := some {
              id := req.operation,
              epoch := epoch,
              kind := OperationKind.Kill,
              status := OperationStatus.Pending
            }
          }
          have hCurNone : transition.current_capture wNext req.sandbox updated = ok none :=
            current_capture_none_of_kind_ne_pause wNext req.sandbox updated _ rfl (by simp)
          exact ⟨oldRec, updated, rfl, hGetSb, hNotDest, hTerm,
            by rw [hEP.2.1, hW3Vm, hSupP.2.1, hRevP.2.1],
            by rw [hEP.2.2.2.2.2.2.2, hW3Up, hSupP.2.2.2, hRevP.2.2, hUp],
            by rw [hEP.1, hW3Sb]; dsimp only; rw [hSupP.1, hRevP.1] at hPutSb; exact hPutSb,
            rfl, rfl, rfl, rfl, hCurNone, rfl⟩

private theorem bind_pair_ite_ok {α β E : Type}
    (m : Result (α × Bool)) (t : α → Result (core.result.Result β E))
    (err : E) (dec : β)
    (h : (do
      let (p, b) ← m
      if b = true then t p else ok (core.result.Result.Err err)) =
      ok (core.result.Result.Ok dec)) :
    ∃ p, m = ok (p, true) ∧ t p = ok (core.result.Result.Ok dec) := by
  rcases bind_eq_ok h with ⟨⟨p, b⟩, hm, hf⟩
  cases b
  · simp at hf
  · exact ⟨p, hm, hf⟩

private theorem bind_triple_ite_ok {α β γ E : Type}
    (m : Result (α × β × Bool)) (t : α → β → Result (core.result.Result γ E))
    (err : E) (dec : γ)
    (h : (do
      let (a, b, c) ← m
      if c = true then t a b else ok (core.result.Result.Err err)) =
      ok (core.result.Result.Ok dec)) :
    ∃ a b, m = ok (a, b, true) ∧ t a b = ok (core.result.Result.Ok dec) := by
  rcases bind_eq_ok h with ⟨⟨a, b, c⟩, hm, hf⟩
  cases c
  · simp at hf
  · exact ⟨a, b, hm, hf⟩

@[qedup.proof of := HandleRequestCompensateContract]
theorem handle_request_compensate_contract_proof : HandleRequestCompensateContract := by
  refine ⟨?_, ?_⟩
  · intro world req hDown
    unfold request.handle request.handle_compensation
    simp [hDown]
  · intro world req dec h
    unfold request.handle request.handle_compensation at h
    cases hUp : world.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oSb, hGetSb, h⟩
      cases oSb with
      | none => simp at h
      | some oldRec =>
        rcases bind_pair_ite_ok _ _ request.Reject.WrongPhase dec h with ⟨p, hPhRaw, h⟩
        have hpEq : p = oldRec.phase := by
          cases hPh : oldRec.phase <;> simp [hPh] at hPhRaw <;> rcases hPhRaw with ⟨rfl, _⟩ <;> rfl
        subst hpEq
        rcases if_err_eq_ok h with ⟨hTerm, h⟩
        cases hOp : oldRec.current_operation with
        | none => simp [hOp] at h
        | some op =>
          simp only [hOp] at h
          rcases bind_triple_ite_ok _ _ request.Reject.OperationNotCompensable dec h with
            ⟨ok1, ok2, hKRaw, h⟩
          have hOkEq : ok1 = op.kind ∧ ok2 = op.kind := by
            cases hK : op.kind <;> simp [hK] at hKRaw <;> rcases hKRaw with ⟨rfl, rfl, _⟩ <;> exact ⟨rfl, rfl⟩
          rcases hOkEq with ⟨rfl, rfl⟩
          rcases bind_triple_ite_ok _ _ request.Reject.OperationAlreadyFinal dec h with
            ⟨os, os1, hSRaw, h⟩
          have hOsEq : os = op.status ∧ os1 = op.status := by
            cases hS : op.status <;> simp [hS] at hSRaw <;> rcases hSRaw with ⟨rfl, rfl, _⟩ <;> exact ⟨rfl, rfl⟩
          rcases hOsEq with ⟨rfl, rfl⟩
          have hOpSelf : { op with kind := op.kind, status := op.status } = op := by
            cases op; rfl
          have hRecSelf : { oldRec with phase := oldRec.phase, current_operation := some { op with kind := op.kind, status := op.status } } = oldRec := by
            rw [hOpSelf, ← hOp]
          simp only [hRecSelf] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨oLed, _, h⟩
          cases oLed with
          | none => simp at h
          | some _ =>
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases if_err_eq_ok h with ⟨_, h⟩
            rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨bIsPause, hbIsPause, h⟩
            have hPauseIff := opKind_eq_ok_iff op.kind OperationKind.Pause bIsPause hbIsPause
            cases bIsPause with
            | true =>
              have hOpKind : op.kind = OperationKind.Pause := hPauseIff.mp rfl
              simp only [↓reduceIte] at h
              rcases bind_eq_ok h with ⟨oCap, hGetCap, h⟩
              cases oCap with
              | none => simp [core.option.Option.is_none] at h
              | some hCap =>
                simp only [core.option.Option.is_none] at h
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases if_not_err_eq_ok h with ⟨_, h⟩
                rcases bind_eq_ok h with ⟨wNext, hBegin, hRet⟩
                have hOkDec : dec = {
                  event := Event.BeginCompensation req.sandbox req.failure,
                  next := wNext
                } := (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm
                subst hOkDec
                rcases current_capture_some_spec world req.sandbox oldRec hCap hGetCap with
                  ⟨op', plan, hOp', _, hEp', hGetPlan, hPlanKey, hPlanEp, hPlanGen, hPlanCap⟩
                rw [hOp] at hOp'
                have hOpEq := Option.some.inj hOp'; subst hOpEq
                unfold transition.begin_compensation at hBegin
                rw [world_clone_eq, bind_tc_ok] at hBegin
                simp only [hOpKind, OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
                  OperationKind.read_discriminant, ↓reduceIte, bind_tc_ok,
                  sandbox_record_clone_eq] at hBegin
                rcases bind_eq_ok hBegin with ⟨sSb, hPutSb, hBegin⟩
                simp only [transition.operation_key, bind_tc_ok] at hBegin
                rcases bind_eq_ok hBegin with ⟨_, _, hBegin⟩
                rcases bind_eq_ok hBegin with ⟨sOp, _, hBegin⟩
                rw [hGetPlan, bind_tc_ok] at hBegin
                dsimp only at hBegin
                rw [operation_plan_clone_eq, bind_tc_ok, hPlanCap] at hBegin
                rcases bind_eq_ok hBegin with ⟨oCap', hOrdRaw, hBegin⟩
                rcases bind_eq_ok hOrdRaw with ⟨hCap', hOrdFail, hOCapEq⟩
                have hOCap : oCap' = some hCap' := (Result.ok_injective hOCapEq).symm
                subst hOCap
                rcases bind_eq_ok hBegin with ⟨sPl, hPutPl, hBeginRet⟩
                have hWNextEq := Result.ok_injective hBeginRet
                rw [← hWNextEq]
                let updated : SandboxRecord := {
                  oldRec with
                  desired := Authority.Closed,
                  current_operation := some { op with status := OperationStatus.Compensating req.failure }
                }
                have hGetPl' := store_get_put_same OperationKey.Insts.CoreCmpPartialEqOperationKey
                  operationKey_lawful_eq world.operation_plans sPl
                  { sandbox := req.sandbox, operation := op.id }
                  { plan with capture := some hCap' } hPutPl
                have hCurNew : transition.current_capture
                    { world with sandboxes := sSb, operations := sOp, operation_plans := sPl }
                    req.sandbox updated = ok (some hCap') := by
                  exact current_capture_of_plan _ req.sandbox updated
                    { op with status := OperationStatus.Compensating req.failure }
                    { plan with capture := some hCap' }
                    rfl hOpKind hEp' hGetPl' hPlanKey hPlanEp hPlanGen
                rcases capture_ordinary_failure_spec hCap hCap' hOrdFail with ⟨hUnreg, hReg⟩
                exact ⟨oldRec, op, updated, rfl, hGetSb, hTerm, hOp, rfl, hUp,
                  by simpa [updated, hOpKind] using hPutSb,
                  rfl, rfl, rfl,
                  Or.inl ⟨hOpKind, rfl, hTerm, rfl, rfl,
                    hCap, hCap', hGetCap, hOrdFail, hCurNew, hUnreg, hReg⟩,
                  rfl⟩
            | false =>
              have hOpKindNe : op.kind ≠ OperationKind.Pause := fun he =>
                Bool.false_ne_true (hPauseIff.mpr he)
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases if_not_err_eq_ok h with ⟨_, h⟩
              rcases bind_eq_ok h with ⟨wNext, hBegin, hRet⟩
              have hOkDec : dec = {
                event := Event.BeginCompensation req.sandbox req.failure,
                next := wNext
              } := (core.result.Result.Ok.inj (Result.ok_injective hRet)).symm
              subst hOkDec
              unfold transition.begin_compensation at hBegin
              rw [world_clone_eq, bind_tc_ok] at hBegin
              have hEqFalse :
                  OperationKind.Insts.CoreCmpPartialEqOperationKind.eq
                    op.kind OperationKind.Pause = ok false := by
                cases hk : op.kind <;>
                  simp [hk, OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
                    OperationKind.read_discriminant] at hOpKindNe ⊢
              simp only [hEqFalse, bind_tc_ok, if_neg Bool.false_ne_true] at hBegin
              rcases bind_eq_ok hBegin with ⟨w1, hRev, hBegin⟩
              rw [sandbox_record_clone_eq, bind_tc_ok] at hBegin
              rcases bind_eq_ok hBegin with ⟨sSb, hPutSb, hBegin⟩
              simp only [transition.operation_key, bind_tc_ok] at hBegin
              rcases bind_eq_ok hBegin with ⟨_, _, hBegin⟩
              rcases bind_eq_ok hBegin with ⟨_, _, hBegin⟩
              rcases bind_eq_ok hBegin with ⟨_, _, hBegin⟩
              rcases bind_eq_ok hBegin with ⟨_, _, hBegin⟩
              have hEP := enqueue_preserves _ wNext _ hBegin
              have hRevP := revoke_capture_eligibility_preserves world world w1 req.sandbox hRev
              let updated : SandboxRecord := {
                oldRec with
                phase := Phase.Revoking,
                terminal := true,
                desired := Authority.Closed,
                effective := Authority.Closed,
                current_operation := some { op with status := OperationStatus.Compensating req.failure }
              }
              have hCurNone : transition.current_capture wNext req.sandbox updated = ok none :=
                current_capture_none_of_kind_ne_pause wNext req.sandbox updated _ rfl hOpKindNe
              exact ⟨oldRec, op, updated, rfl, hGetSb, hTerm, hOp,
                by rw [hEP.2.1, hRevP.2.1],
                by rw [hEP.2.2.2.2.2.2.2, hRevP.2.2, hUp],
                by rw [hEP.1]; rw [hRevP.1] at hPutSb; exact hPutSb,
                rfl, rfl, rfl,
                Or.inr ⟨hOpKindNe, rfl, rfl, rfl, hCurNone⟩,
                rfl⟩

/-! ## 2. `scheduler::handle_scheduler` proof -/

private theorem current_capture_preserved_by_plan_meta_update
    (world next : World) (key : OperationKey) (plan updatedPlan : OperationPlan)
    (hGetPlan : store.Store.get OperationKey.Insts.CoreCmpPartialEqOperationKey
      world.operation_plans key = ok (some plan))
    (hPutPlan : store.Store.put OperationKey.Insts.CoreCmpPartialEqOperationKey
      world.operation_plans key updatedPlan = ok next.operation_plans)
    (hSameKey : updatedPlan.key = plan.key)
    (hSameEp : updatedPlan.epoch = plan.epoch)
    (hSameGen : updatedPlan.generation = plan.generation)
    (hSameCap : updatedPlan.capture = plan.capture) :
    ∀ (sb : SandboxId) (rec : SandboxRecord),
      transition.current_capture next sb rec = transition.current_capture world sb rec := by
  intro sb rec
  unfold transition.current_capture
  cases hOp : rec.current_operation with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  | some op =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    by_cases hKeyEq : ({ sandbox := sb, operation := op.id } : OperationKey) = key
    · have hGetNew := store_get_put_same OperationKey.Insts.CoreCmpPartialEqOperationKey
        operationKey_lawful_eq world.operation_plans next.operation_plans key updatedPlan hPutPlan
      simp only [transition.operation_key, hKeyEq, hGetPlan, hGetNew, bind_tc_ok,
        hSameKey, hSameEp, hSameGen, hSameCap]
    · have hGetOther := store_get_put_other OperationKey.Insts.CoreCmpPartialEqOperationKey
        operationKey_lawful_eq world.operation_plans next.operation_plans
        key { sandbox := sb, operation := op.id } updatedPlan hKeyEq hPutPlan
      simp only [transition.operation_key, hGetOther, bind_tc_ok]

@[qedup.proof of := HandleSchedulerPreservesSandboxAndVms]
theorem handle_scheduler_preserves_sandbox_and_vms_proof :
    HandleSchedulerPreservesSandboxAndVms := by
  refine ⟨?_, ?_⟩
  · intro world input hDown
    cases input <;>
      simp [scheduler.handle_scheduler,
        scheduler.handle_reserve_startup,
        scheduler.handle_reserve_pause_snapshot,
        scheduler.handle_dispatch_prepare,
        scheduler.handle_schedule_seal_snapshot,
        scheduler.handle_schedule_commit_snapshot,
        scheduler.handle_schedule_stop_vm,
        scheduler.handle_schedule_abort_prepare,
        scheduler.handle_schedule_cleanup_vm,
        scheduler.handle_schedule_cleanup_slot, hDown]
  · intro world input dec h
    cases input with
    | ReserveStartup key =>
      unfold scheduler.handle_scheduler scheduler.handle_reserve_startup at h
      cases hUp : world.controller_up with
      | false => simp [hUp] at h
      | true =>
        simp only [hUp, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨oSb, _, h⟩
        cases oSb with
        | none => simp at h
        | some rec =>
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          cases hOp : rec.current_operation with
          | none => simp [hOp] at h
          | some op =>
            simp only [hOp] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨oPl, hGetPl, h⟩
            cases oPl with
            | none => simp at h
            | some plan =>
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases if_err_eq_ok h with ⟨_, h⟩
              by_cases hc1 : plan.epoch != rec.epoch
              · simp [hc1] at h
              · simp only [hc1] at h
                by_cases hc2 : plan.generation != rec.generation
                · simp [hc2] at h
                · simp only [hc2] at h
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨oNext, hRes, h⟩
                  cases oNext with
                  | none => simp at h
                  | some wNext =>
                    have hOkDec := core.result.Result.Ok.inj (Result.ok_injective h).symm
                    have hNextEq : dec.next = wNext := by rw [hOkDec]
                    rw [hNextEq]
                    unfold transition.reserve_startup_resources at hRes
                    by_cases hm1 : world.next_vm_id = core.num.U64.MAX
                    · simp [hm1] at hRes
                    · simp only [hm1, ↓reduceIte] at hRes
                      by_cases hm2 : world.next_slot_id = core.num.U64.MAX
                      · simp [hm2] at hRes
                      · simp only [hm2, ↓reduceIte, world_clone_eq, operation_plan_clone_eq,
                          bind_tc_ok] at hRes
                        rcases bind_eq_ok hRes with ⟨_, _, hRes⟩
                        rcases bind_eq_ok hRes with ⟨_, _, hRes⟩
                        rcases bind_eq_ok hRes with ⟨svms', _, hRes⟩
                        rcases bind_eq_ok hRes with ⟨cslots', _, hRes⟩
                        rcases bind_eq_ok hRes with ⟨sPl, hPutPl, hRet⟩
                        have hWEq := Option.some.inj (Result.ok_injective hRet).symm
                        refine ⟨rfl, by rw [hWEq], by rw [hWEq], by rw [hWEq]; exact hUp, fun sb r _ => ?_⟩
                        rw [hWEq]
                        exact current_capture_preserved_by_plan_meta_update world _ key plan
                          { plan with vm := some world.next_vm_id, slot := some world.next_slot_id, stop_vms := svms', close_slots := cslots', sealed := true }
                          hGetPl hPutPl rfl rfl rfl rfl sb r
    | ReservePauseSnapshot key =>
      unfold scheduler.handle_scheduler scheduler.handle_reserve_pause_snapshot at h
      cases hUp : world.controller_up with
      | false => simp [hUp] at h
      | true =>
        simp only [hUp, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨oSb, _, h⟩
        cases oSb with
        | none => simp at h
        | some rec =>
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          cases hOp : rec.current_operation with
          | none => simp [hOp] at h
          | some op =>
            simp only [hOp] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨oPl, hGetPl, h⟩
            cases oPl with
            | none => simp at h
            | some plan =>
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases if_err_eq_ok h with ⟨_, h⟩
              by_cases hc1 : plan.epoch != rec.epoch
              · simp [hc1] at h
              · simp only [hc1] at h
                by_cases hc2 : plan.generation != rec.generation
                · simp [hc2] at h
                · simp only [hc2] at h
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_not_err_eq_ok h with ⟨_, h⟩
                  cases hCvm : rec.current_vm with
                  | none => simp [hCvm] at h
                  | some vm =>
                    simp only [hCvm] at h
                    rcases bind_eq_ok h with ⟨_, _, h⟩
                    rcases if_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨oNext, hRes, h⟩
                    cases oNext with
                    | none => simp at h
                    | some wNext =>
                      have hOkDec := core.result.Result.Ok.inj (Result.ok_injective h).symm
                      have hNextEq : dec.next = wNext := by rw [hOkDec]
                      rw [hNextEq]
                      unfold transition.reserve_pause_snapshot at hRes
                      by_cases hm1 : world.next_snapshot_id = core.num.U64.MAX
                      · simp [hm1] at hRes
                      · simp only [hm1, ↓reduceIte] at hRes
                        by_cases hm2 : world.next_manifest_digest = core.num.U64.MAX
                        · simp [hm2] at hRes
                        · simp only [hm2, ↓reduceIte, world_clone_eq, operation_plan_clone_eq,
                            bind_tc_ok] at hRes
                          rcases bind_eq_ok hRes with ⟨_, _, hRes⟩
                          rcases bind_eq_ok hRes with ⟨_, _, hRes⟩
                          rcases bind_eq_ok hRes with ⟨sPl, hPutPl, hRet⟩
                          have hWEq := Option.some.inj (Result.ok_injective hRet)
                          rw [← hWEq]
                          refine ⟨rfl, rfl, rfl, hUp, fun sb r _ => ?_⟩
                          exact current_capture_preserved_by_plan_meta_update world _ key plan
                            { plan with vm := some vm, target_snapshot := some { snapshot := world.next_snapshot_id, manifest := { digest := world.next_manifest_digest } }, sealed := true }
                            hGetPl hPutPl rfl rfl rfl rfl sb r
    | DispatchPrepare sb vm slot =>
      unfold scheduler.handle_scheduler scheduler.handle_dispatch_prepare at h
      cases hUp : world.controller_up with
      | false => simp [hUp] at h
      | true =>
        simp only [hUp, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨oSb, _, h⟩
        cases oSb with
        | none => simp at h
        | some rec =>
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          cases hOp : rec.current_operation with
          | none => simp [hOp] at h
          | some _ =>
            simp only [hOp] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨oPl, _, h⟩
            cases oPl with
            | none => simp at h
            | some plan =>
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
              by_cases c1 : plan.epoch != rec.epoch
              · simp [c1] at h
              · simp only [c1, ↓reduceIte] at h
                by_cases c2 : plan.generation != rec.generation
                · simp [c2] at h
                · simp only [c2, ↓reduceIte] at h
                  rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rw [world_clone_eq, bind_tc_ok] at h
                  rcases bind_eq_ok h with ⟨wNext, hEnq, hRet⟩
                  have hNextEq : dec.next = wNext := by
                    rw [core.result.Result.Ok.inj (Result.ok_injective hRet).symm]
                  rw [hNextEq]
                  have hEP := enqueue_preserves world wNext _ hEnq
                  exact ⟨rfl, hEP.1, hEP.2.1, by rw [hEP.2.2.2.2.2.2.2, hUp],
                    fun s r _ => current_capture_congr wNext world s r hEP.2.2.2.2.1⟩
    | SealSnapshot sb snap man =>
      unfold scheduler.handle_scheduler scheduler.handle_schedule_seal_snapshot at h
      cases hUp : world.controller_up with
      | false => simp [hUp] at h
      | true =>
        simp only [hUp, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨oSb, _, h⟩
        cases oSb with
        | none => simp at h
        | some rec =>
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          cases hOp : rec.current_operation with
          | none => simp [hOp] at h
          | some _ =>
            simp only [hOp] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨oPl, _, h⟩
            cases oPl with
            | none => simp at h
            | some plan =>
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
              by_cases c1 : plan.epoch != rec.epoch
              · simp [c1] at h
              · simp only [c1, ↓reduceIte] at h
                by_cases c2 : plan.generation != rec.generation
                · simp [c2] at h
                · simp only [c2, ↓reduceIte] at h
                  rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                  cases hCvm : rec.current_vm with
                  | none => simp [hCvm] at h
                  | some vmId =>
                    simp only [hCvm] at h
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨oVm, _, h⟩
                    cases oVm with
                    | none => simp at h
                    | some vm =>
                      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                      by_cases c3 : vm.generation != rec.generation
                      · simp [c3] at h
                      · simp only [c3, ↓reduceIte] at h
                        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                        rcases bind_eq_ok h with ⟨_, _, h⟩
                        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                        rw [world_clone_eq, bind_tc_ok] at h
                        rcases bind_eq_ok h with ⟨wNext, hEnq, hRet⟩
                        have hNextEq : dec.next = wNext := by
                          rw [core.result.Result.Ok.inj (Result.ok_injective hRet).symm]
                        rw [hNextEq]
                        have hEP := enqueue_preserves world wNext _ hEnq
                        exact ⟨rfl, hEP.1, hEP.2.1, by rw [hEP.2.2.2.2.2.2.2, hUp],
                          fun s r _ => current_capture_congr wNext world s r hEP.2.2.2.2.1⟩
    | CommitSnapshot sb snap =>
      unfold scheduler.handle_scheduler scheduler.handle_schedule_commit_snapshot at h
      cases hUp : world.controller_up with
      | false => simp [hUp] at h
      | true =>
        simp only [hUp, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨oSn, _, h⟩
        cases oSn with
        | none => simp at h
        | some sn =>
          rcases bind_eq_ok h with ⟨oSb, _, h⟩
          cases oSb with
          | none => simp at h
          | some rec =>
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
            cases hCvm : rec.current_vm with
            | none => simp [hCvm] at h
            | some _ =>
              simp only [hCvm] at h
              by_cases c1 : sn.source_generation != rec.generation
              · simp [c1] at h
              · simp only [c1, ↓reduceIte] at h
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                rw [world_clone_eq, bind_tc_ok] at h
                rcases bind_eq_ok h with ⟨wNext, hEnq, hRet⟩
                have hNextEq : dec.next = wNext := by
                  rw [core.result.Result.Ok.inj (Result.ok_injective hRet).symm]
                rw [hNextEq]
                have hEP := enqueue_preserves world wNext _ hEnq
                exact ⟨rfl, hEP.1, hEP.2.1, by rw [hEP.2.2.2.2.2.2.2, hUp],
                  fun s r _ => current_capture_congr wNext world s r hEP.2.2.2.2.1⟩
    | StopVm sb gen vmId =>
      unfold scheduler.handle_scheduler scheduler.handle_schedule_stop_vm at h
      cases hUp : world.controller_up with
      | false => simp [hUp] at h
      | true =>
        simp only [hUp, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨oSb, _, h⟩
        cases oSb with
        | none => simp at h
        | some rec =>
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          rcases if_not_err_eq_ok h with ⟨_, h⟩
          cases hOp : rec.current_operation with
          | none => simp [hOp] at h
          | some _ =>
            simp only [hOp] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨oPl, _, h⟩
            cases oPl with
            | none => simp at h
            | some plan =>
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
              by_cases c1 : plan.epoch != rec.epoch
              · simp [c1] at h
              · simp only [c1, ↓reduceIte] at h
                by_cases c2 : plan.generation != rec.generation
                · simp [c2] at h
                · simp only [c2, ↓reduceIte] at h
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨oVm, _, h⟩
                  cases oVm with
                  | none => simp at h
                  | some vm =>
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                    by_cases c3 : vm.generation != gen
                    · simp [c3] at h
                    · simp only [c3, ↓reduceIte] at h
                      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                      rw [world_clone_eq, bind_tc_ok] at h
                      rcases bind_eq_ok h with ⟨wNext, hEnq, hRet⟩
                      have hNextEq : dec.next = wNext := by
                        rw [core.result.Result.Ok.inj (Result.ok_injective hRet).symm]
                      rw [hNextEq]
                      have hEP := enqueue_preserves world wNext _ hEnq
                      exact ⟨rfl, hEP.1, hEP.2.1, by rw [hEP.2.2.2.2.2.2.2, hUp],
                        fun s r _ => current_capture_congr wNext world s r hEP.2.2.2.2.1⟩
    | AbortPrepare sb gen vm slot =>
      unfold scheduler.handle_scheduler scheduler.handle_schedule_abort_prepare at h
      cases hUp : world.controller_up with
      | false => simp [hUp] at h
      | true =>
        simp only [hUp, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨oSb, _, h⟩
        cases oSb with
        | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
        | some rec =>
          simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            bind_tc_ok] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          rcases if_not_err_eq_ok h with ⟨_, h⟩
          cases hOp : rec.current_operation with
          | none => simp [hOp, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
          | some _ =>
            simp only [hOp, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
              bind_tc_ok] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨oPl, _, h⟩
            cases oPl with
            | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
            | some plan =>
              simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                bind_tc_ok] at h
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
              by_cases c1 : plan.epoch != rec.epoch
              · simp [c1] at h
              · simp only [c1, ↓reduceIte] at h
                by_cases c2 : plan.generation != gen
                · simp [c2] at h
                · simp only [c2, ↓reduceIte] at h
                  by_cases c3 : rec.generation != gen
                  · simp [c3] at h
                  · simp only [c3, ↓reduceIte] at h
                    rcases if_not_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                    rcases bind_eq_ok h with ⟨bRes, _, h⟩
                    -- Handle optional `resume_prepare_unresolved` check cleanly
                    have hEnqStep :
                        ∃ wNext,
                          transition.enqueue world
                            (Command.AbortPrepare sb rec.epoch gen vm slot) = ok wNext ∧
                          dec.next = wNext := by
                      cases bRes with
                      | true =>
                        simp only [↓reduceIte] at h
                        rcases bind_eq_ok h with ⟨bFence, _, h⟩
                        cases bFence with
                        | true => simp at h
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at h
                          rcases bind_eq_ok h with ⟨_, _, h⟩
                          rcases bind_eq_ok h with ⟨_, _, h⟩
                          rcases if_err_eq_ok h with ⟨_, h⟩
                          rcases bind_eq_ok h with ⟨_, _, h⟩
                          rcases if_not_err_eq_ok h with ⟨_, h⟩
                          rw [world_clone_eq, bind_tc_ok] at h
                          rcases bind_eq_ok h with ⟨wNext, hEnq, hRet⟩
                          exact ⟨wNext, hEnq, by rw [core.result.Result.Ok.inj (Result.ok_injective hRet).symm]⟩
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at h
                        rcases bind_eq_ok h with ⟨_, _, h⟩
                        rcases bind_eq_ok h with ⟨_, _, h⟩
                        rcases if_err_eq_ok h with ⟨_, h⟩
                        rcases bind_eq_ok h with ⟨_, _, h⟩
                        rcases if_not_err_eq_ok h with ⟨_, h⟩
                        rw [world_clone_eq, bind_tc_ok] at h
                        rcases bind_eq_ok h with ⟨wNext, hEnq, hRet⟩
                        exact ⟨wNext, hEnq, by rw [core.result.Result.Ok.inj (Result.ok_injective hRet).symm]⟩
                    rcases hEnqStep with ⟨wNext, hEnq, hNextEq⟩
                    rw [hNextEq]
                    have hEP := enqueue_preserves world wNext _ hEnq
                    exact ⟨rfl, hEP.1, hEP.2.1, by rw [hEP.2.2.2.2.2.2.2, hUp],
                      fun s r _ => current_capture_congr wNext world s r hEP.2.2.2.2.1⟩
    | CleanupVm sb gen vmId =>
      unfold scheduler.handle_scheduler scheduler.handle_schedule_cleanup_vm at h
      cases hUp : world.controller_up with
      | false => simp [hUp] at h
      | true =>
        simp only [hUp, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨oSb, _, h⟩
        cases oSb with
        | none => simp at h
        | some rec =>
          cases hOp : rec.current_operation with
          | none => simp [hOp] at h
          | some _ =>
            simp only [hOp] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨oPl, _, h⟩
            cases oPl with
            | none => simp at h
            | some plan =>
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
              by_cases c1 : plan.epoch != rec.epoch
              · simp [c1] at h
              · simp only [c1, ↓reduceIte] at h
                by_cases c2 : plan.generation != rec.generation
                · simp [c2] at h
                · simp only [c2, ↓reduceIte] at h
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨oVm, _, h⟩
                  cases oVm with
                  | none => simp at h
                  | some vm =>
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                    by_cases c3 : vm.generation != gen
                    · simp [c3] at h
                    · simp only [c3, ↓reduceIte] at h
                      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                      rw [world_clone_eq, bind_tc_ok] at h
                      rcases bind_eq_ok h with ⟨wNext, hEnq, hRet⟩
                      have hNextEq : dec.next = wNext := by
                        rw [core.result.Result.Ok.inj (Result.ok_injective hRet).symm]
                      rw [hNextEq]
                      have hEP := enqueue_preserves world wNext _ hEnq
                      exact ⟨rfl, hEP.1, hEP.2.1, by rw [hEP.2.2.2.2.2.2.2, hUp],
                        fun s r _ => current_capture_congr wNext world s r hEP.2.2.2.2.1⟩
    | CleanupSlot sb gen slotId =>
      unfold scheduler.handle_scheduler scheduler.handle_schedule_cleanup_slot at h
      cases hUp : world.controller_up with
      | false => simp [hUp] at h
      | true =>
        simp only [hUp, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨oSb, _, h⟩
        cases oSb with
        | none => simp at h
        | some rec =>
          cases hOp : rec.current_operation with
          | none => simp [hOp] at h
          | some _ =>
            simp only [hOp] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨oPl, _, h⟩
            cases oPl with
            | none => simp at h
            | some plan =>
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
              by_cases c1 : plan.epoch != rec.epoch
              · simp [c1] at h
              · simp only [c1, ↓reduceIte] at h
                by_cases c2 : plan.generation != rec.generation
                · simp [c2] at h
                · simp only [c2, ↓reduceIte] at h
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨oSl, _, h⟩
                  cases oSl with
                  | none => simp at h
                  | some slot =>
                    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                    by_cases c3 : slot.generation != gen
                    · simp [c3] at h
                    · simp only [c3, ↓reduceIte] at h
                      rcases if_err_eq_ok h with ⟨_, h⟩
                      rcases if_err_eq_ok h with ⟨_, h⟩
                      rcases if_err_eq_ok h with ⟨_, h⟩
                      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                      rw [world_clone_eq, bind_tc_ok] at h
                      rcases bind_eq_ok h with ⟨wNext, hEnq, hRet⟩
                      have hNextEq : dec.next = wNext := by
                        rw [core.result.Result.Ok.inj (Result.ok_injective hRet).symm]
                      rw [hNextEq]
                      have hEP := enqueue_preserves world wNext _ hEnq
                      exact ⟨rfl, hEP.1, hEP.2.1, by rw [hEP.2.2.2.2.2.2.2, hUp],
                        fun s r _ => current_capture_congr wNext world s r hEP.2.2.2.2.1⟩

/-! ## 3. `effect::handle_effect` proof -/

private theorem dispatch_effect_spec (world next : World) (id : EffectId)
    (h : effect.dispatch_effect world id = ok next) :
    next.sandboxes = world.sandboxes ∧
    next.vms = world.vms ∧
    next.controller_up = world.controller_up ∧
    ∀ (sb : SandboxId) (rec : SandboxRecord),
      match id.logical.command with
      | Command.CommitSnapshot cmdSb cmdEp cmdGen cmdSnap cmdMan =>
        if sb = cmdSb ∧ rec.epoch = cmdEp ∧ rec.generation = cmdGen then
          (∃ op stored hCap hCap',
            rec.current_operation = some op ∧
            store.Store.get OperationKey.Insts.CoreCmpPartialEqOperationKey
              world.operation_plans { sandbox := sb, operation := op.id } =
              ok (some stored) ∧
            stored.target_snapshot = some { snapshot := cmdSnap, manifest := cmdMan } ∧
            transition.current_capture world sb rec = ok (some hCap) ∧
            capture.CaptureHandoff.registration_dispatched hCap = ok hCap' ∧
            transition.current_capture next sb rec = ok (some hCap')) ∨
          transition.current_capture next sb rec = transition.current_capture world sb rec
        else
          transition.current_capture next sb rec = transition.current_capture world sb rec
      | _ =>
        transition.current_capture next sb rec = transition.current_capture world sb rec := by
  unfold effect.dispatch_effect at h
  rw [world_clone_eq, bind_tc_ok] at h
  simp only [EffectId.command, command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨sEff, _, h⟩
  cases hCmd : id.logical.command with
  | InstallFence _ _ _ | PrepareVm _ _ _ _ _ _ | ConfigureNetwork _ _ _ _ _ _
  | ActivateVm _ _ _ _ | FreezeVm _ _ _ _ | ApplyFilePolicy _ _ _ _ _
  | SealSnapshot _ _ _ _ _ _ _ | StopVm _ _ _ _ | AbortPrepare _ _ _ _ _
  | CleanupVm _ _ _ | CleanupSlot _ _ _ =>
    simp only [hCmd] at h
    have hEq := (Result.ok_injective h).symm
    rw [hEq]; exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | CommitSnapshot cmdSb cmdEp cmdGen cmdSnap cmdMan =>
    simp only [hCmd] at h
    rcases bind_eq_ok h with ⟨oRec, _, h⟩
    cases oRec with
    | none =>
      have hEq := (Result.ok_injective h).symm
      rw [hEq]; exact ⟨rfl, rfl, rfl, fun _ _ => by dsimp only; split_ifs; exact Or.inr rfl; rfl⟩
    | some cmdRec =>
      by_cases hEp : cmdRec.epoch = cmdEp
      · simp only [hEp, ↓reduceIte] at h
        by_cases hGen : cmdRec.generation = cmdGen
        · simp only [hGen, ↓reduceIte] at h
          cases hOp : cmdRec.current_operation with
          | none =>
            simp only [hOp] at h
            have hEq := (Result.ok_injective h).symm
            rw [hEq]; exact ⟨rfl, rfl, rfl, fun _ _ => by dsimp only; split_ifs; exact Or.inr rfl; rfl⟩
          | some cmdOp =>
            simp only [hOp, transition.operation_key, bind_tc_ok] at h
            rcases bind_eq_ok h with ⟨oPlan, hGetPlan, h⟩
            cases oPlan with
            | none =>
              have hEq := (Result.ok_injective h).symm
              rw [hEq]; exact ⟨rfl, rfl, rfl, fun _ _ => by dsimp only; split_ifs; exact Or.inr rfl; rfl⟩
            | some stored =>
              rcases bind_eq_ok h with ⟨bTgt, hbTgt, h⟩
              cases bTgt with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                have hEq := (Result.ok_injective h).symm
                rw [hEq]; exact ⟨rfl, rfl, rfl, fun _ _ => by dsimp only; split_ifs; exact Or.inr rfl; rfl⟩
              | true =>
                simp only [↓reduceIte] at h
                rcases bind_eq_ok h with ⟨oCap, hGetCap, h⟩
                cases oCap with
                | none =>
                  simp only [core.option.Option.is_some, Option.isSome_none,
                    Bool.false_eq_true, ↓reduceIte] at h
                  have hEq := (Result.ok_injective h).symm
                  rw [hEq]; exact ⟨rfl, rfl, rfl, fun _ _ => by dsimp only; split_ifs; exact Or.inr rfl; rfl⟩
                | some cmdCap =>
                  simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte,
                    operation_plan_clone_eq, bind_tc_ok] at h
                  rcases bind_eq_ok h with ⟨o3, hDisp, h⟩
                  rcases bind_eq_ok h with ⟨sPl, hPutPl, hRet⟩
                  have hEq := (Result.ok_injective hRet).symm
                  rw [hEq]
                  refine ⟨rfl, rfl, rfl, ?_⟩
                  intro sb rec
                  simp only [hCmd]
                  by_cases hMatch : sb = cmdSb ∧ rec.epoch = cmdEp ∧ rec.generation = cmdGen
                  · rw [if_pos hMatch]
                    rcases hMatch with ⟨rfl, hREp, hRGen⟩
                    cases hROp : rec.current_operation with
                    | none =>
                      exact Or.inr (by
                        unfold transition.current_capture
                        simp [hROp, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual])
                    | some rOp =>
                      by_cases hOpId : rOp.id = cmdOp.id
                      · cases hSCap : stored.capture with
                        | none =>
                          unfold effect.dispatched_capture at hDisp
                          simp [hSCap, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at hDisp
                          subst hDisp
                          exact Or.inr (current_capture_preserved_by_plan_meta_update world
                            { world with operation_plans := sPl, effects := sEff }
                            { sandbox := sb, operation := cmdOp.id } stored { stored with capture := none }
                            hGetPlan hPutPl rfl rfl rfl hSCap.symm sb rec)
                        | some sCap =>
                          unfold effect.dispatched_capture at hDisp
                          simp only [hSCap, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                            bind_tc_ok] at hDisp
                          rcases bind_eq_ok hDisp with ⟨sCap', hRegDisp, hDispRet⟩
                          have hO3Eq : o3 = some sCap' := (Result.ok_injective hDispRet).symm
                          subst hO3Eq
                          have hTgtEq : stored.target_snapshot = some { snapshot := cmdSnap, manifest := cmdMan } := by
                            cases ht : stored.target_snapshot with
                            | none =>
                              simp [ht, core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hbTgt
                            | some rs =>
                              simp [ht, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
                                RestoreSource.Insts.CoreCmpPartialEqRestoreSource.eq,
                                SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq,
                                SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
                                core.cmp.PartialEq.eq] at hbTgt
                              cases rs with
                              | mk snap man =>
                                cases man with
                                | mk d =>
                                  cases cmdMan with
                                  | mk d' =>
                                    simp [ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq] at hbTgt
                                    by_cases hs : snap = cmdSnap
                                    · simp [hs] at hbTgt; simp [hs, hbTgt]
                                    · simp [hs] at hbTgt
                          have hGetNew := store_get_put_same
                            OperationKey.Insts.CoreCmpPartialEqOperationKey
                            operationKey_lawful_eq world.operation_plans sPl
                            { sandbox := sb, operation := cmdOp.id }
                            { stored with capture := some sCap' } hPutPl
                          cases hKindR : rOp.kind with
                          | Pause =>
                            by_cases hEpR : rOp.epoch = rec.epoch
                            · rcases current_capture_some_spec world sb cmdRec cmdCap hGetCap with
                                ⟨op', plan', hOp', _, _, hGP', hK', hPEp', hPGen', _⟩
                              rw [hOp] at hOp'
                              have hOp'Eq := Option.some.inj hOp'; subst hOp'Eq
                              rw [hGetPlan] at hGP'
                              have hPl'Eq := Option.some.inj (Result.ok_injective hGP'); subst hPl'Eq
                              have hPEpR : stored.epoch = rec.epoch := by rw [hPEp', hEp, hREp]
                              have hPGenR : stored.generation = rec.generation := by rw [hPGen', hGen, hRGen]
                              have hK'R : stored.key = { sandbox := sb, operation := rOp.id } := by
                                rw [hOpId]; exact hK'
                              have hCurOld : transition.current_capture world sb rec = ok (some sCap) := by
                                simpa [hSCap] using current_capture_of_plan world sb rec rOp stored
                                  hROp hKindR hEpR (by rw [hOpId]; exact hGetPlan) hK'R hPEpR hPGenR
                              have hCurNew : transition.current_capture
                                  { world with operation_plans := sPl, effects := sEff } sb rec = ok (some sCap') :=
                                current_capture_of_plan _ sb rec rOp { stored with capture := some sCap' }
                                  hROp hKindR hEpR (by rw [hOpId]; exact hGetNew) hK'R hPEpR hPGenR
                              exact Or.inl ⟨rOp, stored, sCap, sCap', rfl,
                                by rw [hOpId]; exact hGetPlan, hTgtEq, hCurOld, hRegDisp, hCurNew⟩
                            · exact Or.inr (by
                                unfold transition.current_capture
                                simp only [hROp, hKindR,
                                  core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                                  core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                                  OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
                                  OperationKind.read_discriminant, bind_tc_ok]
                                have hNeVal : (rOp.epoch.val : Nat) ≠ rec.epoch.val := fun he =>
                                  hEpR (UScalar.eq_of_val_eq he)
                                simp [hNeVal])
                          | Create | Resume | Kill =>
                            exact Or.inr (by
                              unfold transition.current_capture
                              simp [hROp, hKindR,
                                core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                                core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                                OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
                                OperationKind.read_discriminant, bind_tc_ok])
                      · exact Or.inr (by
                          unfold transition.current_capture
                          have hKeyNe : ({ sandbox := sb, operation := rOp.id } : OperationKey) ≠
                              { sandbox := sb, operation := cmdOp.id } := by
                            intro he; exact hOpId (congrArg OperationKey.operation he)
                          have hOther := store_get_put_other
                            OperationKey.Insts.CoreCmpPartialEqOperationKey
                            operationKey_lawful_eq world.operation_plans sPl
                            { sandbox := sb, operation := cmdOp.id }
                            { sandbox := sb, operation := rOp.id }
                            { stored with capture := o3 } hKeyNe hPutPl
                          simp only [hROp, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                            transition.operation_key, hOther, bind_tc_ok])
                  · rw [if_neg hMatch]
                    unfold transition.current_capture
                    cases hROp : rec.current_operation with
                    | none =>
                      simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
                    | some rOp =>
                      by_cases hKeyEq : ({ sandbox := sb, operation := rOp.id } : OperationKey) =
                          { sandbox := cmdSb, operation := cmdOp.id }
                      · have hSbEq : sb = cmdSb := congrArg OperationKey.sandbox hKeyEq
                        have hOpEq : rOp.id = cmdOp.id := congrArg OperationKey.operation hKeyEq
                        subst hSbEq
                        have hEpGenNe : rec.epoch ≠ cmdEp ∨ rec.generation ≠ cmdGen := by
                          by_contra hAll
                          push Not at hAll
                          exact hMatch ⟨rfl, hAll.1, hAll.2⟩
                        rcases current_capture_some_spec world sb cmdRec cmdCap hGetCap with
                          ⟨op', plan', hOp', _, _, hGP', _, hPEp', hPGen', _⟩
                        rw [hOp] at hOp'
                        have hOp'Eq := Option.some.inj hOp'; subst hOp'Eq
                        rw [hGetPlan] at hGP'
                        have hPl'Eq := Option.some.inj (Result.ok_injective hGP'); subst hPl'Eq
                        have hPEpCmd : stored.epoch = cmdEp := by rw [hPEp', hEp]
                        have hPGenCmd : stored.generation = cmdGen := by rw [hPGen', hGen]
                        have hGetNew := store_get_put_same
                          OperationKey.Insts.CoreCmpPartialEqOperationKey
                          operationKey_lawful_eq world.operation_plans sPl
                          { sandbox := sb, operation := cmdOp.id }
                          { stored with capture := o3 } hPutPl
                        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                          transition.operation_key, hOpEq, hGetPlan, hGetNew, bind_tc_ok]
                        rcases hEpGenNe with hEpNe | hGenNe
                        · have hNeVal : stored.epoch.val ≠ rec.epoch.val := fun he =>
                            hEpNe (UScalar.eq_of_val_eq (by rw [← hPEpCmd, he]))
                          have hBne : (stored.epoch != rec.epoch) = true := by
                            simp [bne, hNeVal, show stored.epoch ≠ rec.epoch from fun he => hNeVal (congrArg UScalar.val he)]
                          simp [hBne]
                        · have hNeVal : stored.generation.val ≠ rec.generation.val := fun he =>
                            hGenNe (UScalar.eq_of_val_eq (by rw [← hPGenCmd, he]))
                          have hBne : (stored.generation != rec.generation) = true := by
                            simp [bne, hNeVal, show stored.generation ≠ rec.generation from fun he => hNeVal (congrArg UScalar.val he)]
                          simp [hBne]
                      · have hOther := store_get_put_other
                          OperationKey.Insts.CoreCmpPartialEqOperationKey
                          operationKey_lawful_eq world.operation_plans sPl
                          { sandbox := cmdSb, operation := cmdOp.id }
                          { sandbox := sb, operation := rOp.id }
                          { stored with capture := o3 } hKeyEq hPutPl
                        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                          transition.operation_key, hOther, bind_tc_ok]
        · simp only [hGen, ↓reduceIte] at h
          have hEq := (Result.ok_injective h).symm
          rw [hEq]; exact ⟨rfl, rfl, rfl, fun _ _ => by dsimp only; split_ifs; exact Or.inr rfl; rfl⟩
      · simp only [hEp, ↓reduceIte] at h
        have hEq := (Result.ok_injective h).symm
        rw [hEq]; exact ⟨rfl, rfl, rfl, fun _ _ => by dsimp only; split_ifs; exact Or.inr rfl; rfl⟩

private theorem dispatch_eligible_spec (world : World) (id : EffectId) (dec : effect.EffectDecision)
    (h : effect.dispatch_eligible world id = ok (core.result.Result.Ok dec)) :
    ∃ next, effect.dispatch_effect world id = ok next ∧ dec.next = next := by
  unfold effect.dispatch_eligible at h
  cases hUp : world.controller_up with
  | false => simp [hUp] at h
  | true =>
    simp only [hUp, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨o, _, h⟩
    cases o with
    | none => simp at h
    | some st =>
      cases st <;> simp at h
      all_goals
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases if_not_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨next, hDisp, hRet⟩
        exact ⟨next, hDisp, by rw [core.result.Result.Ok.inj (Result.ok_injective hRet).symm]⟩

private theorem receipt_finish_preserves (world : World) (id : EffectId)
    (outcome : EffectOutcome) (awaiting : Bool) (dec : effect.EffectDecision)
    (h : effect.receipt_finish world id outcome awaiting = ok (core.result.Result.Ok dec)) :
    dec.next.sandboxes = world.sandboxes ∧
    dec.next.vms = world.vms ∧
    dec.next.operation_plans = world.operation_plans ∧
    dec.next.controller_up = world.controller_up := by
  unfold effect.receipt_finish at h
  cases awaiting with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, world_clone_eq, bind_tc_ok] at h
    have hOk := core.result.Result.Ok.inj (Result.ok_injective h)
    rw [← hOk]; exact ⟨rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases if_not_err_eq_ok h with ⟨_, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨wNext, hAck, hRet⟩
    have hOk := core.result.Result.Ok.inj (Result.ok_injective hRet)
    rw [← hOk]
    unfold effect.acknowledge_effect at hAck
    rw [world_clone_eq, bind_tc_ok] at hAck
    rcases bind_eq_ok hAck with ⟨oLog, _, hAck⟩
    rcases bind_eq_ok hAck with ⟨⟨_, next1⟩, hN1, hAck⟩
    have hN1P :
        next1.sandboxes = world.sandboxes ∧
        next1.vms = world.vms ∧
        next1.operation_plans = world.operation_plans ∧
        next1.controller_up = world.controller_up := by
      cases oLog with
      | none =>
        have hEq := congrArg Prod.snd (Result.ok_injective hN1).symm
        dsimp only at hEq; rw [hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
      | some stored =>
        by_cases hAtt : stored.current_attempt = id.attempt
        · simp only [hAtt, ↓reduceIte] at hN1
          cases outcome with
          | Succeeded _ =>
            dsimp only at hN1
            rcases bind_eq_ok hN1 with ⟨w, hW, hN1⟩
            rcases bind_eq_ok hW with ⟨_, _, hW⟩
            rcases bind_eq_ok hW with ⟨_, _, hW⟩
            have hWEq := (Result.ok_injective hW).symm
            have hEq := congrArg Prod.snd (Result.ok_injective hN1).symm
            dsimp only at hEq; rw [hEq, hWEq]; exact ⟨rfl, rfl, rfl, rfl⟩
          | Failed _ =>
            dsimp only at hN1
            rcases bind_eq_ok hN1 with ⟨w, hW, hN1⟩
            have hWEq := (Result.ok_injective hW).symm
            have hEq := congrArg Prod.snd (Result.ok_injective hN1).symm
            dsimp only at hEq; rw [hEq, hWEq]; exact ⟨rfl, rfl, rfl, rfl⟩
        · simp only [hAtt, ↓reduceIte] at hN1
          have hEq := congrArg Prod.snd (Result.ok_injective hN1).symm
          dsimp only at hEq; rw [hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
    rcases bind_eq_ok hAck with ⟨_, _, hAck⟩
    rcases bind_eq_ok hAck with ⟨_, _, hAck⟩
    rcases bind_eq_ok hAck with ⟨_, _, hAck⟩
    rw [(Result.ok_injective hAck).symm]
    exact hN1P

@[qedup.proof of := HandleEffectPreservesSandboxAndVms]
theorem handle_effect_preserves_sandbox_and_vms_proof :
    HandleEffectPreservesSandboxAndVms := by
  intro world input dec h
  cases input with
  | Dispatch id =>
    unfold effect.handle_effect effect.handle_effect_dispatch at h
    have hElig : effect.dispatch_eligible world id = ok (core.result.Result.Ok dec) := by
      rcases bind_eq_ok h with ⟨oStop, hStop, h⟩
      cases oStop with
      | some r =>
        have hrEq : r = core.result.Result.Ok dec := Result.ok_injective h
        subst hrEq
        unfold effect.dispatch_stop at hStop
        cases hCmd : id.logical.command <;> simp [EffectId.command, hCmd, effect_id_clone_eq, bind_tc_ok] at hStop
        rcases bind_eq_ok hStop with ⟨r', hEl, hStopRet⟩
        have hEq := Option.some.inj (Result.ok_injective hStopRet).symm
        rw [hEq]; exact hEl
      | none =>
        rcases bind_eq_ok h with ⟨bDis, _, h⟩
        rcases if_err_eq_ok h with ⟨_, h⟩
        exact h
    rcases dispatch_eligible_spec world id dec hElig with ⟨next, hDisp, hNextEq⟩
    rw [hNextEq]
    exact dispatch_effect_spec world next id hDisp
  | Receipt id outcome =>
    unfold effect.handle_effect effect.handle_effect_receipt at h
    have hFin :
        dec.next.sandboxes = world.sandboxes ∧
        dec.next.vms = world.vms ∧
        dec.next.operation_plans = world.operation_plans ∧
        dec.next.controller_up = world.controller_up := by
      rcases bind_eq_ok h with ⟨oPause, hPause, h⟩
      cases oPause with
      | some r =>
        have hrEq : r = core.result.Result.Ok dec := Result.ok_injective h
        subst hrEq
        unfold effect.receipt_pause at hPause
        cases hCmd : id.logical.command <;> simp [EffectId.command, hCmd, effect_id_clone_eq, bind_tc_ok] at hPause
        all_goals
          rcases bind_eq_ok hPause with ⟨rAw, _, hPause⟩
          cases rAw with
          | Err _ => simp at hPause
          | Ok aw =>
            rcases bind_eq_ok hPause with ⟨r1, hRF, hPRet⟩
            have hEq := Option.some.inj (Result.ok_injective hPRet).symm
            exact receipt_finish_preserves world id outcome aw dec (by rw [hEq]; exact hRF)
      | none =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨rAw, _, h⟩
        cases rAw with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
        | Ok aw =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
          cases aw with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            exact receipt_finish_preserves world id outcome false dec h
          | true =>
            simp only [↓reduceIte] at h
            rcases bind_eq_ok h with ⟨c, _, h⟩
            rcases bind_eq_ok h with ⟨b1, _, h⟩
            cases b1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              exact receipt_finish_preserves world id outcome true dec h
            | true =>
              simp only [↓reduceIte] at h
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨b2, _, h⟩
              cases b2 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                exact receipt_finish_preserves world id outcome true dec h
              | true =>
                simp only [↓reduceIte] at h
                rcases bind_eq_ok h with ⟨b3, _, h⟩
                cases b3 with
                | true =>
                  simp only [↓reduceIte] at h
                  exact receipt_finish_preserves world id outcome true dec h
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  rcases bind_eq_ok h with ⟨b4, _, h⟩
                  cases b4 with
                  | true =>
                    simp only [↓reduceIte] at h
                    exact receipt_finish_preserves world id outcome true dec h
                  | false =>
                    simp at h
    exact ⟨hFin.1, hFin.2.1, hFin.2.2.2,
      fun sb rec => current_capture_congr dec.next world sb rec hFin.2.2.1⟩
  | Timeout id =>
    unfold effect.handle_effect effect.handle_effect_timeout at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases if_err_eq_ok h with ⟨_, h⟩
    rcases bind_eq_ok h with ⟨o, _, h⟩
    cases o with
    | none => simp at h
    | some st =>
      cases st <;> simp at h
      · rw [effect_id_clone_eq, bind_tc_ok] at h
        rcases bind_eq_ok h with ⟨w, hMark, h⟩
        unfold effect.mark_effect_outcome_unknown at hMark
        rw [world_clone_eq, bind_tc_ok] at hMark
        rcases bind_eq_ok hMark with ⟨_, _, hMark⟩
        have hWEq := (Result.ok_injective hMark).symm
        have hDecEq := core.result.Result.Ok.inj (Result.ok_injective h).symm
        rw [hDecEq, hWEq]
        exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
      · rw [world_clone_eq, bind_tc_ok] at h
        have hDecEq := core.result.Result.Ok.inj (Result.ok_injective h).symm
        rw [hDecEq]
        exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | Retry log fk =>
    unfold effect.handle_effect effect.handle_effect_retry at h
    cases hUp : world.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oLog, _, h⟩
      cases oLog with
      | none => simp at h
      | some rec =>
        rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨oEff, hGetEff, h⟩
        clear hGetEff
        cases oEff with
        | none => simp at h
        | some st =>
          cases st <;> simp at h
          case Acknowledged out =>
            cases hOut : out <;> simp [hOut] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
            by_cases hRem : rec.remaining_retries = 0#u64
            · simp [hRem] at h
            · simp only [hRem, ↓reduceIte] at h
              by_cases hMaxA : rec.current_attempt = core.num.U64.MAX
              · simp [hMaxA] at h
              · simp only [hMaxA, ↓reduceIte] at h
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                rcases bind_eq_ok h with ⟨wNext, hStart, hRet⟩
                rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
                unfold effect.start_next_attempt at hStart
                rcases bind_eq_ok hStart with ⟨oL, _, hStart⟩
                cases oL with
                | none => rw [world_clone_eq] at hStart; rw [← Result.ok_injective hStart]; exact ⟨rfl, rfl, hUp, fun _ _ => rfl⟩
                | some storedL =>
                  rcases bind_eq_ok hStart with ⟨_, _, hStart⟩
                  rcases bind_eq_ok hStart with ⟨_, _, hStart⟩
                  rcases bind_eq_ok hStart with ⟨b1, _, hStart⟩
                  cases b1 with
                  | true =>
                    rw [if_pos rfl, world_clone_eq] at hStart
                    rw [← Result.ok_injective hStart]; exact ⟨rfl, rfl, hUp, fun _ _ => rfl⟩
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hStart
                    rcases bind_eq_ok hStart with ⟨bRet, _, hStart⟩
                    cases bRet with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte, world_clone_eq] at hStart
                      rw [← Result.ok_injective hStart]; exact ⟨rfl, rfl, hUp, fun _ _ => rfl⟩
                    | true =>
                      simp only [↓reduceIte] at hStart
                      by_cases hRemL : storedL.remaining_retries = 0#u64
                      · simp only [hRemL, ↓reduceIte, world_clone_eq] at hStart
                        rw [← Result.ok_injective hStart]; exact ⟨rfl, rfl, hUp, fun _ _ => rfl⟩
                      · simp only [hRemL, ↓reduceIte] at hStart
                        by_cases hMaxL : storedL.current_attempt = core.num.U64.MAX
                        · simp only [hMaxL, ↓reduceIte, world_clone_eq] at hStart
                          rw [← Result.ok_injective hStart]; exact ⟨rfl, rfl, hUp, fun _ _ => rfl⟩
                        · simp only [hMaxL, ↓reduceIte] at hStart
                          rcases bind_eq_ok hStart with ⟨_, _, hStart⟩
                          rcases bind_eq_ok hStart with ⟨b2, _, hStart⟩
                          cases b2 with
                          | true =>
                            rw [if_pos rfl, world_clone_eq] at hStart
                            rw [← Result.ok_injective hStart]; exact ⟨rfl, rfl, hUp, fun _ _ => rfl⟩
                          | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte, world_clone_eq, bind_tc_ok] at hStart
                            repeat (rcases bind_eq_ok hStart with ⟨_, _, hStart⟩)
                            rw [← Result.ok_injective hStart]
                            exact ⟨rfl, rfl, hUp, fun _ _ => rfl⟩
  | FinalizeFailure log fk =>
    unfold effect.handle_effect effect.handle_effect_finalize_failure at h
    cases hUp : world.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oLog, _, h⟩
      cases oLog with
      | none => simp at h
      | some rec =>
        rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨oEff, hGetEff, h⟩
        clear hGetEff
        cases oEff with
        | none => simp at h
        | some st =>
          cases st <;> simp at h
          case Acknowledged out =>
            cases hOut : out <;> simp [hOut] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨bRet, _, h⟩
            have hFinStep :
                ∃ wNext, effect.finalize_logical_failure world log fk = ok wNext ∧ dec.next = wNext := by
              cases bRet with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                rcases bind_eq_ok h with ⟨wNext, hFin, hRet⟩
                exact ⟨wNext, hFin, by rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]⟩
              | true =>
                simp only [↓reduceIte] at h
                by_cases hRem : rec.remaining_retries.val = 0
                · simp [hRem] at h
                  rcases bind_eq_ok h with ⟨wNext, hFin, hRet⟩
                  exact ⟨wNext, hFin, by rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]⟩
                · simp [hRem] at h
            rcases hFinStep with ⟨wNext, hFin, hNextEq⟩
            rw [hNextEq]
            unfold effect.finalize_logical_failure at hFin
            rcases bind_eq_ok hFin with ⟨oL, _, hFin⟩
            cases oL with
            | none => rw [world_clone_eq] at hFin; rw [← Result.ok_injective hFin]; exact ⟨rfl, rfl, hUp, fun _ _ => rfl⟩
            | some _ =>
              rcases bind_eq_ok hFin with ⟨_, _, hFin⟩
              rcases bind_eq_ok hFin with ⟨_, _, hFin⟩
              rcases bind_eq_ok hFin with ⟨b1, _, hFin⟩
              cases b1 with
              | true =>
                rw [if_pos rfl, world_clone_eq] at hFin
                rw [← Result.ok_injective hFin]; exact ⟨rfl, rfl, hUp, fun _ _ => rfl⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, world_clone_eq, bind_tc_ok] at hFin
                rcases bind_eq_ok hFin with ⟨_, _, hFin⟩
                rw [← Result.ok_injective hFin]
                exact ⟨rfl, rfl, hUp, fun _ _ => rfl⟩
  | RetireActivation act stop =>
    unfold effect.handle_effect terminal.handle_retire_activation at h
    cases hUp : world.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oExp, _, h⟩
      cases oExp with
      | none => simp at h
      | some _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨oSt, hGetSt, h⟩
        clear hGetSt
        cases oSt with
        | none => simp at h
        | some st =>
          cases st <;> simp at h
          case Acknowledged out =>
            cases hOut : out <;> simp [hOut] at h
            rcases bind_eq_ok h with ⟨oStopLog, _, h⟩
            cases oStopLog with
            | none => simp at h
            | some stopLog =>
              cases hOrig : stopLog.origin with
              | Maintenance _ => simp [hOrig] at h
              | Operation key =>
                simp only [hOrig] at h
                by_cases hAtt : stopLog.current_attempt.val = stop.attempt.val
                · rw [if_pos hAtt] at h
                  cases hStopCmd : stop.logical.command <;> simp [EffectId.command, hStopCmd] at h
                  rcases bind_eq_ok h with ⟨oActSt, hGetActSt, h⟩
                  clear hGetActSt
                  cases oActSt with
                  | none => simp at h
                  | some actSt =>
                    cases actSt <;> simp at h
                    case RetiredByStop _ =>
                      rcases bind_eq_ok h with ⟨_, _, h⟩
                      rcases if_not_err_eq_ok h with ⟨_, h⟩
                      rw [world_clone_eq, bind_tc_ok] at h
                      rw [← core.result.Result.Ok.inj (Result.ok_injective h)]
                      exact ⟨rfl, rfl, hUp, fun _ _ => rfl⟩
                    all_goals
                      rcases bind_eq_ok h with ⟨_, _, h⟩
                      rcases if_not_err_eq_ok h with ⟨_, h⟩
                      rcases bind_eq_ok h with ⟨oActLog, _, h⟩
                      cases oActLog with
                      | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
                      | some _ =>
                        simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                          bind_tc_ok] at h
                        rcases bind_eq_ok h with ⟨oRow, _, h⟩
                        cases oRow with
                        | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
                        | some row =>
                          simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                            bind_tc_ok] at h
                          cases hNs : row.net_slot with
                          | none => simp [hNs, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
                          | some _ =>
                            simp only [hNs, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                              bind_tc_ok] at h
                            rcases bind_eq_ok h with ⟨_, _, h⟩
                            rcases bind_eq_ok h with ⟨_, _, h⟩
                            rcases bind_eq_ok h with ⟨_, _, h⟩
                            rcases if_not_err_eq_ok h with ⟨_, h⟩
                            rcases bind_eq_ok h with ⟨_, _, h⟩
                            rcases bind_eq_ok h with ⟨_, _, h⟩
                            rcases if_err_eq_ok h with ⟨_, h⟩
                            rcases bind_eq_ok h with ⟨_, _, h⟩
                            rcases if_not_err_eq_ok h with ⟨_, h⟩
                            rcases if_not_err_eq_ok h with ⟨_, h⟩
                            rcases if_not_err_eq_ok h with ⟨_, h⟩
                            rw [world_clone_eq, bind_tc_ok] at h
                            rcases bind_eq_ok h with ⟨_, _, h⟩
                            rcases bind_eq_ok h with ⟨_, _, h⟩
                            rcases bind_eq_ok h with ⟨_, _, h⟩
                            rcases bind_eq_ok h with ⟨_, _, h⟩
                            rw [← core.result.Result.Ok.inj (Result.ok_injective h)]
                            exact ⟨rfl, rfl, hUp, fun _ _ => rfl⟩
                · rw [if_neg hAtt] at h; simp at h

@[qedup.proof of := HandleRequestCreateContract]
theorem handle_request_create_contract_proof : HandleRequestCreateContract := by
  refine ⟨?_, ?_⟩
  · intro world req hDown
    unfold request.handle request.handle_create
    simp [hDown]
  · intro world req dec h
    unfold request.handle request.handle_create at h
    cases hUp : world.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨bSb, hHasSb, h⟩
      rcases if_err_eq_ok h with ⟨hbSb, h⟩
      rw [hbSb] at hHasSb
      rcases bind_eq_ok h with ⟨bWs, hHasWs, h⟩
      rcases if_err_eq_ok h with ⟨hbWs, h⟩
      rw [hbWs] at hHasWs
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨np, hNp, h⟩
      rcases bind_eq_ok h with ⟨wNext, hBegin, hRet⟩
      have hOkDec : dec = {
        event := Event.AcceptCreate req.actor req.owner req.sandbox req.workspace
          req.file_policy np req.operation,
        next := wNext
      } := core.result.Result.Ok.inj (Result.ok_injective hRet).symm
      subst hOkDec
      unfold transition.begin_create at hBegin
      rw [world_clone_eq, bind_tc_ok] at hBegin
      rcases bind_eq_ok hBegin with ⟨next1, hRecId, hBegin⟩
      rcases bind_eq_ok hBegin with ⟨np', hNp', hBegin⟩
      have hNpEq : np' = np := Result.ok_injective (hNp'.symm.trans hNp)
      subst hNpEq
      rcases bind_eq_ok hBegin with ⟨_, _, hBegin⟩
      rcases bind_eq_ok hBegin with ⟨sSb, hPutSb, hBegin⟩
      rcases bind_eq_ok hBegin with ⟨w2, hStoreOp, hEnq⟩
      rcases store_new_operation_spec _ w2 _ _ _ hStoreOp with
        ⟨_, _, _, hW2Sb, hW2Vm, hW2Up⟩
      have hEP := enqueue_preserves w2 wNext _ hEnq
      have hNext1Vms : next1.vms = world.vms := by
        unfold maintenance.record_identity at hRecId
        cases hm : world.maintenance with
        | none =>
          rw [hm] at hRecId
          rw [← Result.ok_injective hRecId]
        | some st =>
          rw [hm] at hRecId
          rw [← Result.ok_injective hRecId]
      have hNext1Up : next1.controller_up = true := by
        unfold maintenance.record_identity at hRecId
        cases hm : world.maintenance with
        | none =>
          rw [hm] at hRecId
          rw [← Result.ok_injective hRecId]; exact hUp
        | some st =>
          rw [hm] at hRecId
          rw [← Result.ok_injective hRecId]; exact hUp
      let created : SandboxRecord := {
        owner := req.owner,
        phase := Phase.Starting,
        terminal := false,
        epoch := 1#u64,
        generation := 1#u64,
        current_vm := none,
        workspace := req.workspace,
        workspace_access := WorkspaceApiAccess.ManagedReadWrite,
        file_policy := req.file_policy,
        durable_snapshot := none,
        restore_from := none,
        net_slot := none,
        policy := np',
        desired := Authority.Closed,
        effective := Authority.Closed,
        current_operation := some {
          id := req.operation,
          epoch := 1#u64,
          kind := OperationKind.Create,
          status := OperationStatus.Pending
        }
      }
      have hCurCap : transition.current_capture wNext req.sandbox created = ok none := by
        unfold transition.current_capture
        simp [created, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
          OperationKind.read_discriminant, bind_tc_ok]
      exact ⟨next1, created, np', rfl, hHasSb, hHasWs, hRecId, hNp,
        by rw [hEP.2.1, hW2Vm, hNext1Vms],
        by rw [hEP.2.2.2.2.2.2.2, hW2Up, hNext1Up],
        by rw [hEP.1, hW2Sb]; exact hPutSb,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hCurCap, rfl⟩

end Proofs.Units.ControllerCore.CoreSteps
