import Qedup
import Proofs.Units.ControllerCore.CoreSteps.Contract
import Proofs.Units.ControllerCore.CoreSteps.StoreLemmas

/-!
# Proofs for `publication::handle_publication`, `capture::continuation`, and `recovery_monitor::handle_runtime`

Provides `@[qedup.proof]` witnesses for:
- `HandlePublicationContract`
- `PrepareOriginalContinueContract`
- `PublishOriginalContinuedContract`
- `HandleRuntimeContract`
-/

namespace Proofs.Units.ControllerCore.CoreSteps

open Aeneas Aeneas.Std Result
open Extracted.SandboxControllerCore
open Extracted.SandboxControllerCore.ids
open Extracted.SandboxControllerCore.model

/-! ## Helper lemmas for `publication` -/

private theorem update_operation_result_preserves (world next : World)
    (sb : SandboxId) (op : Operation) (res : OperationResult)
    (h : publication.update_operation_result world sb op res = ok next) :
    next.sandboxes = world.sandboxes ∧
    next.vms = world.vms ∧
    next.operation_plans = world.operation_plans ∧
    next.controller_up = world.controller_up := by
  unfold publication.update_operation_result at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨o, _, h⟩
  cases o with
  | none =>
    have hEq := Result.ok_injective h
    rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
  | some stored =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    have hEq := Result.ok_injective h
    rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem current_capture_preserved_by_sb_put
    (world next : World) (targetSb : SandboxId) (record updated : SandboxRecord)
    (hPlans : next.operation_plans = world.operation_plans)
    (hGetOldTarget : store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId
      world.sandboxes targetSb = ok (some record))
    (hPut : store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId
      world.sandboxes targetSb updated = ok next.sandboxes)
    (hSameEp : updated.epoch = record.epoch)
    (hSameGen : updated.generation = record.generation)
    (hSameOp :
      match record.current_operation, updated.current_operation with
      | none, none => True
      | some o1, some o2 => o2.id = o1.id ∧ o2.kind = o1.kind ∧ o2.epoch = o1.epoch
      | _, _ => False) :
    ∀ (sb : SandboxId) (oldRec newRec : SandboxRecord),
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb =
        ok (some oldRec) →
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId next.sandboxes sb =
        ok (some newRec) →
      transition.current_capture next sb newRec = transition.current_capture world sb oldRec := by
  intro sb oldRec newRec hOld hNew
  rw [current_capture_congr next world sb newRec hPlans]
  by_cases hEqSb : sb = targetSb
  · subst hEqSb
    have hOldEq : oldRec = record :=
      Option.some.inj (Result.ok_injective (hOld.symm.trans hGetOldTarget))
    subst hOldEq
    have hPutGet := store_get_put_same SandboxId.Insts.CoreCmpPartialEqSandboxId
      sandboxId_lawful_eq world.sandboxes next.sandboxes sb updated hPut
    have hNewEq : newRec = updated :=
      Option.some.inj (Result.ok_injective (hNew.symm.trans hPutGet))
    subst hNewEq
    unfold transition.current_capture
    rw [hSameEp, hSameGen]
    cases hOp1 : oldRec.current_operation with
    | none =>
      rw [hOp1] at hSameOp
      cases hOp2 : newRec.current_operation with
      | none => rfl
      | some _ => rw [hOp2] at hSameOp; exact False.elim hSameOp
    | some o1 =>
      rw [hOp1] at hSameOp
      cases hOp2 : newRec.current_operation with
      | none => rw [hOp2] at hSameOp; exact False.elim hSameOp
      | some o2 =>
        rw [hOp2] at hSameOp
        rcases hSameOp with ⟨hId, hKind, hEp⟩
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
          hId, hKind, hEp]
  · have hOther := store_get_put_other SandboxId.Insts.CoreCmpPartialEqSandboxId
      sandboxId_lawful_eq world.sandboxes next.sandboxes targetSb sb updated hEqSb hPut
    rw [hOther, hOld] at hNew
    have hRecEq : newRec = oldRec := Option.some.inj (Result.ok_injective hNew.symm)
    subst hRecEq
    rfl

private theorem handle_publish_running_preserves (world : World) (sb : SandboxId)
    (dec : publication.PublicationDecision)
    (h : publication.handle_publish_running world sb = ok (core.result.Result.Ok dec)) :
    world.controller_up = true ∧
    dec.next.vms = world.vms ∧
    dec.next.operation_plans = world.operation_plans ∧
    dec.next.controller_up = true ∧
    ∀ (s : SandboxId) (oldRec newRec : SandboxRecord),
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes s =
        ok (some oldRec) →
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId dec.next.sandboxes s =
        ok (some newRec) →
      transition.current_capture dec.next s newRec = transition.current_capture world s oldRec := by
  unfold publication.handle_publish_running at h
  cases hUp : world.controller_up with
  | false => simp [hUp] at h
  | true =>
    simp only [hUp, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨o, hGetSb, h⟩
    cases o with
    | none => simp at h
    | some record =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      cases hCvm : record.current_vm with
      | none => simp [hCvm] at h
      | some vmId =>
        simp only [hCvm] at h
        rcases bind_eq_ok h with ⟨oVm, _, h⟩
        cases oVm with
        | none => simp at h
        | some vm =>
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          by_cases hGen : vm.generation != record.generation
          · simp [hGen] at h
          · simp only [hGen, ↓reduceIte] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases if_err_eq_ok h with ⟨_, h⟩
            cases hNs : record.net_slot with
            | none => simp [hNs] at h
            | some slotId =>
              simp only [hNs] at h
              rcases bind_eq_ok h with ⟨oSlot, _, h⟩
              cases oSlot with
              | none => simp at h
              | some slot =>
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases if_err_eq_ok h with ⟨_, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases if_err_eq_ok h with ⟨_, h⟩
                by_cases hSGen : slot.generation != record.generation
                · simp [hSGen] at h
                · simp only [hSGen, ↓reduceIte] at h
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_not_err_eq_ok h with ⟨_, h⟩
                  cases hOp : record.current_operation with
                  | none => simp [hOp] at h
                  | some op =>
                    simp only [hOp] at h
                    rcases bind_eq_ok h with ⟨_, _, h⟩
                    rcases bind_eq_ok h with ⟨oLed, _, h⟩
                    cases oLed with
                    | none => simp at h
                    | some ledger =>
                      rcases bind_eq_ok h with ⟨_, _, h⟩
                      rcases if_err_eq_ok h with ⟨_, h⟩
                      rcases bind_eq_ok h with ⟨_, _, h⟩
                      rcases if_err_eq_ok h with ⟨_, h⟩
                      rcases if_err_eq_ok h with ⟨_, h⟩
                      rcases bind_eq_ok h with ⟨_, _, h⟩
                      rcases bind_eq_ok h with ⟨_, _, h⟩
                      rcases if_err_eq_ok h with ⟨_, h⟩
                      rcases bind_eq_ok h with ⟨wNext, hPub, hRet⟩
                      have hDecEq := Result.ok_injective (by simpa using hRet)
                      have hNextEq : dec.next = wNext := by
                        cases hDecEq; rfl
                      rw [hNextEq]
                      unfold publication.publish_running at hPub
                      rw [world_clone_eq, sandbox_record_clone_eq, net_slot_clone_eq] at hPub
                      simp only [hOp, bind_tc_ok] at hPub
                      rcases bind_eq_ok hPub with ⟨np, hnp, hPub⟩
                      rcases bind_eq_ok hPub with ⟨a, ha, hPub⟩
                      rcases bind_eq_ok hPub with ⟨sSl, _, hPub⟩
                      rcases bind_eq_ok hPub with ⟨sr, hsr, hPub⟩
                      rcases bind_eq_ok hPub with ⟨sSb, hPutSb, hPub⟩
                      have hPres := update_operation_result_preserves _ _ _ _ _ hPub
                      rcases hPres with ⟨hSbEq, hVmEq, hPlEq, hUpEq⟩
                      have hSrFields :
                          sr.epoch = record.epoch ∧
                          sr.generation = record.generation ∧
                          sr.current_operation =
                            some { op with status := OperationStatus.Succeeded } := by
                        rw [sandbox_record_clone_eq] at hsr
                        rw [(Result.ok_injective hsr).symm]
                        exact ⟨rfl, rfl, rfl⟩
                      refine ⟨rfl, hVmEq, hPlEq, by rw [hUpEq, hUp], ?_⟩
                      have hPutFinal :
                          store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId
                            world.sandboxes sb sr = ok wNext.sandboxes := by
                        rw [hSbEq]; exact hPutSb
                      exact current_capture_preserved_by_sb_put world wNext sb record sr
                        hPlEq hGetSb hPutFinal hSrFields.1 hSrFields.2.1
                        (by simp [hOp, hSrFields.2.2])

private theorem handle_publish_paused_preserves (world : World) (sb : SandboxId)
    (src : RestoreSource) (dec : publication.PublicationDecision)
    (h : publication.handle_publish_paused world sb src = ok (core.result.Result.Ok dec)) :
    world.controller_up = true ∧
    dec.next.vms = world.vms ∧
    dec.next.operation_plans = world.operation_plans ∧
    dec.next.controller_up = true ∧
    ∀ (s : SandboxId) (oldRec newRec : SandboxRecord),
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes s =
        ok (some oldRec) →
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId dec.next.sandboxes s =
        ok (some newRec) →
      transition.current_capture dec.next s newRec = transition.current_capture world s oldRec := by
  unfold publication.handle_publish_paused at h
  cases hUp : world.controller_up with
  | false => simp [hUp] at h
  | true =>
    simp only [hUp, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨o, hGetSb, h⟩
    cases o with
    | none => simp at h
    | some record =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨oSnap, _, h⟩
      cases oSnap with
      | none => simp at h
      | some snap =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases if_err_eq_ok h with ⟨_, h⟩
        by_cases hSG : snap.source_generation != record.generation
        · simp [hSG] at h
        · simp only [hSG, ↓reduceIte] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          rcases if_not_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          cases hCvm : record.current_vm with
          | none => simp [hCvm] at h
          | some _ =>
            simp only [hCvm] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases if_not_err_eq_ok h with ⟨_, h⟩
            cases hOp : record.current_operation with
            | none => simp [hOp] at h
            | some op =>
              simp only [hOp] at h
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
                rcases bind_eq_ok h with ⟨oPlan, _, h⟩
                cases oPlan with
                | none => simp at h
                | some _ =>
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨wNext, hPub, hRet⟩
                  have hDecEq := (Result.ok_injective hRet).symm
                  have hNextEq : dec.next = wNext := by
                    rw [core.result.Result.Ok.inj hDecEq]
                  rw [hNextEq]
                  unfold publication.publish_paused at hPub
                  rw [world_clone_eq, sandbox_record_clone_eq] at hPub
                  simp only [hOp, bind_tc_ok] at hPub
                  rcases bind_eq_ok hPub with ⟨a, ha, hPub⟩
                  have haEq : a = Authority.Paused sb src := by
                    simp [Authority.Insts.CoreCloneClone.clone,
                      SandboxId.Insts.CoreCloneClone.clone,
                      RestoreSource.Insts.CoreCloneClone.clone,
                      SnapshotId.Insts.CoreCloneClone.clone,
                      SnapshotManifestRef.Insts.CoreCloneClone.clone,
                      core.clone.impls.CloneU64.clone] at ha
                    exact ha.symm
                  subst haEq
                  rcases bind_eq_ok hPub with ⟨sr, hsr, hPub⟩
                  rw [sandbox_record_clone_eq] at hsr
                  have hsrEq : sr = {
                    record with
                    phase := Phase.Paused,
                    current_vm := none,
                    durable_snapshot := some src,
                    restore_from := none,
                    net_slot := none,
                    current_operation := some { op with status := OperationStatus.Succeeded },
                    desired := Authority.Paused sb src,
                    effective := Authority.Paused sb src
                  } := (Result.ok_injective hsr).symm
                  subst hsrEq
                  rcases bind_eq_ok hPub with ⟨sSb, hPutSb, hPub⟩
                  rcases update_operation_result_preserves _ _ _ _ _ hPub with
                    ⟨hSbEq, hVmEq, hPlEq, hUpEq⟩
                  refine ⟨rfl, hVmEq, hPlEq, by rw [hUpEq, hUp], ?_⟩
                  have hPutFinal :
                      store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId
                        world.sandboxes sb
                        {
                          record with
                          phase := Phase.Paused,
                          current_vm := none,
                          durable_snapshot := some src,
                          restore_from := none,
                          net_slot := none,
                          current_operation :=
                            some { op with status := OperationStatus.Succeeded },
                          desired := Authority.Paused sb src,
                          effective := Authority.Paused sb src
                        } = ok wNext.sandboxes := by
                    rw [hSbEq]; exact hPutSb
                  exact current_capture_preserved_by_sb_put world wNext sb record _
                    hPlEq hGetSb hPutFinal rfl rfl (by simp [hOp])

private theorem handle_publish_destroyed_preserves (world : World) (sb : SandboxId)
    (dec : publication.PublicationDecision)
    (h : publication.handle_publish_destroyed world sb = ok (core.result.Result.Ok dec)) :
    world.controller_up = true ∧
    dec.next.vms = world.vms ∧
    dec.next.operation_plans = world.operation_plans ∧
    dec.next.controller_up = true ∧
    ∀ (s : SandboxId) (oldRec newRec : SandboxRecord),
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes s =
        ok (some oldRec) →
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId dec.next.sandboxes s =
        ok (some newRec) →
      transition.current_capture dec.next s newRec = transition.current_capture world s oldRec := by
  unfold publication.handle_publish_destroyed at h
  cases hUp : world.controller_up with
  | false => simp [hUp] at h
  | true =>
    simp only [hUp, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨o, hGetSb, h⟩
    cases o with
    | none => simp at h
    | some record =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨bTermClosed, _, h⟩
      have hAfterFence :
          ∃ (rGuard : core.result.Result Unit publication.PublicationReject),
            (match rGuard with
             | core.result.Result.Ok _ =>
               do
                 let next ← publication.publish_destroyed world sb record
                 ok (core.result.Result.Ok
                   { event := publication.PublicationEvent.PublishDestroyed sb, next })
             | core.result.Result.Err e =>
               core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                 publication.PublicationDecision (core.convert.FromSame publication.PublicationReject)
                 (core.result.Result.Err e)) =
              ok (core.result.Result.Ok dec) := by
        cases bTermClosed with
        | true =>
          simp only [↓reduceIte] at h
          rcases bind_eq_ok h with ⟨r, _, h⟩
          cases r with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
          | Ok u =>
            exact ⟨core.result.Result.Ok u, by
              simpa [core.result.Result.Insts.CoreOpsTry.branch] using h⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_not_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨r, _, h⟩
          cases r with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
          | Ok u =>
            exact ⟨core.result.Result.Ok u, by
              simpa [core.result.Result.Insts.CoreOpsTry.branch] using h⟩
      rcases hAfterFence with ⟨rGuard, hRest⟩
      cases rGuard with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hRest
      | Ok _ =>
        dsimp only at hRest
        rcases bind_eq_ok hRest with ⟨wNext, hPub, hRet⟩
        have hNextEq : dec.next = wNext := by
          rw [core.result.Result.Ok.inj (Result.ok_injective hRet).symm]
        rw [hNextEq]
        unfold publication.publish_destroyed at hPub
        rw [world_clone_eq, sandbox_record_clone_eq] at hPub
        simp only [bind_tc_ok] at hPub
        cases hOp : record.current_operation with
        | none =>
          simp only [hOp, bind_tc_ok] at hPub
          rcases bind_eq_ok hPub with ⟨sr, hsr, hPub⟩
          rw [sandbox_record_clone_eq] at hsr
          have hsrEq : sr = {
            record with
            phase := Phase.Destroyed,
            terminal := true,
            current_vm := none,
            net_slot := none,
            desired := Authority.Closed,
            effective := Authority.Closed,
            current_operation := none
          } := (Result.ok_injective hsr).symm
          subst hsrEq
          rcases bind_eq_ok hPub with ⟨sSb, hPutSb, hPub⟩
          have hEq := (Result.ok_injective hPub).symm
          rw [hEq]
          refine ⟨rfl, rfl, rfl, hUp, ?_⟩
          exact current_capture_preserved_by_sb_put world _ sb record _
            rfl hGetSb hPutSb rfl rfl (by simp [hOp])
        | some op =>
          simp only [hOp, bind_tc_ok] at hPub
          rcases bind_eq_ok hPub with ⟨sr, hsr, hPub⟩
          rw [sandbox_record_clone_eq] at hsr
          have hsrEq : sr = {
            record with
            phase := Phase.Destroyed,
            terminal := true,
            current_vm := none,
            net_slot := none,
            desired := Authority.Closed,
            effective := Authority.Closed,
            current_operation := some { op with status := OperationStatus.Succeeded }
          } := (Result.ok_injective hsr).symm
          subst hsrEq
          rcases bind_eq_ok hPub with ⟨sSb, hPutSb, hPub⟩
          rcases update_operation_result_preserves _ _ _ _ _ hPub with
            ⟨hSbEq, hVmEq, hPlEq, hUpEq⟩
          refine ⟨rfl, hVmEq, hPlEq, by rw [hUpEq, hUp], ?_⟩
          have hPutFinal :
              store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId
                world.sandboxes sb
                {
                  record with
                  phase := Phase.Destroyed,
                  terminal := true,
                  current_vm := none,
                  net_slot := none,
                  desired := Authority.Closed,
                  effective := Authority.Closed,
                  current_operation :=
                    some { op with status := OperationStatus.Succeeded }
                } = ok wNext.sandboxes := by
            rw [hSbEq]; exact hPutSb
          exact current_capture_preserved_by_sb_put world wNext sb record _
            hPlEq hGetSb hPutFinal rfl rfl (by simp [hOp])

private theorem handle_publish_failure_preserves (world : World) (sb : SandboxId)
    (fk : FailureKind) (dec : publication.PublicationDecision)
    (h : publication.handle_publish_failure world sb fk = ok (core.result.Result.Ok dec)) :
    world.controller_up = true ∧
    dec.next.vms = world.vms ∧
    dec.next.operation_plans = world.operation_plans ∧
    dec.next.controller_up = true ∧
    ∀ (s : SandboxId) (oldRec newRec : SandboxRecord),
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes s =
        ok (some oldRec) →
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId dec.next.sandboxes s =
        ok (some newRec) →
      transition.current_capture dec.next s newRec = transition.current_capture world s oldRec := by
  unfold publication.handle_publish_failure at h
  cases hUp : world.controller_up with
  | false => simp [hUp] at h
  | true =>
    simp only [hUp, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨o, hGetSb, h⟩
    cases o with
    | none => simp at h
    | some record =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_not_err_eq_ok h with ⟨_, h⟩
      cases hOp : record.current_operation with
      | none => simp [hOp] at h
      | some op =>
        simp only [hOp] at h
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases if_not_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨oPlan, _, h⟩
        cases oPlan with
        | none => simp at h
        | some _ =>
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_not_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨oLed, _, h⟩
          cases oLed with
          | none => simp at h
          | some _ =>
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases if_err_eq_ok h with ⟨_, h⟩
            rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨wNext, hPub, hRet⟩
            have hNextEq : dec.next = wNext := by
              rw [core.result.Result.Ok.inj (Result.ok_injective hRet).symm]
            rw [hNextEq]
            unfold publication.publish_failure at hPub
            rw [world_clone_eq, sandbox_record_clone_eq] at hPub
            simp only [hOp, bind_tc_ok] at hPub
            rcases bind_eq_ok hPub with ⟨sr, hSr, hPub⟩
            rw [sandbox_record_clone_eq] at hSr
            have hSrEq : sr = {
              record with
              phase := Phase.Destroyed,
              terminal := true,
              current_vm := none,
              net_slot := none,
              desired := Authority.Closed,
              effective := Authority.Closed,
              current_operation := some { op with status := OperationStatus.Failed fk }
            } := (Result.ok_injective hSr).symm
            subst hSrEq
            rcases bind_eq_ok hPub with ⟨sSb, hPutSb, hPub⟩
            rcases update_operation_result_preserves _ _ _ _ _ hPub with
              ⟨hSbEq, hVmEq, hPlEq, hUpEq⟩
            refine ⟨rfl, hVmEq, hPlEq, by rw [hUpEq, hUp], ?_⟩
            have hPutFinal :
                store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId
                  world.sandboxes sb
                  {
                    record with
                    phase := Phase.Destroyed,
                    terminal := true,
                    current_vm := none,
                    net_slot := none,
                    desired := Authority.Closed,
                    effective := Authority.Closed,
                    current_operation :=
                      some { op with status := OperationStatus.Failed fk }
                  } = ok wNext.sandboxes := by
              rw [hSbEq]; exact hPutSb
            exact current_capture_preserved_by_sb_put world wNext sb record _
              hPlEq hGetSb hPutFinal rfl rfl (by simp [hOp])

@[qedup.proof of := HandlePublicationContract]
theorem handle_publication_contract_proof : HandlePublicationContract := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro world sb; rfl
  · intro world sb src; rfl
  · intro world sb; rfl
  · intro world sb fk; rfl
  · intro world input dec h
    cases input with
    | Running sb => exact handle_publish_running_preserves world sb dec h
    | Paused sb src => exact handle_publish_paused_preserves world sb src dec h
    | Destroyed sb => exact handle_publish_destroyed_preserves world sb dec h
    | Failed sb fk => exact handle_publish_failure_preserves world sb fk dec h

/-! ## Helper lemmas for `capture::continuation` -/

private theorem original_plan_ok_spec (world : World)
    (id : capture.continuation.OriginalContinueIdentity) (plan : OperationPlan)
    (h : capture.continuation.original_plan world id = ok (core.result.Result.Ok plan)) :
    ∃ row op,
      world.controller_up = true ∧
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes id.key.sandbox =
        ok (some row) ∧
      row.terminal = false ∧
      row.current_operation = some op ∧
      op.id = id.key.operation ∧
      op.kind = OperationKind.Pause ∧
      op.epoch = id.epoch ∧
      row.epoch = id.epoch ∧
      row.generation = id.generation ∧
      row.current_vm = some id.vm ∧
      store.Store.get OperationKey.Insts.CoreCmpPartialEqOperationKey
        world.operation_plans id.key = ok (some plan) ∧
      plan.key = id.key ∧
      plan.epoch = id.epoch ∧
      plan.generation = id.generation := by
  unfold capture.continuation.original_plan at h
  cases hUp : world.controller_up with
  | false => simp [hUp] at h
  | true =>
    simp only [hUp, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨oRow, hGetRow, h⟩
    cases oRow with
    | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
    | some row =>
      simp only [World.sandbox_record] at hGetRow
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        bind_tc_ok] at h
      rcases if_err_eq_ok h with ⟨hTerm, h⟩
      cases hOp : row.current_operation with
      | none => simp [hOp, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
      | some op =>
        simp only [hOp, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          bind_tc_ok] at h
        rcases bind_eq_ok h with ⟨bId, hbId, h⟩
        rcases if_err_eq_ok h with ⟨hIdFalse, h⟩
        have hOpIdEq : op.id = id.key.operation := by
          simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
            OperationId.Insts.CoreCmpPartialEqOperationId.eq, bind_tc_ok] at hbId
          by_contra hne
          have hB := (Result.ok_injective hbId).symm
          have hTrue : bId = true := by rw [hB]; simp [hne]
          rw [hTrue] at hIdFalse; cases hIdFalse
        rcases bind_eq_ok h with ⟨bKind, hbKind, h⟩
        rcases if_err_eq_ok h with ⟨hKindFalse, h⟩
        have hOpKind : op.kind = OperationKind.Pause := by
          by_contra hne
          have hTrue : bKind = true :=
            (opKind_ne_ok_iff op.kind OperationKind.Pause bKind hbKind).mpr hne
          rw [hTrue] at hKindFalse; cases hKindFalse
        by_cases hOpEp : op.epoch != id.epoch
        · simp [hOpEp] at h
        · simp only [hOpEp, ↓reduceIte] at h
          have hOpEpEq : op.epoch = id.epoch := UScalar.eq_of_val_eq (by simpa using hOpEp)
          by_cases hRowEp : row.epoch != id.epoch
          · simp [hRowEp] at h
          · simp only [hRowEp, ↓reduceIte] at h
            have hRowEpEq : row.epoch = id.epoch := UScalar.eq_of_val_eq (by simpa using hRowEp)
            by_cases hRowGen : row.generation != id.generation
            · simp [hRowGen] at h
            · simp only [hRowGen, ↓reduceIte] at h
              have hRowGenEq : row.generation = id.generation :=
                UScalar.eq_of_val_eq (by simpa using hRowGen)
              rcases bind_eq_ok h with ⟨bCvm, hbCvm, h⟩
              rcases if_err_eq_ok h with ⟨hCvmFalse, h⟩
              have hCvmEq : row.current_vm = some id.vm := by
                cases hcv : row.current_vm with
                | none =>
                  simp [hcv, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                    core.option.Option.Insts.CoreCmpPartialEqOption.eq, bind_tc_ok] at hbCvm
                  rw [hbCvm] at hCvmFalse; cases hCvmFalse
                | some v =>
                  simp [hcv, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                    core.option.Option.Insts.CoreCmpPartialEqOption.eq,
                    VmId.Insts.CoreCmpPartialEqVmId.eq, bind_tc_ok] at hbCvm
                  have : v = id.vm := by
                    by_contra hne
                    have hF : decide (v = id.vm) = false := decide_eq_false hne
                    rw [hF] at hbCvm
                    have hTrue : bCvm = true := by cases bCvm <;> simp at hbCvm ⊢
                    rw [hTrue] at hCvmFalse; cases hCvmFalse
                  rw [this]
              rcases bind_eq_ok h with ⟨oLed, _, h⟩
              cases oLed with
              | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
              | some ledger =>
                simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                  bind_tc_ok] at h
                rcases bind_eq_ok h with ⟨oPlan, hGetPlan, h⟩
                cases oPlan with
                | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
                | some plan' =>
                  simp only [World.operation_plan] at hGetPlan
                  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                    bind_tc_ok] at h
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨bKey, hbKey, h⟩
                  rcases if_err_eq_ok h with ⟨hKeyFalse, h⟩
                  have hKeyEq : plan'.key = id.key := by
                    by_contra hne
                    have : bKey = true := (opKey_ne_ok_iff plan'.key id.key bKey hbKey).mpr hne
                    rw [this] at hKeyFalse; cases hKeyFalse
                  by_cases hPEp : plan'.epoch != id.epoch
                  · simp [hPEp] at h
                  · simp only [hPEp, ↓reduceIte] at h
                    have hPEpEq : plan'.epoch = id.epoch :=
                      UScalar.eq_of_val_eq (by simpa using hPEp)
                    by_cases hPGen : plan'.generation != id.generation
                    · simp [hPGen] at h
                    · simp only [hPGen, ↓reduceIte] at h
                      have hPGenEq : plan'.generation = id.generation :=
                        UScalar.eq_of_val_eq (by simpa using hPGen)
                      rcases bind_eq_ok h with ⟨_, _, h⟩
                      rcases if_err_eq_ok h with ⟨_, h⟩
                      have hPlanEq : plan' = plan :=
                        core.result.Result.Ok.inj (Result.ok_injective h)
                      subst hPlanEq
                      exact ⟨row, op, rfl, hGetRow, hTerm, hOp, hOpIdEq, hOpKind,
                        hOpEpEq, hRowEpEq, hRowGenEq, hCvmEq, hGetPlan, hKeyEq, hPEpEq, hPGenEq⟩

private theorem compensating_ok_spec (world : World)
    (id : capture.continuation.OriginalContinueIdentity) (fk : FailureKind)
    (h : capture.continuation.compensating world id = ok (core.result.Result.Ok fk)) :
    ∃ row op,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes id.key.sandbox =
        ok (some row) ∧
      row.phase = Phase.Pausing ∧
      row.current_operation = some op ∧
      op.status = OperationStatus.Compensating fk := by
  unfold capture.continuation.compensating at h
  rcases bind_eq_ok h with ⟨oRow, hGetRow, h⟩
  cases oRow with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
  | some row =>
    simp only [World.sandbox_record] at hGetRow
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨bPh, hbPh, h⟩
    rcases if_err_eq_ok h with ⟨hPhFalse, h⟩
    have hPhase : row.phase = Phase.Pausing := by
      by_contra hne
      have : bPh = true := (phase_ne_ok_iff row.phase Phase.Pausing bPh hbPh).mpr hne
      rw [this] at hPhFalse; cases hPhFalse
    cases hOp : row.current_operation with
    | none => simp [hOp, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
    | some op =>
      simp only [hOp, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        bind_tc_ok] at h
      cases hSt : op.status with
      | Pending => simp [hSt] at h
      | OutcomeUnknown => simp [hSt] at h
      | Succeeded => simp [hSt] at h
      | Failed _ => simp [hSt] at h
      | Compensating f =>
        simp only [hSt] at h
        rcases bind_eq_ok h with ⟨oLed, _, h⟩
        cases oLed with
        | none => simp at h
        | some ledger =>
          cases hLr : ledger.result with
          | some _ => simp [hLr, core.option.Option.is_some] at h
          | none =>
            simp only [hLr, core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte] at h
            have hFkEq : f = fk := core.result.Result.Ok.inj (Result.ok_injective h)
            subst hFkEq
            exact ⟨row, op, hGetRow, hPhase, hOp, hSt⟩

private theorem retire_ended_seal_preserves (world next : World)
    (id : capture.continuation.OriginalContinueIdentity)
    (receipt : capture.continuation.CaptureWorkEndReceipt)
    (h : capture.continuation.retire_ended_seal world id receipt = ok next) :
    next.sandboxes = world.sandboxes ∧
    next.vms = world.vms ∧
    next.operation_plans = world.operation_plans ∧
    next.controller_up = world.controller_up := by
  unfold capture.continuation.retire_ended_seal at h
  rcases bind_eq_ok h with ⟨oSeal, _, h⟩
  cases oSeal with
  | none =>
    have hEq := Result.ok_injective h
    rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
  | some sl =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨o1, _, h⟩
    rcases bind_eq_ok h with ⟨b, _, h⟩
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hEq := Result.ok_injective h
      rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oLog, _, h⟩
      cases oLog with
      | none =>
        have hEq := Result.ok_injective h
        rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
      | some _ =>
        repeat (rcases bind_eq_ok h with ⟨_, _, h⟩)
        have hEq := Result.ok_injective h
        rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem list_allM_u8_ne_eq :
    ∀ (l1 l2 : List Std.U8),
      l1.length = l2.length →
      List.allM (fun (x, y) => do let b ← liftFun2 core.cmp.impls.PartialEqU8.ne x y; ok (decide ¬b = true))
        (List.zip l1 l2) = ok true →
      l1 = l2
  | [], [], _, _ => rfl
  | a :: xs, b :: ys, hLen, h => by
    simp only [List.zip_cons_cons, List.allM_cons] at h
    rcases bind_eq_ok h with ⟨b1, hb1, h⟩
    cases b1 with
    | false => simp [pure] at h
    | true =>
      simp only [↓reduceIte] at h
      have hAB : a = b := by
        unfold liftFun2 core.cmp.impls.PartialEqU8.ne at hb1
        simp only [bind_tc_ok] at hb1
        have hEq := (Result.ok_injective hb1).symm
        by_contra hne
        simp [hne] at hEq
      have hRest := list_allM_u8_ne_eq xs ys (by simpa using hLen) h
      rw [hAB, hRest]

private theorem array_u8_eq_of_eq_true {N : Std.Usize} (a b : Array Std.U8 N)
    (h : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok true) :
    a = b := by
  unfold core.array.equality.PartialEqArray.eq at h
  have hLen : a.val.length = b.val.length := by rw [a.property, b.property]
  have hLen' : a.length = b.length := by
    rw [show a.length = a.val.length from rfl, show b.length = b.val.length from rfl, hLen]
  simp only [hLen', ↓reduceIte] at h
  have hVal : a.val = b.val := list_allM_u8_ne_eq a.val b.val hLen h
  exact Aeneas.Std.Array.ext a b hVal

private theorem capture_seal_end_eq_of_eq_true
    (a b : capture.continuation.CaptureSealEnd)
    (h : capture.continuation.CaptureSealEnd.Insts.CoreCmpPartialEqCaptureSealEnd.eq a b = ok true) :
    a = b := by
  unfold capture.continuation.CaptureSealEnd.Insts.CoreCmpPartialEqCaptureSealEnd.eq at h
  cases a with | mk aa aw asnap am =>
  cases b with | mk ba bw bsnap bm =>
  simp only at h
  by_cases h1 : aa = ba
  · simp only [h1, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨b2, hb2, h⟩
    cases b2 with
    | false => simp at h
    | true =>
      simp only [↓reduceIte] at h
      rcases bind_eq_ok h with ⟨b3, hb3, h⟩
      cases b3 with
      | false => simp at h
      | true =>
        simp only [↓reduceIte] at h
        have h2 : aw = bw := by
          simp [ids.FsId.Insts.CoreCmpPartialEqFsId.eq] at hb2; exact hb2
        have h3 : asnap = bsnap := by
          simp [ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq] at hb3; exact hb3
        have h4 : am = bm := by
          cases am; cases bm
          simp [SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
            ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq] at h
          exact congrArg SnapshotManifestRef.mk h
        subst h1; subst h2; subst h3; subst h4; rfl
  · simp [h1] at h

private theorem capture_work_end_eq_of_eq_true
    (a b : capture.continuation.CaptureWorkEnd)
    (h : capture.continuation.CaptureWorkEnd.Insts.CoreCmpPartialEqCaptureWorkEnd.eq a b = ok true) :
    a = b := by
  unfold capture.continuation.CaptureWorkEnd.Insts.CoreCmpPartialEqCaptureWorkEnd.eq at h
  cases a <;> cases b <;>
    simp [capture.continuation.CaptureWorkEnd.read_discriminant] at h
  · rename_i x y
    cases x <;> cases y <;>
      simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq] at h
    · rfl
    · exact congrArg (capture.continuation.CaptureWorkEnd.NeverReleased ∘ some)
        (capture_seal_end_eq_of_eq_true _ _ h)
  · exact congrArg capture.continuation.CaptureWorkEnd.NoRequest
      (capture_seal_end_eq_of_eq_true _ _ h)
  · exact congrArg capture.continuation.CaptureWorkEnd.Returned
      (capture_seal_end_eq_of_eq_true _ _ h)

private theorem original_cont_ne_false_eq
    (a b : capture.continuation.OriginalContinuation)
    (h : core.cmp.PartialEq.ne.trait_default
      capture.continuation.OriginalContinuation.Insts.CoreCmpPartialEqOriginalContinuation
      a b = ok false) :
    a = b := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨bEq, hbEq, hNot⟩
  have hEqT : bEq = true := by
    have := (Result.ok_injective hNot).symm
    cases bEq <;> simp at this ⊢
  subst hEqT
  cases a with | mk avm arec =>
  cases b with | mk bvm brec =>
  cases arec with | mk aw ae aend =>
  cases brec with | mk bw be bend =>
  unfold capture.continuation.OriginalContinuation.Insts.CoreCmpPartialEqOriginalContinuation.eq at hbEq
  rcases bind_eq_ok hbEq with ⟨b1, hb1, hbEq⟩
  cases b1 with
  | false => simp at hbEq
  | true =>
    simp only [↓reduceIte] at hbEq
    have hVm : avm = bvm := by
      simp [VmId.Insts.CoreCmpPartialEqVmId.eq] at hb1; exact hb1
    unfold capture.continuation.CaptureWorkEndReceipt.Insts.CoreCmpPartialEqCaptureWorkEndReceipt.eq at hbEq
    rcases bind_eq_ok hbEq with ⟨b2, hb2, hbEq⟩
    cases b2 with
    | false => simp at hbEq
    | true =>
      simp only [↓reduceIte] at hbEq
      rcases bind_eq_ok hbEq with ⟨b3, hb3, hbEq⟩
      cases b3 with
      | false => simp at hbEq
      | true =>
        simp only [↓reduceIte] at hbEq
        rw [hVm, array_u8_eq_of_eq_true aw bw hb2,
          array_u8_eq_of_eq_true ae be hb3,
          capture_work_end_eq_of_eq_true aend bend hbEq]

private theorem prepare_revoked_spec (world : World)
    (id : capture.continuation.OriginalContinueIdentity)
    (receipt : capture.continuation.CaptureWorkEndReceipt)
    (dec : capture.continuation.CaptureDecision)
    (h : capture.continuation.prepare_revoked world id receipt =
      ok (core.result.Result.Ok dec)) :
    ∃ row hCap hCap',
      world.controller_up = true ∧
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes id.key.sandbox =
        ok (some row) ∧
      row.phase = Phase.Pausing ∧
      row.terminal = false ∧
      row.current_vm = some id.vm ∧
      dec.next.sandboxes = world.sandboxes ∧
      dec.next.vms = world.vms ∧
      dec.next.controller_up = true ∧
      transition.current_capture world id.key.sandbox row = ok (some hCap) ∧
      transition.current_capture dec.next id.key.sandbox row = ok (some hCap') ∧
      hCap'.original_continuation = some { vm := id.vm, end_receipt := receipt } ∧
      (capture.CaptureHandoff.may_reactivate_original hCap' = ok true ∨
       (dec.next = world ∧
        hCap' = hCap ∧
        hCap.commit = capture.CaptureCommit.NotRegistered ∧
        hCap.eligibility = capture.RestoreEligibility.Revoked ∧
        hCap.unload_source = false)) ∧
      dec.event = capture.continuation.CaptureEvent.PrepareOriginalContinue id := by
  unfold capture.continuation.prepare_revoked at h
  rcases bind_eq_ok h with ⟨rPlan, hPlan, h⟩
  cases rPlan with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
  | Ok plan =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
    rcases original_plan_ok_spec world id plan hPlan with
      ⟨row, op, hUp, hGetRow, hTerm, hOp, hOpId, hOpKind, hOpEp, hRowEp, hRowGen, hCvm,
       hGetPlan, hPlanKey, hPlanEp, hPlanGen⟩
    rcases bind_eq_ok h with ⟨rComp, hComp, h⟩
    cases rComp with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
    | Ok fk =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
      rcases compensating_ok_spec world id fk hComp with ⟨row', _, hGetRow', hPhase', _, _⟩
      have hRowEq : row' = row := Option.some.inj (Result.ok_injective (hGetRow'.symm.trans hGetRow))
      subst hRowEq
      cases hCapOpt : plan.capture with
      | none => simp [hCapOpt, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
      | some hCap =>
        simp only [hCapOpt, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          bind_tc_ok] at h
        have hCurCapOld : transition.current_capture world id.key.sandbox row' = ok (some hCap) := by
          have hKeyOp : ({ sandbox := id.key.sandbox, operation := op.id } : OperationKey) = id.key := by
            cases hK : id.key; simp only [hK] at hOpId; rw [hOpId]
          have := current_capture_of_plan world id.key.sandbox row' op plan hOp hOpKind
            (by rw [hOpEp, hRowEp]) (by rw [hKeyOp]; exact hGetPlan)
            (by rw [hKeyOp]; exact hPlanKey)
            (by rw [hPlanEp, hRowEp]) (by rw [hPlanGen, hRowGen])
          simpa [hCapOpt] using this
        rcases bind_eq_ok h with ⟨cc, hCc, h⟩
        have hCcEq : cc = hCap.commit := (Result.ok_injective hCc).symm
        subst hCcEq
        rcases bind_eq_ok h with ⟨bNotReg, hbNotReg, h⟩
        rcases if_err_eq_ok h with ⟨hNotRegF, h⟩
        have hCommit : hCap.commit = capture.CaptureCommit.NotRegistered := by
          by_contra hne
          have : bNotReg = true :=
            (captureCommit_ne_ok_iff hCap.commit capture.CaptureCommit.NotRegistered bNotReg hbNotReg).mpr hne
          rw [this] at hNotRegF; cases hNotRegF
        rcases bind_eq_ok h with ⟨re, hRe, h⟩
        have hReEq : re = hCap.eligibility := (Result.ok_injective hRe).symm
        subst hReEq
        rcases bind_eq_ok h with ⟨bRev, hbRev, h⟩
        rcases if_err_eq_ok h with ⟨hRevF, h⟩
        have hElig : hCap.eligibility = capture.RestoreEligibility.Revoked := by
          by_contra hne
          have : bRev = true :=
            (restoreEligibility_ne_ok_iff hCap.eligibility capture.RestoreEligibility.Revoked bRev hbRev).mpr hne
          rw [this] at hRevF; cases hRevF
        rcases bind_eq_ok h with ⟨bUnload, hbUnload, h⟩
        rcases if_err_eq_ok h with ⟨hUnloadF, h⟩
        have hUnloadEq : hCap.unload_source = false := by
          have : bUnload = hCap.unload_source := (Result.ok_injective hbUnload).symm
          rw [← this]; exact hUnloadF
        rcases bind_eq_ok h with ⟨oCont, hOCont, h⟩
        have hOContEq : oCont = hCap.original_continuation := (Result.ok_injective hOCont).symm
        subst hOContEq
        cases hCont : hCap.original_continuation with
        | some saved =>
          simp only [hCont] at h
          rcases bind_eq_ok h with ⟨bSaved, hbSaved, h⟩
          rcases if_err_eq_ok h with ⟨hSavedF, h⟩
          subst hSavedF
          have hSavedEq : saved = { vm := id.vm, end_receipt := receipt } :=
            original_cont_ne_false_eq saved { vm := id.vm, end_receipt := receipt } hbSaved
          rw [world_clone_eq, bind_tc_ok] at h
          have hOkDec : dec = {
            event := capture.continuation.CaptureEvent.PrepareOriginalContinue id,
            next := world
          } := core.result.Result.Ok.inj (Result.ok_injective h).symm
          subst hOkDec
          refine ⟨row', hCap, hCap, hUp, hGetRow, hPhase', hTerm, hCvm,
            rfl, rfl, hUp, hCurCapOld, hCurCapOld, ?_, ?_, rfl⟩
          · rw [hCont, hSavedEq]
          · exact Or.inr ⟨rfl, rfl, hCommit, hElig, hUnloadEq⟩
        | none =>
          simp only [hCont] at h
          rcases bind_eq_ok h with ⟨r3, _, h⟩
          cases r3 with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
            rcases bind_eq_ok h with ⟨r4, _, h⟩
            cases r4 with
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
              rcases bind_eq_ok h with ⟨r5, _, h⟩
              cases r5 with
              | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
              | Ok _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
                rw [world_clone_eq, operation_plan_clone_eq, bind_tc_ok] at h
                simp only [bind_tc_ok] at h
                rcases bind_eq_ok h with ⟨o1, hPrepCap, h⟩
                cases o1 with
                | none => simp [core.option.Option.is_none] at h
                | some hCap' =>
                  simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at h
                  rcases bind_eq_ok h with ⟨sPl, hPutPl, h⟩
                  rcases bind_eq_ok h with ⟨w1, hRetire, h⟩
                  rcases bind_eq_ok h with ⟨cmd, _, h⟩
                  rcases bind_eq_ok h with ⟨w2, hEnq, hRet⟩
                  have hOkDec : dec = {
                    event := capture.continuation.CaptureEvent.PrepareOriginalContinue id,
                    next := w2
                  } := core.result.Result.Ok.inj (Result.ok_injective hRet).symm
                  subst hOkDec
                  have hEnqP := enqueue_preserves w1 w2 cmd hEnq
                  have hRetP := retire_ended_seal_preserves
                    { world with operation_plans := sPl } w1 id receipt hRetire
                  have hCap'Fields :
                      hCap'.commit = capture.CaptureCommit.NotRegistered ∧
                      hCap'.eligibility = capture.RestoreEligibility.Revoked ∧
                      hCap'.capture_work = false ∧
                      hCap'.unload_source = false ∧
                      hCap'.original_continuation = some { vm := id.vm, end_receipt := receipt } ∧
                      hCap'.terminal_drain = none := by
                    unfold capture.CaptureHandoff.prepare_original_continuation at hPrepCap
                    rw [hCommit, hElig, hUnloadEq, hCont] at hPrepCap
                    cases hCw : hCap.capture_work with
                    | false =>
                      simp [hCw, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                        capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
                        capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq,
                        capture.CaptureCommit.read_discriminant,
                        capture.RestoreEligibility.read_discriminant, bind_tc_ok] at hPrepCap
                    | true =>
                      cases hTd : hCap.terminal_drain with
                      | some _ =>
                        simp [hCw, hTd, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                          capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
                          capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq,
                          capture.CaptureCommit.read_discriminant,
                          capture.RestoreEligibility.read_discriminant, bind_tc_ok] at hPrepCap
                      | none =>
                        simp [hCw, hTd, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                          capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
                          capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq,
                          capture.CaptureCommit.read_discriminant,
                          capture.RestoreEligibility.read_discriminant, bind_tc_ok] at hPrepCap
                        rw [← hPrepCap]
                        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                  rcases hCap'Fields with ⟨hC', hE', hW', hU', hO', hT'⟩
                  have hMayReact : capture.CaptureHandoff.may_reactivate_original hCap' = ok true := by
                    unfold capture.CaptureHandoff.may_reactivate_original
                    simp [hC', hE', hW', hU', hO', hT',
                      capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
                      capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq,
                      capture.CaptureCommit.read_discriminant,
                      capture.RestoreEligibility.read_discriminant]
                  have hCurCapNew :
                      transition.current_capture w2 id.key.sandbox row' = ok (some hCap') := by
                    rw [current_capture_congr w2 w1 _ _ hEnqP.2.2.2.2.1,
                      current_capture_congr w1 { world with operation_plans := sPl } _ _ hRetP.2.2.1]
                    have hGetPl' := store_get_put_same OperationKey.Insts.CoreCmpPartialEqOperationKey
                      operationKey_lawful_eq world.operation_plans sPl id.key
                      { plan with capture := some hCap' } hPutPl
                    have hKeyOp : ({ sandbox := id.key.sandbox, operation := op.id } : OperationKey) = id.key := by
                      cases hK : id.key; simp only [hK] at hOpId; rw [hOpId]
                    exact current_capture_of_plan { world with operation_plans := sPl }
                      id.key.sandbox row' op { plan with capture := some hCap' }
                      hOp hOpKind (by rw [hOpEp, hRowEp])
                      (by rw [hKeyOp]; exact hGetPl')
                      (by rw [hKeyOp]; exact hPlanKey)
                      (by rw [hPlanEp, hRowEp]) (by rw [hPlanGen, hRowGen])
                  refine ⟨row', hCap, hCap', hUp, hGetRow, hPhase', hTerm, hCvm,
                    by rw [hEnqP.1, hRetP.1],
                    by rw [hEnqP.2.1, hRetP.2.1],
                    by rw [hEnqP.2.2.2.2.2.2.2, hRetP.2.2.2, hUp],
                    hCurCapOld, hCurCapNew, hO', Or.inl hMayReact, rfl⟩

@[qedup.proof of := PrepareOriginalContinueContract]
theorem prepare_original_continue_contract_proof : PrepareOriginalContinueContract := by
  intro world id receipt dec h
  unfold capture.continuation.prepare_original_continue at h
  rcases bind_eq_ok h with ⟨rPlan, hPlan, h⟩
  cases rPlan with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
  | Ok plan =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
    rcases original_plan_ok_spec world id plan hPlan with
      ⟨row, op, hUp, hGetRow, hTerm, hOp, hOpId, hOpKind, hOpEp, hRowEp, hRowGen, hCvm,
       hGetPlan, hPlanKey, hPlanEp, hPlanGen⟩
    rcases bind_eq_ok h with ⟨oRow, hGetRow2, h⟩
    simp only [World.sandbox_record, hGetRow] at hGetRow2
    have hRowEq : oRow = some row := (Result.ok_injective hGetRow2).symm
    subst hRowEq
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_ok, hOp] at h
    cases hSt : op.status with
    | Pending | OutcomeUnknown =>
      simp only [hSt, bind_tc_ok, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨bPh, hbPh, h⟩
      rcases if_err_eq_ok h with ⟨hPhF, h⟩
      have hPhase : row.phase = Phase.Pausing := by
        by_contra hne
        have := (phase_ne_ok_iff row.phase Phase.Pausing bPh hbPh).mpr hne
        rw [this] at hPhF; cases hPhF
      cases hCapOpt : plan.capture with
      | none => simp [hCapOpt, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
      | some hCap =>
        simp only [hCapOpt, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          bind_tc_ok] at h
        rcases bind_eq_ok h with ⟨cc0, hCc0, h⟩
        have hCc0Eq : cc0 = hCap.commit := (Result.ok_injective hCc0).symm
        subst hCc0Eq
        rcases bind_eq_ok h with ⟨bNR0, hbNR0, h⟩
        rcases if_err_eq_ok h with ⟨hNR0F, h⟩
        have hHCommit : hCap.commit = capture.CaptureCommit.NotRegistered := by
          by_contra hne
          have := (captureCommit_ne_ok_iff hCap.commit capture.CaptureCommit.NotRegistered bNR0 hbNR0).mpr hne
          rw [this] at hNR0F; cases hNR0F
        rcases bind_eq_ok h with ⟨bAcc, hbAcc, h⟩
        rcases if_not_err_eq_ok h with ⟨hAccT, h⟩
        have hAccFields :
            hCap.eligibility = capture.RestoreEligibility.Capturing ∧
            hCap.capture_work = true ∧
            hCap.unload_source = false := by
          unfold capture.CaptureHandoff.accepts_registration at hbAcc
          cases hEl : hCap.eligibility <;>
            cases hCw : hCap.capture_work <;>
            cases hUs : hCap.unload_source <;>
            simp [hEl, hCw, hUs, hAccT,
              capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq,
              capture.RestoreEligibility.read_discriminant,
              core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
              capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
              capture.CaptureCommit.read_discriminant] at hbAcc
          exact ⟨rfl, rfl, rfl⟩
        rcases hAccFields with ⟨hHElig, hHCw, hHUs⟩
        rcases bind_eq_ok h with ⟨rSr, _, h⟩
        cases rSr with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
          rcases bind_eq_ok h with ⟨rEa, _, h⟩
          cases rEa with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
            rcases bind_eq_ok h with ⟨rSc, _, h⟩
            cases rSc with
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
              rcases bind_eq_ok h with ⟨rComp, hComp, h⟩
              cases rComp with
              | Err _ =>
                rcases bind_eq_ok h with ⟨r8, hr8, h⟩
                unfold core.result.Result.map_err at hr8
                rcases bind_eq_ok hr8 with ⟨e', _, hr8⟩
                have hr8Eq : r8 = core.result.Result.Err e' := (Result.ok_injective hr8).symm
                subst hr8Eq
                simp only [bind_tc_ok,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
                cases Result.ok_injective h
              | Ok compDec =>
                -- Unfold `handle_compensation` on `Pause`
                unfold request.handle_compensation at hComp
                simp only [hUp, ↓reduceIte, hGetRow, bind_tc_ok, hPhase, hTerm, hOp, hOpKind, hSt] at hComp
                rcases bind_eq_ok hComp with ⟨_, _, hComp⟩
                rcases bind_eq_ok hComp with ⟨oLed, _, hComp⟩
                cases oLed with
                | none => simp at hComp
                | some _ =>
                  rcases bind_eq_ok hComp with ⟨_, _, hComp⟩
                  rcases if_err_eq_ok hComp with ⟨_, hComp⟩
                  rcases bind_eq_ok hComp with ⟨_, _, hComp⟩
                  rcases if_err_eq_ok hComp with ⟨_, hComp⟩
                  rcases if_err_eq_ok hComp with ⟨_, hComp⟩
                  rcases bind_eq_ok hComp with ⟨bIsPause, hbIsPause, hComp⟩
                  have hIsPauseTrue : bIsPause = true :=
                    (opKind_eq_ok_iff OperationKind.Pause OperationKind.Pause bIsPause hbIsPause).mpr rfl
                  rw [hIsPauseTrue] at hComp
                  simp only [↓reduceIte] at hComp
                  rcases bind_eq_ok hComp with ⟨_, _, hComp⟩
                  rcases if_err_eq_ok hComp with ⟨_, hComp⟩
                  rcases bind_eq_ok hComp with ⟨_, _, hComp⟩
                  rcases if_not_err_eq_ok hComp with ⟨_, hComp⟩
                  rcases bind_eq_ok hComp with ⟨wComp, hBegin, hCompRet⟩
                  have hCompNextEq : compDec.next = wComp := by
                    have := core.result.Result.Ok.inj (Result.ok_injective hCompRet).symm
                    rw [this]
                  simp only [core.result.Result.map_err, bind_tc_ok] at h
                  rw [hCompNextEq] at h
                  unfold transition.begin_compensation at hBegin
                  rw [world_clone_eq, bind_tc_ok] at hBegin
                  simp only [hOpKind, OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
                    OperationKind.read_discriminant, ↓reduceIte, bind_tc_ok,
                    sandbox_record_clone_eq] at hBegin
                  rcases bind_eq_ok hBegin with ⟨sSb, hPutSb, hBegin⟩
                  simp only [transition.operation_key, bind_tc_ok] at hBegin
                  rcases bind_eq_ok hBegin with ⟨_, _, hBegin⟩
                  rcases bind_eq_ok hBegin with ⟨sOps, _, hBegin⟩
                  have hKeyEqOp : ({ sandbox := id.key.sandbox, operation := op.id } : OperationKey) = id.key := by
                    cases hK : id.key; simp only [hK] at hOpId; rw [hOpId]
                  simp only [hKeyEqOp, hGetPlan, bind_tc_ok, operation_plan_clone_eq, hCapOpt] at hBegin
                  rcases bind_eq_ok hBegin with ⟨oMid, hoMid, hBegin⟩
                  rcases bind_eq_ok hoMid with ⟨hMid, hOrdFail, hoMidEq⟩
                  have hoMidIs : oMid = some hMid := (Result.ok_injective hoMidEq).symm
                  subst hoMidIs
                  rcases bind_eq_ok hBegin with ⟨sPlMid, hPutPlMid, hBeginRet⟩
                  have hWCompEq := Result.ok_injective hBeginRet
                  rcases prepare_revoked_spec wComp id receipt dec h with
                    ⟨rowMid, hCapMid, hCap', _, hGetRowMid, _, _, _,
                     hDecSbEq, hDecVmEq, hDecUpEq, hCurMid, hCurNew, hOrigCont, hDisj, hEvt⟩
                  have hPutSb' :
                      store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId
                        world.sandboxes id.key.sandbox
                        {
                          row with
                          desired := Authority.Closed,
                          current_operation :=
                            some { op with status := OperationStatus.Compensating FailureKind.Cancelled }
                        } = ok wComp.sandboxes := by
                    rw [← hWCompEq, hPhase, hTerm, hOpKind]
                    exact hPutSb
                  have hRowMidEq :
                      rowMid = {
                        row with
                        desired := Authority.Closed,
                        current_operation :=
                          some { op with status := OperationStatus.Compensating FailureKind.Cancelled }
                      } := by
                    have hG := store_get_put_same SandboxId.Insts.CoreCmpPartialEqSandboxId
                      sandboxId_lawful_eq world.sandboxes wComp.sandboxes id.key.sandbox _ hPutSb'
                    exact Option.some.inj (Result.ok_injective (hGetRowMid.symm.trans hG))
                  subst hRowMidEq
                  have hCurOld : transition.current_capture world id.key.sandbox row = ok (some hCap) := by
                    have := current_capture_of_plan world id.key.sandbox row op plan hOp hOpKind
                      (by rw [hOpEp, hRowEp]) (by rw [hKeyEqOp]; exact hGetPlan)
                      (by rw [hKeyEqOp]; exact hPlanKey)
                      (by rw [hPlanEp, hRowEp]) (by rw [hPlanGen, hRowGen])
                    simpa [hCapOpt] using this
                  have hOrdExact : hMid = { hCap with eligibility := capture.RestoreEligibility.Revoked } := by
                    unfold capture.CaptureHandoff.ordinary_failure at hOrdFail
                    simp [hHCommit, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                      capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
                      capture.CaptureCommit.read_discriminant, bind_tc_ok] at hOrdFail
                    rw [hHCommit]; exact hOrdFail.symm
                  have hMayOrIdemp :
                      capture.CaptureHandoff.may_reactivate_original hCap' = ok true ∨
                      (dec.next = world ∧
                       hCap' = hCap ∧
                       hCap.commit = capture.CaptureCommit.NotRegistered ∧
                       hCap.eligibility = capture.RestoreEligibility.Revoked ∧
                       hCap.unload_source = false) ∨
                      (hCap.commit = capture.CaptureCommit.NotRegistered ∧
                       hCap.eligibility = capture.RestoreEligibility.Capturing ∧
                       hCap.capture_work = true ∧
                       hCap.unload_source = false ∧
                       hCap.original_continuation = some { vm := id.vm, end_receipt := receipt } ∧
                       hCap'.commit = capture.CaptureCommit.NotRegistered ∧
                       hCap'.eligibility = capture.RestoreEligibility.Revoked ∧
                       hCap'.unload_source = false ∧
                       hCap'.capture_work = hCap.capture_work ∧
                       hCap'.terminal_drain = hCap.terminal_drain ∧
                       (∃ oldOp, row.current_operation = some oldOp ∧
                         (oldOp.status = OperationStatus.Pending ∨ oldOp.status = OperationStatus.OutcomeUnknown) ∧
                         { row with
                           desired := Authority.Closed,
                           current_operation :=
                             some { op with status := OperationStatus.Compensating FailureKind.Cancelled }
                         }.current_operation =
                           some { oldOp with status := OperationStatus.Compensating FailureKind.Cancelled })) := by
                    rcases hDisj with hMay | ⟨_, hCap'Eq, hCMid, hEMid, hUMid⟩
                    · exact Or.inl hMay
                    · have hGetPlMid := store_get_put_same
                        OperationKey.Insts.CoreCmpPartialEqOperationKey operationKey_lawful_eq
                        world.operation_plans sPlMid id.key { plan with capture := some hMid } hPutPlMid
                      have hWCompPl : wComp.operation_plans = sPlMid := by rw [← hWCompEq]
                      rcases current_capture_some_spec wComp id.key.sandbox _ hCapMid hCurMid with
                        ⟨opMid', planMid', hOpMid', _, _, hGPM', _, _, _, hCapMidEq⟩
                      simp only at hOpMid'
                      have hOpMidEq : opMid' =
                          { op with status := OperationStatus.Compensating FailureKind.Cancelled } :=
                        Option.some.inj hOpMid'.symm
                      subst hOpMidEq
                      rw [hWCompPl, hKeyEqOp, hGetPlMid] at hGPM'
                      have hPMidEq : planMid' = { plan with capture := some hMid } :=
                        Option.some.inj (Result.ok_injective hGPM'.symm)
                      subst hPMidEq
                      simp only at hCapMidEq
                      have hCapMidIsHMid : hCapMid = hMid := (Option.some.inj hCapMidEq).symm
                      subst hCapMidIsHMid
                      subst hCap'Eq
                      have hOrigEq : hCap.original_continuation =
                          some { vm := id.vm, end_receipt := receipt } := by
                        simpa [hOrdExact] using hOrigCont
                      have hStDisj :
                          op.status = OperationStatus.Pending ∨
                          op.status = OperationStatus.OutcomeUnknown := by
                        first | exact Or.inl hSt | exact Or.inr hSt
                      exact Or.inr (Or.inr ⟨hHCommit, hHElig, hHCw, hHUs, hOrigEq,
                        hCMid, hEMid, hUMid, by simp [hOrdExact], by simp [hOrdExact],
                        ⟨op, hOp, hStDisj, rfl⟩⟩)
                  refine ⟨row,
                    {
                      row with
                      desired := Authority.Closed,
                      current_operation :=
                        some { op with status := OperationStatus.Compensating FailureKind.Cancelled }
                    },
                    hCap, hCap', hUp, hGetRow, hPhase, hTerm, hCvm,
                    by rw [hDecVmEq, ← hWCompEq], hDecUpEq,
                    by rw [hDecSbEq]; exact hPutSb',
                    hPhase, hTerm, hCvm, rfl, hCurOld, hCurNew, hOrigCont, hMayOrIdemp, hEvt⟩
    | Compensating _ | Succeeded | Failed _ =>
      simp only [hSt, bind_tc_ok, Bool.false_eq_true, ↓reduceIte] at h
      rcases prepare_revoked_spec world id receipt dec h with
        ⟨row', hCap, hCap', hUp', hGetRow', hPhase', hTerm', hCvm',
         hDecSbEq, hDecVmEq, hDecUpEq, hCurOld, hCurNew, hOrigCont, hDisj, hEvt⟩
      have hRowEq : row' = row := Option.some.inj (Result.ok_injective (hGetRow'.symm.trans hGetRow))
      subst row'
      have hPutSelf :
          store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId
            world.sandboxes id.key.sandbox row = ok world.sandboxes :=
        store_put_self SandboxId.Insts.CoreCmpPartialEqSandboxId sandboxId_lawful_eq
          world.sandboxes id.key.sandbox row hGetRow
      exact ⟨row, row, hCap, hCap', hUp', hGetRow', hPhase', hTerm', hCvm',
        hDecVmEq, hDecUpEq, by rw [hDecSbEq]; exact hPutSelf,
        hPhase', hTerm', hCvm', rfl, hCurOld, hCurNew, hOrigCont,
        hDisj.elim Or.inl (fun h2 => Or.inr (Or.inl h2)), hEvt⟩

@[qedup.proof of := PublishOriginalContinuedContract]
theorem publish_original_continued_contract_proof : PublishOriginalContinuedContract := by
  intro world id dec h
  unfold capture.continuation.publish_original_continued at h
  rcases bind_eq_ok h with ⟨rPlan, hPlan, h⟩
  cases rPlan with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
  | Ok plan =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
    rcases original_plan_ok_spec world id plan hPlan with
      ⟨row, op, hUp, hGetRow, hTerm, hOp, hOpId, hOpKind, hOpEp, hRowEp, hRowGen, hCvm,
       hGetPlan, hPlanKey, hPlanEp, hPlanGen⟩
    rcases bind_eq_ok h with ⟨bPrep, _, h⟩
    cases bPrep with
    | false => simp at h
    | true =>
      simp only [↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oRow, hGetRow2, h⟩
      simp only [World.sandbox_record, hGetRow] at hGetRow2
      have hRowEq : oRow = some row := (Result.ok_injective hGetRow2).symm
      subst hRowEq
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨bRun, hbRun, h⟩
      have hRunIff := phase_eq_ok_iff row.phase Phase.Running bRun hbRun
      cases bRun with
      | true =>
        have hRunning : row.phase = Phase.Running := hRunIff.mp rfl
        simp only [↓reduceIte] at h
        simp only [hOp, bind_tc_ok] at h
        cases hSt : op.status with
        | Failed fk =>
          simp only [hSt, bind_tc_ok, ↓reduceIte] at h
          rcases bind_eq_ok h with ⟨⟨_, b2⟩, hb2, h⟩
          have hb2Eq : b2 = true := congrArg Prod.snd (Result.ok_injective hb2).symm
          subst hb2Eq
          simp only [↓reduceIte, world_clone_eq, bind_tc_ok] at h
          have hOkDec : dec = {
            event := capture.continuation.CaptureEvent.PublishOriginalContinued id,
            next := world
          } := core.result.Result.Ok.inj (Result.ok_injective h).symm
          subst hOkDec
          refine ⟨row, row, fk, hUp, hGetRow, hTerm, hCvm, rfl, hUp, ?_,
            hRunning, hTerm, hCvm, rfl, ⟨op, hOp, hSt⟩, Or.inl ⟨hRunning, rfl⟩, rfl⟩
          exact store_put_self SandboxId.Insts.CoreCmpPartialEqSandboxId sandboxId_lawful_eq
            world.sandboxes id.key.sandbox row hGetRow
        | Pending | OutcomeUnknown | Compensating _ | Succeeded =>
          simp only [hSt, bind_tc_ok] at h
          rcases bind_eq_ok h with ⟨⟨_, b2⟩, hb2, h⟩
          have hb2Eq : b2 = false := congrArg Prod.snd (Result.ok_injective hb2).symm
          subst hb2Eq
          rcases bind_eq_ok h with ⟨rComp, hComp, h⟩
          cases rComp with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok] at h
            cases Result.ok_injective h
          | Ok fk =>
            rcases compensating_ok_spec world id fk hComp with ⟨row', _, hGetRow', hPhase', _, _⟩
            have hSame := Option.some.inj (Result.ok_injective (hGetRow'.symm.trans hGetRow))
            subst hSame
            rw [hRunning] at hPhase'; cases hPhase'
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨rComp, hComp, h⟩
        cases rComp with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
        | Ok fk =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
          rcases compensating_ok_spec world id fk hComp with ⟨row', op', hGetRow', hPausing, hOp', hSt'⟩
          have hSame := Option.some.inj (Result.ok_injective (hGetRow'.symm.trans hGetRow))
          subst hSame
          rw [hOp] at hOp'
          have hOpEq := Option.some.inj hOp'; subst hOpEq
          rcases bind_eq_ok h with ⟨rSr, _, h⟩
          cases rSr with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨r4, _, h⟩
            cases r4 with
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
              rcases bind_eq_ok h with ⟨r5, _, h⟩
              cases r5 with
              | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
              | Ok _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
                rcases bind_eq_ok h with ⟨vmExec, hVmExec, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases if_err_eq_ok h with ⟨_, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases if_err_eq_ok h with ⟨_, h⟩
                rcases if_not_err_eq_ok h with ⟨hVmExecTrue, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases if_not_err_eq_ok h with ⟨_, h⟩
                unfold capture.continuation.vm_is_executing at hVmExec
                rcases bind_eq_ok hVmExec with ⟨oVm, hGetVm, hVmExec⟩
                cases oVm with
                | none => rw [hVmExecTrue] at hVmExec; simp at hVmExec
                | some vm =>
                  simp only [World.vm_record] at hGetVm
                  have hVmSt : vm.status = VmStatus.Executing := by
                    rw [hVmExecTrue] at hVmExec
                    exact (vmStatus_eq_ok_iff vm.status VmStatus.Executing true hVmExec).mp rfl
                  rw [world_clone_eq, sandbox_record_clone_eq, bind_tc_ok] at h
                  cases hNs : row'.net_slot with
                  | none => simp [hNs, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
                  | some slotId =>
                    simp only [hNs, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                      bind_tc_ok] at h
                    rcases bind_eq_ok h with ⟨oSlot, _, h⟩
                    cases oSlot with
                    | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
                    | some slot =>
                      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                        bind_tc_ok, net_slot_clone_eq] at h
                      rcases bind_eq_ok h with ⟨oLed, _, h⟩
                      cases oLed with
                      | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
                      | some ledger =>
                        simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                          bind_tc_ok, operation_ledger_record_clone_eq] at h
                        rcases bind_eq_ok h with ⟨_, _, h⟩
                        rcases bind_eq_ok h with ⟨_, _, h⟩
                        rcases bind_eq_ok h with ⟨_, _, h⟩
                        rcases bind_eq_ok h with ⟨_, _, h⟩
                        rcases bind_eq_ok h with ⟨sSb, hPutSb, hRet⟩
                        have hOkDec : dec = {
                          event := capture.continuation.CaptureEvent.PublishOriginalContinued id,
                          next := _
                        } := core.result.Result.Ok.inj (Result.ok_injective hRet).symm
                        subst hOkDec
                        exact ⟨row', _, fk, hUp, hGetRow, hTerm, hCvm, rfl, hUp, hPutSb,
                          rfl, hTerm, hCvm, rfl,
                          ⟨{ ledger.operation with status := OperationStatus.Failed fk }, rfl, rfl⟩,
                          Or.inr ⟨hPausing, vm, hGetVm, hVmSt⟩, rfl⟩

/-! ## `recovery_monitor::handle_runtime` -/

@[qedup.proof of := HandleRuntimeContract]
theorem handle_runtime_contract_proof : HandleRuntimeContract := by
  refine ⟨?_, ?_, ?_⟩
  · intro world dec
    unfold recovery_monitor.handle_runtime recovery_monitor.handle_controller_crash
    cases hUp : world.controller_up with
    | false =>
      simp
    | true =>
      simp only [↓reduceIte, world_clone_eq, bind_tc_ok]
      constructor
      · intro h
        have hDec := core.result.Result.Ok.inj (Result.ok_injective h).symm
        subst hDec
        exact ⟨trivial, rfl, rfl⟩
      · rintro ⟨_, hEv, hNext⟩
        cases dec
        simp only at hEv hNext
        subst hEv; subst hNext; rfl
  · intro world dec
    unfold recovery_monitor.handle_runtime recovery_monitor.handle_controller_recover
    cases hUp : world.controller_up with
    | true =>
      simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, world_clone_eq, bind_tc_ok]
      constructor
      · intro h
        have hDec := core.result.Result.Ok.inj (Result.ok_injective h).symm
        subst hDec
        exact ⟨trivial, rfl, rfl⟩
      · rintro ⟨_, hEv, hNext⟩
        cases dec
        simp only at hEv hNext
        subst hEv; subst hNext; rfl
  · intro world eff dec
    unfold recovery_monitor.handle_runtime recovery_monitor.handle_duplicate_or_late_delivery
    dsimp only
    constructor
    · intro h
      rcases bind_eq_ok h with ⟨b, hb, h⟩
      cases b with
      | false => simp at h
      | true =>
        simp only [↓reduceIte, world_clone_eq, bind_tc_ok] at h
        have hDec := core.result.Result.Ok.inj (Result.ok_injective h).symm
        subst hDec
        exact ⟨hb, rfl, rfl⟩
    · rintro ⟨hContains, hEv, hNext⟩
      rw [hContains, bind_tc_ok]
      simp only [↓reduceIte, world_clone_eq, bind_tc_ok]
      cases dec
      simp only at hEv hNext
      subst hEv; subst hNext; rfl

end Proofs.Units.ControllerCore.CoreSteps
