import Qedup
import Aeneas
import Extracted.SandboxControllerCore.Types
import Extracted.SandboxControllerCore.Funs
import Extracted.SandproofControllerService.Types
import Extracted.SandproofControllerService.Funs
import Proofs.Properties.ExternalBridgeEquiv
import Proofs.Units.ControllerService.CoordinatorFlow.Proof.CoordinatorFlow
import Proofs.Units.ControllerService.CrashDispatch.Proof.CrashDispatch

/-!
# Cross-Crate Alignment: `transition::begin_pause` vs Coordinator Stuttering & Crash Dispatch

Directly executes `Extracted.SandboxControllerCore.transition.begin_pause` (which enqueues
`InstallFence { terminal := false }` and `FreezeVm`), projects every newly enqueued command
via `ExternalBridgeEquiv.toSvcCommand`, and proves that in `(Phase.Pausing,
sandbox_terminal = false, capture_commit ≠ some Registered)`:
1. `classify_command_barrier` returns `ok CommandBarrierClass.CoalesceStutteringStep`
   (and never `RejectInvalid`).
2. `classify_crash_dispatch_route` returns `ok CrashDispatchRoute.ObserveOnly` when
   `physical_observed = true`, and satisfies `isValidLifecyclePhase`, `isProgressRoute`, and
   `≠ RejectInvalid` on every actionable crash state.
-/

namespace Proofs.Properties.PauseDispatchAlignment

open Aeneas Aeneas.Std Result
open Proofs.Properties.ExternalBridgeEquiv
open Proofs.Units.ControllerService.CoordinatorFlow
open Proofs.Units.ControllerService.CrashDispatch

private abbrev CoreWorld := Extracted.SandboxControllerCore.model.World
private abbrev CoreSandboxId := Extracted.SandboxControllerCore.ids.SandboxId
private abbrev CoreSandboxRecord := Extracted.SandboxControllerCore.model.SandboxRecord
private abbrev CoreOperationId := Extracted.SandboxControllerCore.ids.OperationId
private abbrev CoreVmId := Extracted.SandboxControllerCore.ids.VmId
private abbrev CoreCommand := Extracted.SandboxControllerCore.model.Command
private abbrev CoreEffectId := Extracted.SandboxControllerCore.model.EffectId

private theorem vec_push_eq_ok {α : Type} (v : alloc.vec.Vec α) (x : α) (out : alloc.vec.Vec α)
    (h : alloc.vec.Vec.push v x = ok out) :
    out.val = v.val ++ [x] := by
  have hOrig := h
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split_ifs at h with hcap
  · have hlt : v.val.length < Usize.max := by
      have hU32 : U32.max ≤ Usize.max := by scalar_tac
      cases hOr : decide (v.val.length + 1 ≤ U32.max)
      · simp only [hOr, Bool.false_or, decide_eq_true_eq] at hcap
        omega
      · have hle32 : v.val.length + 1 ≤ U32.max := of_decide_eq_true hOr
        omega
    have hspec := alloc.vec.Vec.push_spec v x (by simpa [alloc.vec.Vec.length] using hlt)
    rw [hOrig] at hspec
    simpa [WP.spec_ok] using hspec
  · simp [fail] at h

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (m >>= f) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  refine Result.cases (motive := fun m => (m >>= f) = ok b → ∃ a, m = ok a ∧ f a = ok b) m ?_ ?_ ?_ h
  · intro a ha
    exact ⟨a, rfl, by simpa [Bind.bind] using ha⟩
  · intro i k hk
    simp only [Bind.bind, bind_vis] at hk
    exact absurd hk vis_not_ok
  · intro hd
    simp only [Bind.bind, bind_div] at hd
    exact absurd hd div_not_ok

private theorem effect_id_clone_eq (e : CoreEffectId) :
    Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCloneClone.clone e = ok e := by
  have hEp : ∀ ep : Extracted.SandboxControllerCore.model.Endpoint,
      Extracted.SandboxControllerCore.model.Endpoint.Insts.CoreCloneClone.clone ep = ok ep := by
    intro ep
    cases ep with
    | mk a p pr po =>
      cases pr <;>
        simp [Extracted.SandboxControllerCore.model.Endpoint.Insts.CoreCloneClone.clone,
          alloc.string.String.Insts.CoreCloneClone.clone,
          core.clone.impls.CloneU64.clone,
          Extracted.SandboxControllerCore.model.Protocol.Insts.CoreCloneClone.clone,
          lift, bind_tc_ok]
  have hPol : ∀ pol : Extracted.SandboxControllerCore.model.NetworkPolicy,
      Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCloneClone.clone pol = ok pol := by
    intro pol
    cases pol with
    | DenyAll => rfl
    | StaticAllowlist v =>
      unfold Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCloneClone.clone
      dsimp only
      unfold alloc.vec.CloneVec.clone
      obtain ⟨s', hs', hEq⟩ := Aeneas.Std.WP.spec_imp_exists
        (Slice.clone_spec (s := v.slice) (fun x _ => hEp x))
      rw [hs', bind_tc_ok, ← hEq, bind_tc_ok]
    | Ipv4 b v1 v2 =>
      have hCidr : ∀ c : Extracted.SandboxControllerCore.model.Ipv4Cidr,
          Extracted.SandboxControllerCore.model.Ipv4Cidr.Insts.CoreCloneClone.clone c = ok c :=
        fun _ => rfl
      unfold Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCloneClone.clone
      dsimp only
      unfold alloc.vec.CloneVec.clone
      obtain ⟨s1', hs1', hEq1⟩ := Aeneas.Std.WP.spec_imp_exists
        (Slice.clone_spec (s := v1.slice) (fun c _ => hCidr c))
      obtain ⟨s2', hs2', hEq2⟩ := Aeneas.Std.WP.spec_imp_exists
        (Slice.clone_spec (s := v2.slice) (fun c _ => hCidr c))
      rw [hs1', bind_tc_ok, hs2', bind_tc_ok, ← hEq1, ← hEq2]
      simp [core.clone.impls.CloneBool.clone, lift, bind_tc_ok]
  have hCmd : ∀ c : CoreCommand,
      Extracted.SandboxControllerCore.model.Command.Insts.CoreCloneClone.clone c = ok c := by
    intro c
    cases c <;>
      simp [Extracted.SandboxControllerCore.model.Command.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.FilePolicyRef.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCloneClone.clone,
        core.clone.impls.CloneU64.clone, hPol, lift, bind_tc_ok]
    rename_i src
    cases src <;>
      simp [core.option.Option.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCloneClone.clone,
        bind_tc_ok]
  cases e with
  | mk log att =>
    cases log with
    | mk cmd =>
      simp [Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCloneClone.clone,
        hCmd, core.clone.impls.CloneU64.clone, lift, bind_tc_ok]

private theorem command_clone_eq (c : CoreCommand) :
    Extracted.SandboxControllerCore.model.Command.Insts.CoreCloneClone.clone c = ok c := by
  have hEff := effect_id_clone_eq ⟨⟨c⟩, 0#u64⟩
  unfold Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCloneClone.clone at hEff
  unfold Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCloneClone.clone at hEff
  rcases bind_eq_ok hEff with ⟨l, hl, hRest⟩
  rcases bind_eq_ok hl with ⟨c', hc', hlEq⟩
  simp only [ok.injEq] at hlEq
  subst hlEq
  simp only [core.clone.impls.CloneU64.clone, lift, bind_tc_ok, ok.injEq] at hRest
  cases hRest
  exact hc'

private theorem insert_unique_loop1_mem
    {T : Type} (inst : core.clone.Clone T)
    (hClone : ∀ x : T, inst.clone x = ok x)
    (values acc : alloc.vec.Vec T)
    (idx : Std.Usize) (out : alloc.vec.Vec T)
    (h : Extracted.SandboxControllerCore.transition.insert_unique_loop1 inst values acc idx = ok out) :
    ∀ x ∈ out.val, x ∈ acc.val ∨ x ∈ values.val := by
  have hDone : ∀ (a : alloc.vec.Vec T) (i : Std.Usize),
      ¬(i < alloc.vec.Vec.len values) →
      Extracted.SandboxControllerCore.transition.insert_unique_loop1 inst values a i = ok out →
      out = a := by
    intro a i hNotLt hL
    unfold Extracted.SandboxControllerCore.transition.insert_unique_loop1 at hL
    rw [loop] at hL
    simp only [Extracted.SandboxControllerCore.transition.insert_unique_loop1.body,
      hNotLt, ↓reduceIte] at hL
    rcases bind_eq_ok hL with ⟨cf, hCf, hRest⟩
    have hCfEq : cf = ControlFlow.done a := (Result.ok_injective hCf).symm
    rw [hCfEq] at hRest
    exact (Result.ok_injective hRest).symm
  induction n : values.val.length - idx.val generalizing acc idx with
  | zero =>
    by_cases hLt : idx < alloc.vec.Vec.len values
    · have : idx.val < values.val.length := by scalar_tac
      omega
    · rw [hDone acc idx hLt h]
      intro x hx
      exact Or.inl hx
  | succ k ih =>
    by_cases hLt : idx < alloc.vec.Vec.len values
    · have hIdxLt : idx.val < values.val.length := by scalar_tac
      have hBound : idx.val < values.length := by
        simpa [alloc.vec.Vec.length] using hIdxLt
      unfold Extracted.SandboxControllerCore.transition.insert_unique_loop1 at h
      rw [loop] at h
      simp only [Extracted.SandboxControllerCore.transition.insert_unique_loop1.body,
        hLt, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨cf, hBody, hNext⟩
      obtain ⟨elem, hElemEq, hElemVal⟩ :=
        Aeneas.Std.WP.spec_imp_exists
          (alloc.vec.Vec.index_usize_spec values idx hBound)
      change (do
        let t ← alloc.vec.Vec.index_usize values idx
        let t1 ← inst.clone t
        let updated1 ← acc.push t1
        let old_index1 ← idx + 1#usize
        ok (ControlFlow.cont (updated1, old_index1))) = ok cf at hBody
      rw [hElemEq, bind_tc_ok, hClone elem, bind_tc_ok] at hBody
      rcases bind_eq_ok hBody with ⟨acc', hPush, hBody⟩
      rcases bind_eq_ok hBody with ⟨idx', hAdd, hCf⟩
      have hCfEq : cf = ControlFlow.cont (acc', idx') := (Result.ok_injective hCf).symm
      rw [hCfEq] at hNext
      have hPushVal := vec_push_eq_ok acc elem acc' hPush
      have hAddSpec := Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac)
      rw [hAdd] at hAddSpec
      have hAddVal : idx'.val = idx.val + 1 := by
        simpa [WP.spec_ok] using hAddSpec
      have hSub : values.val.length - idx'.val = k := by omega
      have hRes := ih acc' idx' hNext hSub
      intro x hx
      rcases hRes x hx with hInAcc' | hInVals
      · rw [hPushVal] at hInAcc'
        simp only [List.mem_append, List.mem_singleton] at hInAcc'
        rcases hInAcc' with hInAcc | rfl
        · exact Or.inl hInAcc
        · exact Or.inr (by rw [hElemVal]; exact List.getElem_mem hIdxLt)
      · exact Or.inr hInVals
    · rw [hDone acc idx hLt h]
      intro x hx
      exact Or.inl hx

private theorem insert_unique_mem
    (values : alloc.vec.Vec CoreEffectId)
    (value : CoreEffectId)
    (out : alloc.vec.Vec CoreEffectId)
    (h : Extracted.SandboxControllerCore.transition.insert_unique
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCloneClone
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId
      values value = ok out) :
    ∀ x ∈ out.val, x = value ∨ x ∈ values.val := by
  unfold Extracted.SandboxControllerCore.transition.insert_unique at h
  rcases bind_eq_ok h with ⟨found, _, h⟩
  cases found
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨acc, hPush, hLoop⟩
    have hPushVal := vec_push_eq_ok (alloc.vec.Vec.new CoreEffectId) value acc hPush
    have hMem := insert_unique_loop1_mem
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCloneClone
      effect_id_clone_eq values acc 0#usize out hLoop
    intro x hx
    rcases hMem x hx with hInAcc | hInVals
    · rw [hPushVal] at hInAcc
      simp [alloc.vec.Vec.new] at hInAcc
      exact Or.inl hInAcc
    · exact Or.inr hInVals
  · simp only [↓reduceIte, ok.injEq] at h
    subst h
    intro x hx
    exact Or.inr hx

private theorem commit_effect_preserves_inflight
    (w w1 : CoreWorld) (cmd : CoreCommand)
    (hc : Extracted.SandboxControllerCore.transition.commit_effect w cmd = ok w1) :
    w1.inflight = w.inflight := by
  unfold Extracted.SandboxControllerCore.transition.commit_effect at hc
  rw [command_clone_eq cmd, bind_tc_ok] at hc
  rw [show Extracted.SandboxControllerCore.model.EffectId.initial cmd =
      ok { logical := { command := cmd }, attempt := 0#u64 } from rfl, bind_tc_ok] at hc
  rcases bind_eq_ok hc with ⟨b, _, hc⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hc
    rcases bind_eq_ok hc with ⟨ei, _, hc⟩
    rcases bind_eq_ok hc with ⟨s, _, hc⟩
    rcases bind_eq_ok hc with ⟨v, _, hc⟩
    rcases bind_eq_ok hc with ⟨b1, _, hc⟩
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hc
      rcases bind_eq_ok hc with ⟨orig, _, hc⟩
      rcases bind_eq_ok hc with ⟨s1, _, hc⟩
      simp only [ok.injEq] at hc
      subst hc
      rfl
    · simp only [↓reduceIte, ok.injEq] at hc
      subst hc
      rfl
  · simp only [↓reduceIte, ok.injEq] at hc
    subst hc
    rfl

private theorem enqueue_inflight_mem
    (world next : CoreWorld) (cmd : CoreCommand)
    (hEnq : Extracted.SandboxControllerCore.transition.enqueue world cmd = ok next) :
    ∀ eid ∈ next.inflight.val,
      eid.logical.command = cmd ∨ eid ∈ world.inflight.val := by
  unfold Extracted.SandboxControllerCore.transition.enqueue at hEnq
  rw [command_clone_eq cmd, bind_tc_ok] at hEnq
  rw [show Extracted.SandboxControllerCore.model.EffectId.initial cmd =
      ok { logical := { command := cmd }, attempt := 0#u64 } from rfl, bind_tc_ok] at hEnq
  rcases bind_eq_ok hEnq with ⟨world1, hCom, hEnq⟩
  rcases bind_eq_ok hEnq with ⟨v, hIns, hEnq⟩
  simp only [ok.injEq] at hEnq
  subst hEnq
  have hInflEq := commit_effect_preserves_inflight world world1 cmd hCom
  intro eid hEid
  rcases insert_unique_mem world1.inflight { logical := { command := cmd }, attempt := 0#u64 } v
      hIns eid hEid with rfl | hIn
  · exact Or.inl rfl
  · rw [hInflEq] at hIn
    exact Or.inr hIn

private theorem world_clone_inflight
    (w w0 : CoreWorld)
    (h : Extracted.SandboxControllerCore.model.World.Insts.CoreCloneClone.clone w = ok w0) :
    w0.inflight = w.inflight := by
  unfold Extracted.SandboxControllerCore.model.World.Insts.CoreCloneClone.clone at h
  cases w with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inflight _ =>
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨infl', hInfl, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  simp only [ok.injEq] at h
  subst h
  unfold alloc.vec.CloneVec.clone at hInfl
  obtain ⟨s', hs', hEq⟩ := Aeneas.Std.WP.spec_imp_exists
    (Slice.clone_spec (s := inflight.slice) (fun x _ => effect_id_clone_eq x))
  rw [hs', bind_tc_ok] at hInfl
  have hInflEq : infl' = _ := (Result.ok_injective hInfl).symm
  rw [hInflEq, ← hEq]

private theorem store_new_operation_preserves_inflight
    (w next : CoreWorld) (sb : CoreSandboxId)
    (op : Extracted.SandboxControllerCore.model.Operation)
    (inp : Extracted.SandboxControllerCore.model.OperationInput)
    (h : Extracted.SandboxControllerCore.transition.store_new_operation w sb op inp = ok next) :
    next.inflight = w.inflight := by
  unfold Extracted.SandboxControllerCore.transition.store_new_operation at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  simp only [ok.injEq] at h
  subst h
  rfl

/-- Cross-crate alignment property: every command newly enqueued by
`Extracted.SandboxControllerCore.transition.begin_pause` (projected via `toSvcCommand`) is
classified as `CoalesceStutteringStep` (never `RejectInvalid`) in `(Phase.Pausing,
sandbox_terminal = false, capture_commit ≠ some Registered)`, and under
`classify_crash_dispatch_route` returns `ObserveOnly` when `obs = true` and satisfies
`isValidLifecyclePhase`, `isProgressRoute`, and `≠ RejectInvalid` on every actionable
crash state. -/
@[qedup.property id := "begin_pause_enqueued_commands_covered", stack := "pure_lean"]
def BeginPauseEnqueuedCommandsCovered : Prop :=
  ∀ (world next : CoreWorld) (sandbox : CoreSandboxId) (record : CoreSandboxRecord)
    (operation_id : CoreOperationId) (vm : CoreVmId) (epoch : Std.U64)
    (eid : CoreEffectId)
    (capture_commit : Option Extracted.SandproofControllerService.sandbox_controller_core.capture.CaptureCommit)
    (status : Option Extracted.SandproofControllerService.sandbox_controller_core.model.EffectStatus)
    (obs : Bool) (jb : Option Bool)
    (hce cam tcm huap acm : Bool),
    Extracted.SandboxControllerCore.transition.begin_pause
      world sandbox record operation_id vm epoch = ok next →
    eid ∈ next.inflight.val →
    eid ∉ world.inflight.val →
    let svc_cmd := toSvcCommand eid.logical.command
    let phase := Extracted.SandproofControllerService.sandbox_controller_core.model.Phase.Pausing
    let classify_b :=
      Extracted.SandproofControllerService.application.coordinator.stuttering.classify_command_barrier
    let classify_c :=
      Extracted.SandproofControllerService.application.coordinator.crash_dispatch.classify_crash_dispatch_route
    (capture_commit ≠ some Extracted.SandproofControllerService.sandbox_controller_core.capture.CaptureCommit.Registered →
      classify_b svc_cmd phase false capture_commit =
        ok Extracted.SandproofControllerService.application.coordinator.stuttering.CommandBarrierClass.CoalesceStutteringStep ∧
      classify_b svc_cmd phase false capture_commit ≠
        ok Extracted.SandproofControllerService.application.coordinator.stuttering.CommandBarrierClass.RejectInvalid) ∧
    (isUncertainStatus status →
      obs = true →
      classify_c svc_cmd status phase false capture_commit true
        jb hce cam tcm huap acm =
        ok Extracted.SandproofControllerService.application.coordinator.crash_dispatch.CrashDispatchRoute.ObserveOnly) ∧
    (isActionableCrashState svc_cmd status phase false capture_commit
        obs jb hce cam tcm huap acm →
      isValidLifecyclePhase svc_cmd phase false ∧
      isProgressRoute obs
        (classify_c svc_cmd status phase false capture_commit
          obs jb hce cam tcm huap acm) ∧
      classify_c svc_cmd status phase false capture_commit
        obs jb hce cam tcm huap acm ≠
        ok Extracted.SandproofControllerService.application.coordinator.crash_dispatch.CrashDispatchRoute.RejectInvalid)

@[qedup.proof of := BeginPauseEnqueuedCommandsCovered]
theorem begin_pause_enqueued_commands_covered_ok : BeginPauseEnqueuedCommandsCovered := by
  intro world next sandbox record operation_id vm epoch eid capture_commit
    status obs jb hce cam tcm huap acm hBp hInNext hNotInWorld
  unfold Extracted.SandboxControllerCore.transition.begin_pause at hBp
  rcases bind_eq_ok hBp with ⟨w0, hWCl, hBp⟩
  rcases bind_eq_ok hBp with ⟨upd, _, hBp⟩
  rcases bind_eq_ok hBp with ⟨s0, _, hBp⟩
  rcases bind_eq_ok hBp with ⟨next1, hSNO, hBp⟩
  rcases bind_eq_ok hBp with ⟨next2, hEnq1, hEnq2⟩
  have hW0Infl := world_clone_inflight world w0 hWCl
  have hNext1Infl := store_new_operation_preserves_inflight { w0 with sandboxes := s0 } next1 _ _ _ hSNO
  have hCmdCase :
      eid.logical.command =
        Extracted.SandboxControllerCore.model.Command.InstallFence sandbox epoch false ∨
      eid.logical.command =
        Extracted.SandboxControllerCore.model.Command.FreezeVm sandbox epoch record.generation vm := by
    rcases enqueue_inflight_mem next2 next _ hEnq2 eid hInNext with hFreeze | hIn2
    · exact Or.inr hFreeze
    · rcases enqueue_inflight_mem next1 next2 _ hEnq1 eid hIn2 with hFence | hIn1
      · exact Or.inl hFence
      · rw [hNext1Infl] at hIn1
        change eid ∈ w0.inflight.val at hIn1
        rw [hW0Infl] at hIn1
        exact absurd hIn1 hNotInWorld
  rcases hCmdCase with hFence | hFreeze
  · dsimp only
    rw [hFence]
    simp only [toSvcCommand]
    refine ⟨?_, ?_, ?_⟩
    · intro _
      have hc := (classify_command_barrier_exhaustive_ok
        (Extracted.SandproofControllerService.sandbox_controller_core.model.Command.InstallFence
          sandbox epoch false)
        Extracted.SandproofControllerService.sandbox_controller_core.model.Phase.Pausing
        false capture_commit).2.1.mpr ⟨rfl, Or.inr rfl⟩
      exact ⟨hc, by rw [hc]; intro heq; cases Result.ok_injective heq⟩
    · intro hUnc _
      exact (open_fence_crash_route_exhaustive_ok sandbox epoch status
        Extracted.SandproofControllerService.sandbox_controller_core.model.Phase.Pausing
        false capture_commit true jb hce cam tcm huap acm).1.mpr
        ⟨hUnc, Or.inl ⟨rfl, Or.inr rfl, rfl⟩⟩
    · intro hAct
      have hProg := all12_commands_crash_progress_ok
        (Extracted.SandproofControllerService.sandbox_controller_core.model.Command.InstallFence
          sandbox epoch false)
        status
        Extracted.SandproofControllerService.sandbox_controller_core.model.Phase.Pausing
        false capture_commit obs jb hce cam tcm huap acm hAct
      refine ⟨hAct.2.1, hProg, ?_⟩
      rcases hProg with ⟨_, h⟩ | h | h | h <;> (rw [h]; intro heq; cases Result.ok_injective heq)
  · dsimp only
    rw [hFreeze]
    simp only [toSvcCommand]
    refine ⟨?_, ?_, ?_⟩
    · intro hNotReg
      have hc := (classify_command_barrier_exhaustive_ok
        (Extracted.SandproofControllerService.sandbox_controller_core.model.Command.FreezeVm
          sandbox epoch record.generation vm)
        Extracted.SandproofControllerService.sandbox_controller_core.model.Phase.Pausing
        false capture_commit).2.1.mpr ⟨rfl, rfl, hNotReg⟩
      exact ⟨hc, by rw [hc]; intro heq; cases Result.ok_injective heq⟩
    · intro hUnc _
      exact (freeze_vm_crash_route_exhaustive_ok sandbox epoch record.generation vm
        status
        Extracted.SandproofControllerService.sandbox_controller_core.model.Phase.Pausing
        false capture_commit true jb hce cam tcm huap acm).1.mpr
        ⟨hUnc, Or.inl ⟨rfl, rfl⟩⟩
    · intro hAct
      have hProg := all12_commands_crash_progress_ok
        (Extracted.SandproofControllerService.sandbox_controller_core.model.Command.FreezeVm
          sandbox epoch record.generation vm)
        status
        Extracted.SandproofControllerService.sandbox_controller_core.model.Phase.Pausing
        false capture_commit obs jb hce cam tcm huap acm hAct
      refine ⟨hAct.2.1, hProg, ?_⟩
      rcases hProg with ⟨_, h⟩ | h | h | h <;> (rw [h]; intro heq; cases Result.ok_injective heq)

end Proofs.Properties.PauseDispatchAlignment
