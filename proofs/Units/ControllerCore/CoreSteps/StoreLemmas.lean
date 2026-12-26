import Qedup
import Aeneas
import Extracted.SandboxControllerCore.Types
import Extracted.SandboxControllerCore.Funs

/-!
# Generic `Store` & VM Resource-Index Lemmas (`CoreSteps.StoreLemmas`)

Pure Lean 4 lemmas over the Aeneas-extracted `sandbox_controller_core::store::Store`
and `model::World` types, supporting the `CoreSteps` top-level dispatcher proofs
and downstream `SystemRefinement` invariant preservation:

- `LawfulPartialEq` and concrete instances for `SandboxId`, `VmId`, `OperationId`,
  and `OperationKey`
- `StoreKeysUnique`, `store_get_ok`, `store_get_spec`, `store_get_of_first`,
  `store_get_of_absent`, `store_get_some_mem`, `store_get_some_of_unique_mem`,
  `store_get_none_iff`, `store_put_entries`, `store_put_preserves_keys_unique`,
  `store_get_put_same`, `store_get_put_other`, `store_put_value_unique`
- `executingVmsFor`, `AllSandboxVmsIndexed`, and preservation/emptiness lemmas for
  `store.Store.put`, `worker.put_vm`, and `publication.indexed_vms_closed`
  (plus `executingVmsFor_eq_nil_of_indexed_no_executing` ready to wrap
  `worker.indexed_no_executing_vm` once `qedup sync` extracts `handle_worker`).
-/

namespace Proofs.Units.ControllerCore.CoreSteps

open Aeneas Aeneas.Std Result
open Extracted.SandboxControllerCore
open Extracted.SandboxControllerCore.ids
open Extracted.SandboxControllerCore.model

abbrev CoreWorld := model.World
abbrev CoreSandboxId := ids.SandboxId
abbrev CoreVmId := ids.VmId
abbrev CoreOperationKey := model.OperationKey
abbrev CoreVm := model.Vm
abbrev CoreVmStatus := model.VmStatus
abbrev CoreResourceIndex := model.ResourceIndex

/-! ## Generic Monadic & Vector Helpers -/

theorem wp_spec_exists {α : Type} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ x, m = ok x ∧ p x := by
  cases h with
  | ret hx => exact ⟨_, rfl, hx⟩

theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {b : β}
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

private theorem vec_index_eq_ok {α : Type} (v : alloc.vec.Vec α) (idx : Std.Usize)
    (hLt : idx.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v idx = ok v.val[idx.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  rcases wp_spec_exists (alloc.vec.Vec.index_usize_spec v idx hLt) with ⟨x, hxEq, hxVal⟩
  rw [hxVal] at hxEq
  exact hxEq

private theorem vec_index_mut_eq_ok {α : Type} (v : alloc.vec.Vec α) (idx : Std.Usize)
    (hLt : idx.val < v.val.length) :
    ∃ back,
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v idx =
        ok (v.val[idx.val], back) ∧
      ∀ y, back y = alloc.vec.Vec.set v idx y := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  rcases wp_spec_exists (alloc.vec.Vec.index_mut_usize_spec v idx hLt) with
    ⟨⟨x, back⟩, hEq, hxVal, hBack⟩
  refine ⟨back, ?_, fun y => congrFun hBack y⟩
  rw [hxVal] at hEq
  exact hEq

private theorem usize_add_one_eq_ok (idx : Std.Usize) (len : Nat)
    (hLt : idx.val < len) (hLe : len ≤ Usize.max) :
    ∃ idx1 : Std.Usize, idx + 1#usize = ok idx1 ∧ idx1.val = idx.val + 1 := by
  have hBound : idx.val + (1#usize).val ≤ UScalar.max UScalarTy.Usize := by
    have hOne : (1#usize).val = 1 := by simp
    simp only [Usize.max, UScalar.max, Usize.numBits] at hLe ⊢
    omega
  rcases wp_spec_exists (UScalar.add_spec (x := idx) (y := 1#usize) hBound) with
    ⟨idx1, hAddEq, hAddVal⟩
  exact ⟨idx1, hAddEq, by simpa using hAddVal⟩

private theorem vec_push_ok_val {α : Type} (v out : alloc.vec.Vec α) (x : α)
    (h : alloc.vec.Vec.push v x = ok out) :
    out.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  by_cases hc : List.length v.val + 1 ≤ U32.max || List.length v.val + 1 ≤ Usize.max
  · simp only [hc, ↓reduceDIte] at h
    have hEq := Result.ok_injective h
    have hVal := congrArg (fun (w : alloc.vec.Vec α) => w.val) hEq
    simpa [List.concat_eq_append] using hVal.symm
  · simp only [hc, fail] at h
    exact absurd h vis_not_ok

private theorem vec_push_arg_unique {α : Type} (v : alloc.vec.Vec α) (x1 x2 : α)
    (out : alloc.vec.Vec α)
    (h1 : alloc.vec.Vec.push v x1 = ok out)
    (h2 : alloc.vec.Vec.push v x2 = ok out) :
    x1 = x2 := by
  have hv1 := vec_push_ok_val v out x1 h1
  have hv2 := vec_push_ok_val v out x2 h2
  exact List.singleton_injective (List.append_cancel_left (hv1.symm.trans hv2))

private theorem vec_set_arg_unique {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (x1 x2 : α)
    (hLt : i.val < v.val.length)
    (hEq : alloc.vec.Vec.set v i x1 = alloc.vec.Vec.set v i x2) :
    x1 = x2 := by
  have hVal : v.val.set i.val x1 = v.val.set i.val x2 := by
    have h := congrArg (fun (w : alloc.vec.Vec α) => w.val) hEq
    simpa [alloc.vec.Vec.set_val_eq] using h
  have hGet := congrArg (fun l => l[i.val]?) hVal
  simp only [List.getElem?_set_self hLt, Option.some.injEq] at hGet
  exact hGet

/-! ## Lawful `PartialEq` for Extracted Identifier Types -/

/-- A `PartialEq` instance is lawful iff `eq` is total and decides propositional equality. -/
def LawfulPartialEq {K : Type} (inst : core.cmp.PartialEq K K) : Prop :=
  ∀ a b : K, ∃ r : Bool, inst.eq a b = ok r ∧ (r = true ↔ a = b)

theorem sandboxId_lawful_eq : LawfulPartialEq SandboxId.Insts.CoreCmpPartialEqSandboxId := by
  intro a b
  refine ⟨decide (a = b), ?_, by simp⟩
  simp [SandboxId.Insts.CoreCmpPartialEqSandboxId.eq]

theorem vmId_lawful_eq : LawfulPartialEq VmId.Insts.CoreCmpPartialEqVmId := by
  intro a b
  refine ⟨decide (a = b), ?_, by simp⟩
  simp [VmId.Insts.CoreCmpPartialEqVmId.eq]

theorem operationId_lawful_eq :
    LawfulPartialEq OperationId.Insts.CoreCmpPartialEqOperationId := by
  intro a b
  refine ⟨decide (a = b), ?_, by simp⟩
  simp [OperationId.Insts.CoreCmpPartialEqOperationId.eq]

theorem operationKey_lawful_eq :
    LawfulPartialEq OperationKey.Insts.CoreCmpPartialEqOperationKey := by
  intro a b
  cases a with
  | mk sb1 op1 =>
    cases b with
    | mk sb2 op2 =>
      by_cases hSb : sb1 = sb2
      · subst hSb
        refine ⟨decide (op1 = op2), ?_, by simp⟩
        simp [OperationKey.Insts.CoreCmpPartialEqOperationKey.eq,
          SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
          OperationId.Insts.CoreCmpPartialEqOperationId.eq]
      · refine ⟨false, ?_, by simp [hSb]⟩
        simp [OperationKey.Insts.CoreCmpPartialEqOperationKey.eq,
          SandboxId.Insts.CoreCmpPartialEqSandboxId.eq, hSb]

/-! ## Generic `store.Store` Specification Lemmas -/

/-- All keys in a `store.Store` backing vector are pairwise distinct. -/
def StoreKeysUnique {K V : Type} (s : store.Store K V) : Prop :=
  (s.entries.val.map Prod.fst).Nodup

theorem store_get_ok {K V : Type}
    (inst : core.cmp.PartialEq K K) (hEq : LawfulPartialEq inst)
    (s : store.Store K V) (key : K) :
    ∃ o, store.Store.get inst s key = ok o := by
  unfold store.Store.get store.Store.get_loop
  have hSpec :
      loop (fun index1 => store.Store.get_loop.body inst s key index1) 0#usize ⦃ fun _ => True ⦄ := by
    refine loop.spec_decr_nat
      (measure := fun idx : Std.Usize => (alloc.vec.Vec.len s.entries).val - idx.val)
      (inv := fun idx : Std.Usize => idx.val ≤ (alloc.vec.Vec.len s.entries).val)
      (post := fun _ => True)
      _ 0#usize ?_ (Nat.zero_le _)
    intro idx hInv
    unfold store.Store.get_loop.body
    by_cases hLt : idx < alloc.vec.Vec.len s.entries
    · rw [if_pos hLt]
      have hLtVal : idx.val < s.entries.val.length := by
        simpa [alloc.vec.Vec.len_val] using hLt
      rw [vec_index_eq_ok s.entries idx hLtVal, bind_tc_ok]
      rcases hPair : s.entries.val[idx.val] with ⟨k0, v0⟩
      change
        (do
          let b ← core.cmp.impls.PartialEqShared.eq inst k0 key
          if b = true then ok (ControlFlow.done (some v0))
          else do
            let index1 ← idx + 1#usize
            ok (ControlFlow.cont index1)) ⦃ _ ⦄
      rcases hEq k0 key with ⟨bEq, hbEq, _⟩
      simp only [core.cmp.impls.PartialEqShared.eq, hbEq, bind_tc_ok]
      cases bEq
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases usize_add_one_eq_ok idx s.entries.val.length hLtVal
          (alloc.vec.Vec.property s.entries) with ⟨idx1, hAddEq, hAddVal⟩
        rw [hAddEq, bind_tc_ok]
        refine WP.spec.ret ⟨?_, ?_⟩
        · simpa [alloc.vec.Vec.len_val] using (show idx1.val ≤ s.entries.val.length by omega)
        · simpa [alloc.vec.Vec.len_val] using
            (show s.entries.val.length - idx1.val < s.entries.val.length - idx.val by omega)
      · simp only [↓reduceIte]
        exact WP.spec.ret trivial
    · rw [if_neg hLt]
      exact WP.spec.ret trivial
  rcases wp_spec_exists hSpec with ⟨o, ho, _⟩
  exact ⟨o, ho⟩

private theorem store_get_loop_spec {K V : Type}
    (inst : core.cmp.PartialEq K K) (hEq : LawfulPartialEq inst)
    (s : store.Store K V) (key : K) :
    ∀ (fuel : Nat) (idx : Std.Usize) (o : Option V),
      s.entries.val.length - idx.val ≤ fuel →
      store.Store.get_loop inst s key idx = ok o →
      match o with
      | some v =>
        ∃ (i : Nat) (hLt : i < s.entries.val.length),
          idx.val ≤ i ∧
          s.entries.val[i] = (key, v) ∧
          ∀ (j : Nat) (hLt' : j < s.entries.val.length),
            idx.val ≤ j → j < i → (s.entries.val[j]).1 ≠ key
      | none =>
        ∀ (j : Nat) (hLt' : j < s.entries.val.length),
          idx.val ≤ j → (s.entries.val[j]).1 ≠ key := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx o hFuel hGet
    have hGe : s.entries.val.length ≤ idx.val :=
      Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hFuel)
    have hNotLt : ¬ (idx < alloc.vec.Vec.len s.entries) := by scalar_tac
    unfold store.Store.get_loop at hGet
    unfold loop at hGet
    rcases bind_eq_ok hGet with ⟨r, hr, hNext⟩
    unfold store.Store.get_loop.body at hr
    simp only [hNotLt, ↓reduceIte] at hr
    have hrEq : r = ControlFlow.done none := (Result.ok_injective hr).symm
    subst hrEq
    have hoEq : o = none := (Result.ok_injective hNext).symm
    subst hoEq
    intro j hLt' hLe
    omega
  | succ n ih =>
    intro idx o hFuel hGet
    unfold store.Store.get_loop at hGet
    unfold loop at hGet
    rcases bind_eq_ok hGet with ⟨r, hr, hNext⟩
    unfold store.Store.get_loop.body at hr
    by_cases hLt : idx < alloc.vec.Vec.len s.entries
    · have hLtVal : idx.val < s.entries.val.length := by scalar_tac
      simp only [hLt, ↓reduceIte] at hr
      rw [vec_index_eq_ok s.entries idx hLtVal, bind_tc_ok] at hr
      rcases hPair : s.entries.val[idx.val] with ⟨k0, v0⟩
      simp only [hPair] at hr
      change
        (do
          let b ← core.cmp.impls.PartialEqShared.eq inst k0 key
          if b = true then ok (ControlFlow.done (some v0))
          else do
            let index1 ← idx + 1#usize
            ok (ControlFlow.cont index1)) = ok r at hr
      rcases hEq k0 key with ⟨bEq, hbEq, hbIff⟩
      simp only [core.cmp.impls.PartialEqShared.eq, hbEq, bind_tc_ok] at hr
      cases bEq with
      | true =>
        simp only [↓reduceIte] at hr
        have hrEq : r = ControlFlow.done (some v0) := (Result.ok_injective hr).symm
        subst hrEq
        have hoEq : o = some v0 := (Result.ok_injective hNext).symm
        subst hoEq
        have hKeyEq : k0 = key := hbIff.mp rfl
        refine ⟨idx.val, hLtVal, Nat.le_refl _, ?_, fun j _ h1 h2 => by omega⟩
        rw [hPair, hKeyEq]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        rcases usize_add_one_eq_ok idx s.entries.val.length hLtVal
          (alloc.vec.Vec.property s.entries) with ⟨idx1, hAddEq, hAddVal⟩
        rw [hAddEq, bind_tc_ok] at hr
        have hrEq : r = ControlFlow.cont idx1 := (Result.ok_injective hr).symm
        subst hrEq
        have hKeyNe : (s.entries.val[idx.val]).1 ≠ key := by
          rw [hPair]; exact fun h => Bool.false_ne_true (hbIff.mpr h)
        have hFuel' : s.entries.val.length - idx1.val ≤ n := by omega
        have hRec := ih idx1 o hFuel' hNext
        cases o with
        | some v =>
          rcases hRec with ⟨i, hiLt, hiGe, hiEq, hiMin⟩
          refine ⟨i, hiLt, by omega, hiEq, fun j hjLt hjGe hjLtI => ?_⟩
          by_cases hEqJ : j = idx.val
          · subst hEqJ; exact hKeyNe
          · exact hiMin j hjLt (by omega) hjLtI
        | none =>
          intro j hjLt hjGe
          by_cases hEqJ : j = idx.val
          · subst hEqJ; exact hKeyNe
          · exact hRec j hjLt (by omega)
    · simp only [hLt, ↓reduceIte] at hr
      have hrEq : r = ControlFlow.done none := (Result.ok_injective hr).symm
      subst hrEq
      have hoEq : o = none := (Result.ok_injective hNext).symm
      subst hoEq
      intro j hLt' hLe
      have hGe : s.entries.val.length ≤ idx.val := by scalar_tac
      omega

theorem store_get_spec {K V : Type}
    (inst : core.cmp.PartialEq K K) (hEq : LawfulPartialEq inst)
    (s : store.Store K V) (key : K) (o : Option V)
    (hGet : store.Store.get inst s key = ok o) :
    match o with
    | some v =>
      ∃ (i : Nat) (hLt : i < s.entries.val.length),
        s.entries.val[i] = (key, v) ∧
        ∀ (j : Nat) (hLt' : j < s.entries.val.length), j < i → (s.entries.val[j]).1 ≠ key
    | none =>
      ∀ (j : Nat) (hLt' : j < s.entries.val.length), (s.entries.val[j]).1 ≠ key := by
  unfold store.Store.get at hGet
  have h := store_get_loop_spec inst hEq s key s.entries.val.length 0#usize o (by simp) hGet
  cases o with
  | some v =>
    rcases h with ⟨i, hiLt, _, hiEq, hiMin⟩
    exact ⟨i, hiLt, hiEq, fun j hjLt hjLtI => hiMin j hjLt (Nat.zero_le _) hjLtI⟩
  | none =>
    intro j hjLt
    exact h j hjLt (Nat.zero_le _)

theorem store_get_of_first {K V : Type}
    (inst : core.cmp.PartialEq K K) (hEq : LawfulPartialEq inst)
    (s : store.Store K V) (key : K) (v : V) (i : Nat) (hiLt : i < s.entries.val.length)
    (hiEq : s.entries.val[i] = (key, v))
    (hiMin : ∀ (j : Nat) (hjLt : j < s.entries.val.length), j < i → (s.entries.val[j]).1 ≠ key) :
    store.Store.get inst s key = ok (some v) := by
  rcases store_get_ok inst hEq s key with ⟨o, ho⟩
  have hSpec := store_get_spec inst hEq s key o ho
  cases o with
  | none =>
    exact absurd (by rw [hiEq]) (hSpec i hiLt)
  | some v' =>
    rcases hSpec with ⟨i', hi'Lt, hi'Eq, hi'Min⟩
    have hEqIdx : i' = i := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hiMin i' hi'Lt hlt (by rw [hi'Eq])
      · exact hi'Min i hiLt hgt (by rw [hiEq])
    subst hEqIdx
    have hPair : (key, v') = (key, v) := hi'Eq.symm.trans hiEq
    have hvEq : v' = v := congrArg Prod.snd hPair
    simpa [hvEq] using ho

theorem store_get_of_absent {K V : Type}
    (inst : core.cmp.PartialEq K K) (hEq : LawfulPartialEq inst)
    (s : store.Store K V) (key : K)
    (hAbs : ∀ (j : Nat) (hjLt : j < s.entries.val.length), (s.entries.val[j]).1 ≠ key) :
    store.Store.get inst s key = ok none := by
  rcases store_get_ok inst hEq s key with ⟨o, ho⟩
  have hSpec := store_get_spec inst hEq s key o ho
  cases o with
  | none => exact ho
  | some v' =>
    rcases hSpec with ⟨i', hi'Lt, hi'Eq, _⟩
    exact absurd (by rw [hi'Eq]) (hAbs i' hi'Lt)

theorem store_get_some_mem {K V : Type}
    (inst : core.cmp.PartialEq K K) (hEq : LawfulPartialEq inst)
    (s : store.Store K V) (key : K) (v : V)
    (hGet : store.Store.get inst s key = ok (some v)) :
    (key, v) ∈ s.entries.val := by
  rcases store_get_spec inst hEq s key (some v) hGet with ⟨i, hiLt, hiEq, _⟩
  rw [← hiEq]
  exact List.getElem_mem hiLt

theorem store_get_none_iff {K V : Type}
    (inst : core.cmp.PartialEq K K) (hEq : LawfulPartialEq inst)
    (s : store.Store K V) (key : K) :
    store.Store.get inst s key = ok none ↔ ∀ v : V, (key, v) ∉ s.entries.val := by
  constructor
  · intro hNone v hMem
    have hAbs := store_get_spec inst hEq s key none hNone
    rcases List.mem_iff_getElem.mp hMem with ⟨j, hjLt, hjEq⟩
    exact hAbs j hjLt (by rw [hjEq])
  · intro hNoMem
    apply store_get_of_absent inst hEq s key
    intro j hjLt hKeyEq
    apply hNoMem (s.entries.val[j]).2
    have hPair : s.entries.val[j] = (key, (s.entries.val[j]).2) := Prod.ext hKeyEq rfl
    rw [← hPair]
    exact List.getElem_mem hjLt

theorem store_get_some_of_unique_mem {K V : Type}
    (inst : core.cmp.PartialEq K K) (hEq : LawfulPartialEq inst)
    (s : store.Store K V) (key : K) (v : V)
    (hUniq : StoreKeysUnique s)
    (hMem : (key, v) ∈ s.entries.val) :
    store.Store.get inst s key = ok (some v) := by
  rcases List.mem_iff_getElem.mp hMem with ⟨i, hiLt, hiEq⟩
  apply store_get_of_first inst hEq s key v i hiLt hiEq
  intro j hjLt hjLtI hjKey
  have hMapLen : (s.entries.val.map Prod.fst).length = s.entries.val.length := List.length_map _
  have hMapEq : (s.entries.val.map Prod.fst)[j]'(by omega) =
      (s.entries.val.map Prod.fst)[i]'(by omega) := by
    simp [hjKey, hiEq]
  have hIdxEq := (List.Nodup.getElem_inj_iff hUniq).mp hMapEq
  omega

private theorem store_put_loop_entries {K V : Type}
    (inst : core.cmp.PartialEq K K) (hEq : LawfulPartialEq inst)
    (s : store.Store K V) (k : K) (v : V) (out : alloc.vec.Vec (K × V)) :
    ∀ (fuel : Nat) (idx : Std.Usize),
      s.entries.val.length - idx.val ≤ fuel →
      store.Store.put_loop inst s k v idx = ok out →
      (∃ (i : Nat) (hLt : i < s.entries.val.length),
        idx.val ≤ i ∧
        (s.entries.val[i]).1 = k ∧
        (∀ (j : Nat) (hLt' : j < s.entries.val.length),
          idx.val ≤ j → j < i → (s.entries.val[j]).1 ≠ k) ∧
        out.val = s.entries.val.set i (k, v)) ∨
      ((∀ (j : Nat) (hLt' : j < s.entries.val.length),
          idx.val ≤ j → (s.entries.val[j]).1 ≠ k) ∧
       out.val = s.entries.val ++ [(k, v)]) := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx hFuel hPut
    have hGe : s.entries.val.length ≤ idx.val :=
      Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hFuel)
    have hNotLt : ¬ (idx < alloc.vec.Vec.len s.entries) := by scalar_tac
    unfold store.Store.put_loop at hPut
    unfold loop at hPut
    rcases bind_eq_ok hPut with ⟨r, hr, hNext⟩
    unfold store.Store.put_loop.body at hr
    simp only [hNotLt, ↓reduceIte] at hr
    rcases bind_eq_ok hr with ⟨vec, hPush, hr'⟩
    have hrEq : r = ControlFlow.done vec := (Result.ok_injective hr').symm
    subst hrEq
    have hOutEq : vec = out := Result.ok_injective hNext
    subst hOutEq
    exact Or.inr ⟨fun j hLt' hLe => by omega, vec_push_ok_val s.entries vec (k, v) hPush⟩
  | succ n ih =>
    intro idx hFuel hPut
    unfold store.Store.put_loop at hPut
    unfold loop at hPut
    rcases bind_eq_ok hPut with ⟨r, hr, hNext⟩
    unfold store.Store.put_loop.body at hr
    by_cases hLt : idx < alloc.vec.Vec.len s.entries
    · have hLtVal : idx.val < s.entries.val.length := by scalar_tac
      simp only [hLt, ↓reduceIte] at hr
      rw [vec_index_eq_ok s.entries idx hLtVal, bind_tc_ok] at hr
      rcases hPair : s.entries.val[idx.val] with ⟨k0, v0⟩
      simp only [hPair] at hr
      change
        (do
          let b ← inst.eq k0 k
          if b = true then do
            let ((t1, _), index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (K × V)) s.entries idx
            ok (ControlFlow.done (index_mut_back (t1, v)))
          else do
            let index1 ← idx + 1#usize
            ok (ControlFlow.cont index1)) = ok r at hr
      rcases hEq k0 k with ⟨bEq, hbEq, hbIff⟩
      simp only [hbEq, bind_tc_ok] at hr
      cases bEq with
      | true =>
        simp only [↓reduceIte] at hr
        rcases vec_index_mut_eq_ok s.entries idx hLtVal with ⟨back, hIm, hBack⟩
        rw [hIm, hPair, bind_tc_ok] at hr
        have hrEq : r = ControlFlow.done (back (k0, v)) := (Result.ok_injective hr).symm
        subst hrEq
        have hOutEq : back (k0, v) = out := Result.ok_injective hNext
        have hKeyEq : k0 = k := hbIff.mp rfl
        rw [hBack, hKeyEq] at hOutEq
        refine Or.inl ⟨idx.val, hLtVal, Nat.le_refl _, by rw [hPair, hKeyEq], fun j _ h1 h2 => by omega, ?_⟩
        have hVal := congrArg (fun (w : alloc.vec.Vec (K × V)) => w.val) hOutEq
        simpa [alloc.vec.Vec.set_val_eq] using hVal.symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        rcases usize_add_one_eq_ok idx s.entries.val.length hLtVal
          (alloc.vec.Vec.property s.entries) with ⟨idx1, hAddEq, hAddVal⟩
        rw [hAddEq, bind_tc_ok] at hr
        have hrEq : r = ControlFlow.cont idx1 := (Result.ok_injective hr).symm
        subst hrEq
        have hKeyNe : (s.entries.val[idx.val]).1 ≠ k := by
          rw [hPair]; exact fun h => Bool.false_ne_true (hbIff.mpr h)
        have hFuel' : s.entries.val.length - idx1.val ≤ n := by omega
        rcases ih idx1 hFuel' hNext with
          ⟨i, hiLt, hiGe, hiKey, hiMin, hSet⟩ | ⟨hAbs, hApp⟩
        · refine Or.inl ⟨i, hiLt, by omega, hiKey, fun j hjLt hjGe hjLtI => ?_, hSet⟩
          by_cases hEqJ : j = idx.val
          · subst hEqJ; exact hKeyNe
          · exact hiMin j hjLt (by omega) hjLtI
        · refine Or.inr ⟨fun j hjLt hjGe => ?_, hApp⟩
          by_cases hEqJ : j = idx.val
          · subst hEqJ; exact hKeyNe
          · exact hAbs j hjLt (by omega)
    · simp only [hLt, ↓reduceIte] at hr
      rcases bind_eq_ok hr with ⟨vec, hPush, hr'⟩
      have hrEq : r = ControlFlow.done vec := (Result.ok_injective hr').symm
      subst hrEq
      have hOutEq : vec = out := Result.ok_injective hNext
      subst hOutEq
      have hGe : s.entries.val.length ≤ idx.val := by scalar_tac
      exact Or.inr ⟨fun j hLt' hLe => by omega, vec_push_ok_val s.entries vec (k, v) hPush⟩

theorem store_put_entries {K V : Type}
    (inst : core.cmp.PartialEq K K) (hEq : LawfulPartialEq inst)
    (s out : store.Store K V) (k : K) (v : V)
    (hPut : store.Store.put inst s k v = ok out) :
    (∃ (i : Nat) (hLt : i < s.entries.val.length),
      (s.entries.val[i]).1 = k ∧
      (∀ (j : Nat) (hLt' : j < s.entries.val.length), j < i → (s.entries.val[j]).1 ≠ k) ∧
      out.entries.val = s.entries.val.set i (k, v)) ∨
    ((∀ (j : Nat) (hLt' : j < s.entries.val.length), (s.entries.val[j]).1 ≠ k) ∧
     out.entries.val = s.entries.val ++ [(k, v)]) := by
  unfold store.Store.put at hPut
  rcases bind_eq_ok hPut with ⟨vec, hLoop, hRet⟩
  have hOutEq : out = { entries := vec } := (Result.ok_injective hRet).symm
  subst hOutEq
  rcases store_put_loop_entries inst hEq s k v vec s.entries.val.length 0#usize (by simp) hLoop with
    ⟨i, hiLt, _, hiKey, hiMin, hSet⟩ | ⟨hAbs, hApp⟩
  · exact Or.inl ⟨i, hiLt, hiKey, fun j hjLt hjLtI => hiMin j hjLt (Nat.zero_le _) hjLtI, hSet⟩
  · exact Or.inr ⟨fun j hjLt => hAbs j hjLt (Nat.zero_le _), hApp⟩

theorem store_put_preserves_keys_unique {K V : Type}
    (inst : core.cmp.PartialEq K K) (hEq : LawfulPartialEq inst)
    (s out : store.Store K V) (k : K) (v : V)
    (hUniq : StoreKeysUnique s)
    (hPut : store.Store.put inst s k v = ok out) :
    StoreKeysUnique out := by
  unfold StoreKeysUnique at hUniq ⊢
  rcases store_put_entries inst hEq s out k v hPut with
    ⟨i, hiLt, hiKey, _, hSet⟩ | ⟨hAbs, hApp⟩
  · rw [hSet, List.map_set]
    have hSame : (s.entries.val.map Prod.fst).set i k = s.entries.val.map Prod.fst := by
      have hiMap : i < (s.entries.val.map Prod.fst).length := by simp [hiLt]
      have hVal : (s.entries.val.map Prod.fst)[i]'hiMap = k := by simp [hiKey]
      rw [← hVal, List.set_getElem_self]
    rw [hSame]
    exact hUniq
  · rw [hApp, List.map_append, List.map_singleton]
    rw [List.nodup_append]
    refine ⟨hUniq, List.nodup_singleton k, ?_⟩
    intro x hx y hy hEqXY
    simp only [List.mem_singleton] at hy
    subst hy
    subst hEqXY
    rcases List.mem_map.mp hx with ⟨p, hpMem, hpFst⟩
    rcases List.mem_iff_getElem.mp hpMem with ⟨j, hjLt, hjEq⟩
    exact hAbs j hjLt (by rw [hjEq, hpFst])

theorem store_get_put_same {K V : Type}
    (inst : core.cmp.PartialEq K K) (hEq : LawfulPartialEq inst)
    (s out : store.Store K V) (k : K) (v : V)
    (hPut : store.Store.put inst s k v = ok out) :
    store.Store.get inst out k = ok (some v) := by
  rcases store_put_entries inst hEq s out k v hPut with
    ⟨i, hiLt, _, hiMin, hSet⟩ | ⟨hAbs, hApp⟩
  · have hiOut : i < out.entries.val.length := by simp [hSet, hiLt]
    apply store_get_of_first inst hEq out k v i hiOut
    · simp [hSet, List.getElem_set_self]
    · intro j hjLt hjLtI
      have hjLtS : j < s.entries.val.length := by simp [hSet] at hjLt; exact hjLt
      have hNe : i ≠ j := by omega
      simp only [hSet, List.getElem_set_ne hNe]
      exact hiMin j hjLtS hjLtI
  · have hiOut : s.entries.val.length < out.entries.val.length := by simp [hApp]
    apply store_get_of_first inst hEq out k v s.entries.val.length hiOut
    · simp [hApp]
    · intro j hjLt hjLtLen
      simp only [hApp, List.getElem_append_left hjLtLen]
      exact hAbs j hjLtLen

theorem store_get_put_other {K V : Type}
    (inst : core.cmp.PartialEq K K) (hEq : LawfulPartialEq inst)
    (s out : store.Store K V) (k k' : K) (v : V)
    (hNe : k' ≠ k)
    (hPut : store.Store.put inst s k v = ok out) :
    store.Store.get inst out k' = store.Store.get inst s k' := by
  rcases store_get_ok inst hEq s k' with ⟨o, ho⟩
  rw [ho]
  rcases store_put_entries inst hEq s out k v hPut with
    ⟨i, hiLt, hiKey, _, hSet⟩ | ⟨_, hApp⟩
  · cases o with
    | some w =>
      rcases store_get_spec inst hEq s k' (some w) ho with ⟨m, hmLt, hmEq, hmMin⟩
      have hmNeI : i ≠ m := by
        intro hEqIM
        subst hEqIM
        have hkEq : k = k' := by rw [← hiKey, hmEq]
        exact hNe hkEq.symm
      have hmOut : m < out.entries.val.length := by simp [hSet, hmLt]
      apply store_get_of_first inst hEq out k' w m hmOut
      · simp [hSet, List.getElem_set_ne hmNeI, hmEq]
      · intro j hjLt hjLtM
        have hjLtS : j < s.entries.val.length := by simp [hSet] at hjLt; exact hjLt
        by_cases hEqIJ : i = j
        · subst hEqIJ
          simp [hSet, List.getElem_set_self, hNe.symm]
        · simp only [hSet, List.getElem_set_ne hEqIJ]
          exact hmMin j hjLtS hjLtM
    | none =>
      have hAbs := store_get_spec inst hEq s k' none ho
      apply store_get_of_absent inst hEq out k'
      intro j hjLt
      have hjLtS : j < s.entries.val.length := by simp [hSet] at hjLt; exact hjLt
      by_cases hEqIJ : i = j
      · subst hEqIJ
        simp [hSet, List.getElem_set_self, hNe.symm]
      · simp only [hSet, List.getElem_set_ne hEqIJ]
        exact hAbs j hjLtS
  · cases o with
    | some w =>
      rcases store_get_spec inst hEq s k' (some w) ho with ⟨m, hmLt, hmEq, hmMin⟩
      have hmOut : m < out.entries.val.length := by simp [hApp]; omega
      apply store_get_of_first inst hEq out k' w m hmOut
      · simp [hApp, List.getElem_append_left hmLt, hmEq]
      · intro j hjLt hjLtM
        have hjLtS : j < s.entries.val.length := by omega
        simp only [hApp, List.getElem_append_left hjLtS]
        exact hmMin j hjLtS hjLtM
    | none =>
      have hAbs := store_get_spec inst hEq s k' none ho
      apply store_get_of_absent inst hEq out k'
      intro j hjLt
      by_cases hjLtS : j < s.entries.val.length
      · simp only [hApp, List.getElem_append_left hjLtS]
        exact hAbs j hjLtS
      · have hjEqLen : j = s.entries.val.length := by
          simp [hApp] at hjLt; omega
        subst hjEqLen
        simp [hApp, hNe.symm]

private theorem store_put_loop_value_unique {K V : Type}
    (inst : core.cmp.PartialEq K K) (hEq : LawfulPartialEq inst)
    (s : store.Store K V) (k : K) (v1 v2 : V)
    (out : alloc.vec.Vec (K × V)) :
    ∀ (fuel : Nat) (idx : Std.Usize),
      s.entries.val.length - idx.val ≤ fuel →
      store.Store.put_loop inst s k v1 idx = ok out →
      store.Store.put_loop inst s k v2 idx = ok out →
      v1 = v2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx hFuel h1 h2
    have hGe : s.entries.val.length ≤ idx.val :=
      Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hFuel)
    have hNotLt : ¬ (idx < alloc.vec.Vec.len s.entries) := by scalar_tac
    unfold store.Store.put_loop at h1 h2
    unfold loop at h1 h2
    rcases bind_eq_ok h1 with ⟨r1, hr1, hNext1⟩
    rcases bind_eq_ok h2 with ⟨r2, hr2, hNext2⟩
    unfold store.Store.put_loop.body at hr1 hr2
    simp only [hNotLt, ↓reduceIte] at hr1 hr2
    rcases bind_eq_ok hr1 with ⟨vec1, hP1, hr1'⟩
    rcases bind_eq_ok hr2 with ⟨vec2, hP2, hr2'⟩
    have hr1Eq := (Result.ok_injective hr1').symm
    have hr2Eq := (Result.ok_injective hr2').symm
    subst hr1Eq; subst hr2Eq
    have hv1Eq : vec1 = out := Result.ok_injective hNext1
    have hv2Eq : vec2 = out := Result.ok_injective hNext2
    subst hv1Eq; rw [hv2Eq] at hP2
    exact congrArg Prod.snd (vec_push_arg_unique s.entries (k, v1) (k, v2) vec1 hP1 hP2)
  | succ n ih =>
    intro idx hFuel h1 h2
    unfold store.Store.put_loop at h1 h2
    unfold loop at h1 h2
    rcases bind_eq_ok h1 with ⟨r1, hr1, hNext1⟩
    rcases bind_eq_ok h2 with ⟨r2, hr2, hNext2⟩
    unfold store.Store.put_loop.body at hr1 hr2
    by_cases hLt : idx < alloc.vec.Vec.len s.entries
    · have hLtNat : idx.val < s.entries.val.length := by scalar_tac
      simp only [hLt, ↓reduceIte] at hr1 hr2
      rw [vec_index_eq_ok s.entries idx hLtNat, bind_tc_ok] at hr1 hr2
      rcases hPair : s.entries.val[idx.val] with ⟨k0, v0⟩
      simp only [hPair] at hr1 hr2
      change
        (do
          let b ← inst.eq k0 k
          if b = true then do
            let ((t1, _), index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (K × V)) s.entries idx
            ok (ControlFlow.done (index_mut_back (t1, v1)))
          else do
            let index1 ← idx + 1#usize
            ok (ControlFlow.cont index1)) = ok r1 at hr1
      change
        (do
          let b ← inst.eq k0 k
          if b = true then do
            let ((t1, _), index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (K × V)) s.entries idx
            ok (ControlFlow.done (index_mut_back (t1, v2)))
          else do
            let index1 ← idx + 1#usize
            ok (ControlFlow.cont index1)) = ok r2 at hr2
      rcases hEq k0 k with ⟨b, hbEq, _⟩
      simp only [hbEq, bind_tc_ok] at hr1 hr2
      cases b with
      | true =>
        simp only [↓reduceIte] at hr1 hr2
        rcases vec_index_mut_eq_ok s.entries idx hLtNat with ⟨back, hIm, hBack⟩
        rw [hIm, hPair, bind_tc_ok] at hr1 hr2
        have hr1Eq := (Result.ok_injective hr1).symm
        have hr2Eq := (Result.ok_injective hr2).symm
        subst hr1Eq; subst hr2Eq
        have hOut1 := Result.ok_injective hNext1
        have hOut2 := Result.ok_injective hNext2
        have hBackEq := hOut1.trans hOut2.symm
        rw [hBack, hBack] at hBackEq
        exact congrArg Prod.snd (vec_set_arg_unique s.entries idx (k0, v1) (k0, v2) hLtNat hBackEq)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr1 hr2
        rcases usize_add_one_eq_ok idx s.entries.val.length hLtNat
          (alloc.vec.Vec.property s.entries) with ⟨idx1, hAddEq, hAddVal⟩
        rw [hAddEq, bind_tc_ok] at hr1 hr2
        have hr1Eq := (Result.ok_injective hr1).symm
        have hr2Eq := (Result.ok_injective hr2).symm
        subst hr1Eq; subst hr2Eq
        exact ih idx1 (by omega) hNext1 hNext2
    · simp only [hLt, ↓reduceIte] at hr1 hr2
      rcases bind_eq_ok hr1 with ⟨vec1, hP1, hr1'⟩
      rcases bind_eq_ok hr2 with ⟨vec2, hP2, hr2'⟩
      have hr1Eq := (Result.ok_injective hr1').symm
      have hr2Eq := (Result.ok_injective hr2').symm
      subst hr1Eq; subst hr2Eq
      have hv1Eq : vec1 = out := Result.ok_injective hNext1
      have hv2Eq : vec2 = out := Result.ok_injective hNext2
      subst hv1Eq; rw [hv2Eq] at hP2
      exact congrArg Prod.snd (vec_push_arg_unique s.entries (k, v1) (k, v2) vec1 hP1 hP2)

/-- `store.Store.put` is injective in the written value for any lawful `PartialEq` key type. -/
theorem store_put_value_unique {K V : Type}
    (inst : core.cmp.PartialEq K K) (hEq : LawfulPartialEq inst)
    (s out : store.Store K V) (k : K) (v1 v2 : V)
    (h1 : store.Store.put inst s k v1 = ok out)
    (h2 : store.Store.put inst s k v2 = ok out) :
    v1 = v2 := by
  unfold store.Store.put at h1 h2
  rcases bind_eq_ok h1 with ⟨vec1, hL1, h1'⟩
  rcases bind_eq_ok h2 with ⟨vec2, hL2, h2'⟩
  have hOut1 := Result.ok_injective h1'
  have hOut2 := Result.ok_injective h2'
  have hVecEq : vec1 = vec2 := by
    have h := congrArg store.Store.entries (hOut1.trans hOut2.symm)
    simpa using h
  subst hVecEq
  exact store_put_loop_value_unique inst hEq s k v1 v2 vec1 s.entries.val.length 0#usize
    (by simp) hL1 hL2

/-! ## Executing VM Tracking & Resource-Index Lemmas -/

def isExecutingVmFor (sb : CoreSandboxId) (entry : CoreVmId × CoreVm) : Bool :=
  decide (entry.2.sandbox = sb) &&
    match entry.2.status with
    | .Executing => true
    | _ => false

private theorem isExecutingVmFor_true_iff (sb : CoreSandboxId) (entry : CoreVmId × CoreVm) :
    isExecutingVmFor sb entry = true ↔
      entry.2.sandbox = sb ∧ entry.2.status = VmStatus.Executing := by
  unfold isExecutingVmFor
  cases entry.2.status <;> simp

/-- All VM IDs (as `Nat`) currently marked `VmStatus.Executing` for sandbox `sb`. -/
def executingVmsFor (world : CoreWorld) (sb : CoreSandboxId) : List Nat :=
  (world.vms.entries.val.filter (isExecutingVmFor sb)).map (fun entry => entry.1.val)

/-- Every VM entry belonging to sandbox `sb` in `world.vms` appears in `world.resource_indexes[sb].vms`. -/
def AllSandboxVmsIndexed (world : CoreWorld) (sb : CoreSandboxId) : Prop :=
  ∀ (vmId : CoreVmId) (vm : CoreVm),
    (vmId, vm) ∈ world.vms.entries.val →
    vm.sandbox = sb →
    ∃ idx : CoreResourceIndex,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.resource_indexes sb =
        ok (some idx) ∧
      vmId ∈ idx.vms.val

private theorem filter_set_of_filter_nil {α : Type} (l : List α) (p : α → Bool)
    (i : Nat) (x : α) (hiLt : i < l.length)
    (hNil : l.filter p = []) :
    (l.set i x).filter p = if p x then [x] else [] := by
  have hSplit : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    calc l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
      _ = l.take i ++ l[i] :: l.drop (i + 1) := by rw [List.drop_eq_getElem_cons hiLt]
  rw [hSplit, List.filter_append, List.filter_cons] at hNil
  have hParts := List.append_eq_nil_iff.mp hNil
  have hTakeNil : (l.take i).filter p = [] := hParts.1
  have hDropNil : (l.drop (i + 1)).filter p = [] := by
    have hR := hParts.2
    split at hR
    · exact absurd hR (List.cons_ne_nil _ _)
    · exact hR
  rw [List.set_eq_take_append_cons_drop, if_pos hiLt, List.filter_append, List.filter_cons,
    hTakeNil, hDropNil]
  cases p x <;> simp

private theorem filter_map_set_eq {α β : Type} (l : List α) (p : α → Bool) (f : α → β)
    (i : Nat) (x : α) (hiLt : i < l.length)
    (hPred : p x = p l[i]) (hVal : f x = f l[i]) :
    ((l.set i x).filter p).map f = (l.filter p).map f := by
  have hSplit : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    calc l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
      _ = l.take i ++ l[i] :: l.drop (i + 1) := by rw [List.drop_eq_getElem_cons hiLt]
  rw [List.set_eq_take_append_cons_drop, if_pos hiLt, List.filter_append, List.filter_cons]
  conv_rhs => rw [hSplit, List.filter_append, List.filter_cons]
  rw [hPred]
  cases hp : p l[i] with
  | false => simp
  | true => simp [hVal]

theorem executingVmsFor_put_non_executing_new
    (world : CoreWorld) (nextVms : store.Store CoreVmId CoreVm)
    (sb : CoreSandboxId) (vmId : CoreVmId) (vm : CoreVm)
    (hPut : store.Store.put VmId.Insts.CoreCmpPartialEqVmId world.vms vmId vm = ok nextVms)
    (hFresh : store.Store.get VmId.Insts.CoreCmpPartialEqVmId world.vms vmId = ok none)
    (hNotExec : vm.sandbox ≠ sb ∨ vm.status ≠ VmStatus.Executing) :
    executingVmsFor { world with vms := nextVms } sb = executingVmsFor world sb := by
  rcases store_put_entries VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq
    world.vms nextVms vmId vm hPut with ⟨i, hiLt, hiKey, _, _⟩ | ⟨_, hApp⟩
  · have hAbs := (store_get_none_iff VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq
      world.vms vmId).mp hFresh
    exfalso
    apply hAbs (world.vms.entries.val[i]).2
    have hPair : world.vms.entries.val[i] = (vmId, (world.vms.entries.val[i]).2) :=
      Prod.ext hiKey rfl
    rw [← hPair]
    exact List.getElem_mem hiLt
  · have hFalse : isExecutingVmFor sb (vmId, vm) = false := by
      cases h : isExecutingVmFor sb (vmId, vm) with
      | false => rfl
      | true =>
        rcases (isExecutingVmFor_true_iff sb (vmId, vm)).mp h with ⟨hSb, hSt⟩
        exact hNotExec.elim (fun hne => absurd hSb hne) (fun hne => absurd hSt hne)
    simp [executingVmsFor, hApp, List.filter_append, hFalse]

theorem executingVmsFor_put_non_executing_replace
    (world : CoreWorld) (nextVms : store.Store CoreVmId CoreVm)
    (sb : CoreSandboxId) (vmId : CoreVmId) (old vm : CoreVm)
    (hPut : store.Store.put VmId.Insts.CoreCmpPartialEqVmId world.vms vmId vm = ok nextVms)
    (hOld : store.Store.get VmId.Insts.CoreCmpPartialEqVmId world.vms vmId = ok (some old))
    (hOldNotExec : old.sandbox ≠ sb ∨ old.status ≠ VmStatus.Executing)
    (hNotExec : vm.sandbox ≠ sb ∨ vm.status ≠ VmStatus.Executing) :
    executingVmsFor { world with vms := nextVms } sb = executingVmsFor world sb := by
  have hNewFalse : isExecutingVmFor sb (vmId, vm) = false := by
    cases h : isExecutingVmFor sb (vmId, vm) with
    | false => rfl
    | true =>
      rcases (isExecutingVmFor_true_iff sb (vmId, vm)).mp h with ⟨hSb, hSt⟩
      exact hNotExec.elim (fun hne => absurd hSb hne) (fun hne => absurd hSt hne)
  rcases store_put_entries VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq
    world.vms nextVms vmId vm hPut with ⟨i, hiLt, hiKey, hiMin, hSet⟩ | ⟨_, hApp⟩
  · have hOldAtI : world.vms.entries.val[i] = (vmId, old) := by
      have hFirst := store_get_of_first VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq
        world.vms vmId (world.vms.entries.val[i]).2 i hiLt (Prod.ext hiKey rfl) hiMin
      have hEqOpt := Result.ok_injective (hFirst.symm.trans hOld)
      exact Prod.ext hiKey (Option.some.inj hEqOpt)
    have hOldFalse : isExecutingVmFor sb (world.vms.entries.val[i]) = false := by
      rw [hOldAtI]
      cases h : isExecutingVmFor sb (vmId, old) with
      | false => rfl
      | true =>
        rcases (isExecutingVmFor_true_iff sb (vmId, old)).mp h with ⟨hSb, hSt⟩
        exact hOldNotExec.elim (fun hne => absurd hSb hne) (fun hne => absurd hSt hne)
    unfold executingVmsFor
    dsimp only
    rw [hSet]
    exact filter_map_set_eq world.vms.entries.val (isExecutingVmFor sb) (fun e => e.1.val)
      i (vmId, vm) hiLt (hNewFalse.trans hOldFalse.symm) (by simp [hOldAtI])
  · simp [executingVmsFor, hApp, List.filter_append, hNewFalse]

theorem executingVmsFor_put_non_executing_clears_singleton
    (world : CoreWorld) (nextVms : store.Store CoreVmId CoreVm)
    (sb : CoreSandboxId) (vmId : CoreVmId) (vm : CoreVm)
    (hPut : store.Store.put VmId.Insts.CoreCmpPartialEqVmId world.vms vmId vm = ok nextVms)
    (hUniq : StoreKeysUnique world.vms)
    (hSingle : ∀ x ∈ executingVmsFor world sb, x = vmId.val)
    (hNotExec : vm.sandbox ≠ sb ∨ vm.status ≠ VmStatus.Executing) :
    executingVmsFor { world with vms := nextVms } sb = [] := by
  have hNewFalse : isExecutingVmFor sb (vmId, vm) = false := by
    cases h : isExecutingVmFor sb (vmId, vm) with
    | false => rfl
    | true =>
      rcases (isExecutingVmFor_true_iff sb (vmId, vm)).mp h with ⟨hSb, hSt⟩
      exact hNotExec.elim (fun hne => absurd hSb hne) (fun hne => absurd hSt hne)
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  rcases List.mem_map.mp hx with ⟨entry, hEntryF, hxVal⟩
  rcases List.mem_filter.mp hEntryF with ⟨hEntryMem, hEntryExec⟩
  rcases store_put_entries VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq
    world.vms nextVms vmId vm hPut with ⟨i, hiLt, hiKey, _, hSet⟩ | ⟨hAbs, hApp⟩
  · rw [hSet] at hEntryMem
    rcases List.mem_iff_getElem.mp hEntryMem with ⟨j, hjLt, hjEq⟩
    have hjLtS : j < world.vms.entries.val.length := by simp at hjLt; exact hjLt
    by_cases hEqIJ : i = j
    · subst hEqIJ
      rw [List.getElem_set_self] at hjEq
      rw [← hjEq, hNewFalse] at hEntryExec
      exact Bool.false_ne_true hEntryExec
    · rw [List.getElem_set_ne hEqIJ] at hjEq
      have hOldMem : entry ∈ world.vms.entries.val := by
        rw [← hjEq]; exact List.getElem_mem hjLtS
      have hInOld : x ∈ executingVmsFor world sb := by
        unfold executingVmsFor
        exact List.mem_map.mpr ⟨entry, List.mem_filter.mpr ⟨hOldMem, hEntryExec⟩, hxVal⟩
      have hXEq : x = vmId.val := hSingle x hInOld
      have hKeyEq : entry.1 = vmId := UScalar.eq_of_val_eq (by rw [hxVal, hXEq])
      have hMapLen : (world.vms.entries.val.map Prod.fst).length =
          world.vms.entries.val.length := List.length_map _
      have hMapEq : (world.vms.entries.val.map Prod.fst)[j]'(by omega) =
          (world.vms.entries.val.map Prod.fst)[i]'(by omega) := by
        simp [hjEq, hKeyEq, hiKey]
      exact hEqIJ ((List.Nodup.getElem_inj_iff hUniq).mp hMapEq).symm
  · rw [hApp] at hEntryMem
    rcases List.mem_append.mp hEntryMem with hOldMem | hNewMem
    · have hInOld : x ∈ executingVmsFor world sb := by
        unfold executingVmsFor
        exact List.mem_map.mpr ⟨entry, List.mem_filter.mpr ⟨hOldMem, hEntryExec⟩, hxVal⟩
      have hXEq : x = vmId.val := hSingle x hInOld
      have hKeyEq : entry.1 = vmId := UScalar.eq_of_val_eq (by rw [hxVal, hXEq])
      rcases List.mem_iff_getElem.mp hOldMem with ⟨j, hjLt, hjEq⟩
      exact hAbs j hjLt (by rw [hjEq, hKeyEq])
    · simp only [List.mem_singleton] at hNewMem
      rw [hNewMem, hNewFalse] at hEntryExec
      exact Bool.false_ne_true hEntryExec

theorem executingVmsFor_put_executing_from_empty
    (world : CoreWorld) (nextVms : store.Store CoreVmId CoreVm)
    (sb : CoreSandboxId) (vmId : CoreVmId) (vm : CoreVm)
    (hPut : store.Store.put VmId.Insts.CoreCmpPartialEqVmId world.vms vmId vm = ok nextVms)
    (hEmpty : executingVmsFor world sb = [])
    (hSb : vm.sandbox = sb)
    (hExec : vm.status = VmStatus.Executing) :
    executingVmsFor { world with vms := nextVms } sb = [vmId.val] := by
  have hFiltNil : world.vms.entries.val.filter (isExecutingVmFor sb) = [] := by
    unfold executingVmsFor at hEmpty
    exact List.map_eq_nil_iff.mp hEmpty
  have hNewTrue : isExecutingVmFor sb (vmId, vm) = true :=
    (isExecutingVmFor_true_iff sb (vmId, vm)).mpr ⟨hSb, hExec⟩
  rcases store_put_entries VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq
    world.vms nextVms vmId vm hPut with ⟨i, hiLt, _, _, hSet⟩ | ⟨_, hApp⟩
  · unfold executingVmsFor
    dsimp only
    rw [hSet, filter_set_of_filter_nil world.vms.entries.val (isExecutingVmFor sb) i (vmId, vm) hiLt hFiltNil]
    simp [hNewTrue]
  · simp [executingVmsFor, hApp, List.filter_append, hFiltNil, hNewTrue]

theorem executingVmsFor_put_executing_same
    (world : CoreWorld) (nextVms : store.Store CoreVmId CoreVm)
    (sb : CoreSandboxId) (vmId : CoreVmId) (old vm : CoreVm)
    (hPut : store.Store.put VmId.Insts.CoreCmpPartialEqVmId world.vms vmId vm = ok nextVms)
    (hOld : store.Store.get VmId.Insts.CoreCmpPartialEqVmId world.vms vmId = ok (some old))
    (hOldSb : old.sandbox = sb)
    (hOldExec : old.status = VmStatus.Executing)
    (hSb : vm.sandbox = sb)
    (hExec : vm.status = VmStatus.Executing) :
    executingVmsFor { world with vms := nextVms } sb = executingVmsFor world sb := by
  have hNewTrue : isExecutingVmFor sb (vmId, vm) = true :=
    (isExecutingVmFor_true_iff sb (vmId, vm)).mpr ⟨hSb, hExec⟩
  rcases store_put_entries VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq
    world.vms nextVms vmId vm hPut with ⟨i, hiLt, hiKey, hiMin, hSet⟩ | ⟨hAbs, _⟩
  · have hOldAtI : world.vms.entries.val[i] = (vmId, old) := by
      have hFirst := store_get_of_first VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq
        world.vms vmId (world.vms.entries.val[i]).2 i hiLt (Prod.ext hiKey rfl) hiMin
      have hEqOpt := Result.ok_injective (hFirst.symm.trans hOld)
      exact Prod.ext hiKey (Option.some.inj hEqOpt)
    have hOldTrue : isExecutingVmFor sb (world.vms.entries.val[i]) = true := by
      rw [hOldAtI]
      exact (isExecutingVmFor_true_iff sb (vmId, old)).mpr ⟨hOldSb, hOldExec⟩
    unfold executingVmsFor
    dsimp only
    rw [hSet]
    exact filter_map_set_eq world.vms.entries.val (isExecutingVmFor sb) (fun e => e.1.val)
      i (vmId, vm) hiLt (hNewTrue.trans hOldTrue.symm) (by simp [hOldAtI])
  · exfalso
    have hMem := store_get_some_mem VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq
      world.vms vmId old hOld
    rcases List.mem_iff_getElem.mp hMem with ⟨j, hjLt, hjEq⟩
    exact hAbs j hjLt (by rw [hjEq])

/-! ## `resource_index`, `worker.insert_unique`, and `worker.put_vm` -/

private theorem clone_vec_id_eq {T : Type} (inst : core.clone.Clone T)
    (hId : ∀ x : T, inst.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  unfold alloc.vec.CloneVec.clone
  rcases wp_spec_exists (Slice.clone_spec (s := v.slice) (fun x _ => hId x)) with
    ⟨s', hs', hEq⟩
  rw [hs', ← hEq, bind_tc_ok]

theorem resource_index_of_get_some (world : CoreWorld) (sb : CoreSandboxId)
    (idx : CoreResourceIndex)
    (hGet : store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId
      world.resource_indexes sb = ok (some idx)) :
    model.World.resource_index world sb = ok idx := by
  unfold model.World.resource_index
  rw [hGet, bind_tc_ok]
  simp only [core.option.OptionShared0T.cloned,
    model.ResourceIndex.Insts.CoreCloneClone.clone,
    clone_vec_id_eq ids.VmId.Insts.CoreCloneClone (fun _ => rfl),
    clone_vec_id_eq ids.NetSlotId.Insts.CoreCloneClone (fun _ => rfl),
    clone_vec_id_eq ids.SnapshotId.Insts.CoreCloneClone (fun _ => rfl),
    bind_tc_ok, core.option.Option.unwrap_or_default]

private theorem insert_unique_copy_loop_mem (vs : alloc.vec.Vec CoreVmId) :
    ∀ (fuel : Nat) (idx : Std.Usize) (acc out : alloc.vec.Vec CoreVmId),
      vs.val.length - idx.val ≤ fuel →
      worker.insert_unique_loop0_loop0 ids.VmId.Insts.CoreCloneClone vs idx acc = ok out →
      (∀ x ∈ acc.val, x ∈ out.val) ∧
      (∀ (j : Nat) (hjLt : j < vs.val.length), idx.val ≤ j → vs.val[j] ∈ out.val) := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx acc out hFuel hLoop
    have hGe : vs.val.length ≤ idx.val :=
      Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hFuel)
    have hNotLt : ¬ (idx < alloc.vec.Vec.len vs) := by scalar_tac
    unfold worker.insert_unique_loop0_loop0 at hLoop
    unfold loop at hLoop
    rcases bind_eq_ok hLoop with ⟨r, hr, hNext⟩
    unfold worker.insert_unique_loop0_loop0.body at hr
    simp only [hNotLt, ↓reduceIte] at hr
    have hrEq : r = ControlFlow.done acc := (Result.ok_injective hr).symm
    subst hrEq
    have hOutEq : acc = out := Result.ok_injective hNext
    subst hOutEq
    exact ⟨fun x hx => hx, fun j hjLt hjGe => by omega⟩
  | succ n ih =>
    intro idx acc out hFuel hLoop
    unfold worker.insert_unique_loop0_loop0 at hLoop
    unfold loop at hLoop
    rcases bind_eq_ok hLoop with ⟨r, hr, hNext⟩
    unfold worker.insert_unique_loop0_loop0.body at hr
    dsimp only at hr
    by_cases hLt : idx < alloc.vec.Vec.len vs
    · have hLtVal : idx.val < vs.val.length := by scalar_tac
      rw [if_pos hLt, vec_index_eq_ok vs idx hLtVal, bind_tc_ok] at hr
      have hClone : ids.VmId.Insts.CoreCloneClone.clone vs.val[idx.val] = ok vs.val[idx.val] := rfl
      rw [hClone, bind_tc_ok] at hr
      rcases bind_eq_ok hr with ⟨acc1, hPush, hr'⟩
      rcases usize_add_one_eq_ok idx vs.val.length hLtVal (alloc.vec.Vec.property vs) with
        ⟨idx1, hAddEq, hAddVal⟩
      rw [hAddEq, bind_tc_ok] at hr'
      have hrEq : r = ControlFlow.cont (idx1, acc1) := (Result.ok_injective hr').symm
      subst hrEq
      have hAcc1Val : acc1.val = acc.val ++ [vs.val[idx.val]] :=
        vec_push_ok_val acc acc1 vs.val[idx.val] hPush
      rcases ih idx1 acc1 out (by omega) hNext with ⟨hAcc1Sub, hTailSub⟩
      refine ⟨fun x hx => hAcc1Sub x (by rw [hAcc1Val]; exact List.mem_append_left _ hx), ?_⟩
      intro j hjLt hjGe
      by_cases hEqJ : j = idx.val
      · subst hEqJ
        exact hAcc1Sub vs.val[idx.val] (by rw [hAcc1Val]; simp)
      · exact hTailSub j hjLt (by omega)
    · simp only [hLt, ↓reduceIte] at hr
      have hrEq : r = ControlFlow.done acc := (Result.ok_injective hr).symm
      subst hrEq
      have hOutEq : acc = out := Result.ok_injective hNext
      subst hOutEq
      have hGe : vs.val.length ≤ idx.val := by scalar_tac
      exact ⟨fun x hx => hx, fun j hjLt hjGe => by omega⟩

private theorem insert_unique_loop_mem (vs out : alloc.vec.Vec CoreVmId) (v : CoreVmId) :
    ∀ (fuel : Nat) (idx : Std.Usize),
      vs.val.length - idx.val ≤ fuel →
      (∀ (j : Nat) (hjLt : j < vs.val.length), j < idx.val → vs.val[j] ≠ v) →
      worker.insert_unique_loop0 ids.VmId.Insts.CoreCloneClone
        VmId.Insts.CoreCmpPartialEqVmId vs v idx = ok out →
      v ∈ out.val ∧ ∀ x ∈ vs.val, x ∈ out.val := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx hFuel _ hLoop
    have hGe : vs.val.length ≤ idx.val :=
      Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hFuel)
    have hNotLt : ¬ (idx < alloc.vec.Vec.len vs) := by scalar_tac
    unfold worker.insert_unique_loop0 at hLoop
    unfold loop at hLoop
    rcases bind_eq_ok hLoop with ⟨r, hr, hNext⟩
    unfold worker.insert_unique_loop0.body at hr
    simp only [hNotLt, ↓reduceIte] at hr
    rcases bind_eq_ok hr with ⟨head, hPush, hr'⟩
    rcases bind_eq_ok hr' with ⟨res, hCopy, hr''⟩
    have hrEq : r = ControlFlow.done res := (Result.ok_injective hr'').symm
    subst hrEq
    have hOutEq : res = out := Result.ok_injective hNext
    subst hOutEq
    have hHeadVal : head.val = [v] := by
      have h := vec_push_ok_val (alloc.vec.Vec.new CoreVmId) head v hPush
      simpa using h
    rcases insert_unique_copy_loop_mem vs vs.val.length 0#usize head res (by simp) hCopy with
      ⟨hHeadSub, hAllSub⟩
    refine ⟨hHeadSub v (by simp [hHeadVal]), ?_⟩
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨j, hjLt, hjEq⟩
    rw [← hjEq]
    exact hAllSub j hjLt (Nat.zero_le _)
  | succ n ih =>
    intro idx hFuel hPrefix hLoop
    unfold worker.insert_unique_loop0 at hLoop
    unfold loop at hLoop
    rcases bind_eq_ok hLoop with ⟨r, hr, hNext⟩
    unfold worker.insert_unique_loop0.body at hr
    by_cases hLt : idx < alloc.vec.Vec.len vs
    · have hLtVal : idx.val < vs.val.length := by scalar_tac
      rw [if_pos hLt, vec_index_eq_ok vs idx hLtVal, bind_tc_ok] at hr
      rcases vmId_lawful_eq vs.val[idx.val] v with ⟨bEq, hbEq, hbIff⟩
      rw [hbEq, bind_tc_ok] at hr
      cases bEq with
      | true =>
        simp only [↓reduceIte] at hr
        have hrEq : r = ControlFlow.done vs := (Result.ok_injective hr).symm
        subst hrEq
        have hOutEq : vs = out := Result.ok_injective hNext
        subst hOutEq
        refine ⟨?_, fun x hx => hx⟩
        rw [← hbIff.mp rfl]
        exact List.getElem_mem hLtVal
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        rcases usize_add_one_eq_ok idx vs.val.length hLtVal (alloc.vec.Vec.property vs) with
          ⟨idx1, hAddEq, hAddVal⟩
        rw [hAddEq, bind_tc_ok] at hr
        have hrEq : r = ControlFlow.cont idx1 := (Result.ok_injective hr).symm
        subst hrEq
        have hPrefix' : ∀ (j : Nat) (hjLt : j < vs.val.length), j < idx1.val → vs.val[j] ≠ v := by
          intro j hjLt hjLt1
          by_cases hEqJ : j = idx.val
          · subst hEqJ; exact fun h => Bool.false_ne_true (hbIff.mpr h)
          · exact hPrefix j hjLt (by omega)
        exact ih idx1 (by omega) hPrefix' hNext
    · simp only [hLt, ↓reduceIte] at hr
      rcases bind_eq_ok hr with ⟨head, hPush, hr'⟩
      rcases bind_eq_ok hr' with ⟨res, hCopy, hr''⟩
      have hrEq : r = ControlFlow.done res := (Result.ok_injective hr'').symm
      subst hrEq
      have hOutEq : res = out := Result.ok_injective hNext
      subst hOutEq
      have hHeadVal : head.val = [v] := by
        have h := vec_push_ok_val (alloc.vec.Vec.new CoreVmId) head v hPush
        simpa using h
      rcases insert_unique_copy_loop_mem vs vs.val.length 0#usize head res (by simp) hCopy with
        ⟨hHeadSub, hAllSub⟩
      refine ⟨hHeadSub v (by simp [hHeadVal]), ?_⟩
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨j, hjLt, hjEq⟩
      rw [← hjEq]
      exact hAllSub j hjLt (Nat.zero_le _)

theorem insert_unique_vmId_mem (vs out : alloc.vec.Vec CoreVmId) (v : CoreVmId)
    (h : worker.insert_unique ids.VmId.Insts.CoreCloneClone
      VmId.Insts.CoreCmpPartialEqVmId vs v = ok out) :
    v ∈ out.val ∧ ∀ x ∈ vs.val, x ∈ out.val :=
  insert_unique_loop_mem vs out v vs.val.length 0#usize (by simp)
    (fun _ _ hLt => by simp at hLt) h

theorem put_vm_preserves_vms_keys_unique
    (world next : CoreWorld) (vmId : CoreVmId) (vm : CoreVm)
    (hUniq : StoreKeysUnique world.vms)
    (hPut : worker.put_vm world vmId vm = ok next) :
    StoreKeysUnique next.vms := by
  unfold worker.put_vm worker.register_vm at hPut
  rcases bind_eq_ok hPut with ⟨w1, hw1, hRest⟩
  rcases bind_eq_ok hw1 with ⟨idx, _, hw1'⟩
  rcases bind_eq_ok hw1' with ⟨vs', _, hw1''⟩
  rcases bind_eq_ok hw1'' with ⟨ri', _, hw1'''⟩
  have hW1Eq : w1 = { world with resource_indexes := ri' } := (Result.ok_injective hw1''').symm
  subst hW1Eq
  rcases bind_eq_ok hRest with ⟨vms', hPutVms, hNext⟩
  have hNextEq : next = { world with resource_indexes := ri', vms := vms' } :=
    (Result.ok_injective hNext).symm
  subst hNextEq
  exact store_put_preserves_keys_unique VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq
    world.vms vms' vmId vm hUniq hPutVms

theorem put_vm_preserves_all_indexed
    (world next : CoreWorld) (vmId : CoreVmId) (vm : CoreVm) (sb : CoreSandboxId)
    (hIdx : AllSandboxVmsIndexed world sb)
    (hPut : worker.put_vm world vmId vm = ok next) :
    AllSandboxVmsIndexed next sb := by
  unfold worker.put_vm at hPut
  rcases bind_eq_ok hPut with ⟨w1, hReg, hRest⟩
  rcases bind_eq_ok hRest with ⟨vms', hPutVms, hNext⟩
  have hNextEq : next = { w1 with vms := vms' } := (Result.ok_injective hNext).symm
  subst hNextEq
  unfold worker.register_vm at hReg
  rcases bind_eq_ok hReg with ⟨idx, hResIdx, hReg1⟩
  rcases bind_eq_ok hReg1 with ⟨vs', hIns, hReg2⟩
  rcases bind_eq_ok hReg2 with ⟨ri', hPutRi, hW1⟩
  have hW1Eq : w1 = { world with resource_indexes := ri' } := (Result.ok_injective hW1).symm
  subst hW1Eq
  rcases insert_unique_vmId_mem idx.vms vs' vmId hIns with ⟨hVmIn, hOldSub⟩
  intro k w hMem hWSb
  have hOldOrNew : (k, w) = (vmId, vm) ∨ (k, w) ∈ world.vms.entries.val := by
    rcases store_put_entries VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq
      world.vms vms' vmId vm hPutVms with ⟨i, hiLt, _, _, hSet⟩ | ⟨_, hApp⟩
    · rw [hSet] at hMem
      rcases List.mem_iff_getElem.mp hMem with ⟨j, hjLt, hjEq⟩
      by_cases hEqIJ : i = j
      · subst hEqIJ
        rw [List.getElem_set_self] at hjEq
        exact Or.inl hjEq.symm
      · rw [List.getElem_set_ne hEqIJ] at hjEq
        have hjLtS : j < world.vms.entries.val.length := by simp at hjLt; exact hjLt
        exact Or.inr (by rw [← hjEq]; exact List.getElem_mem hjLtS)
    · rw [hApp] at hMem
      rcases List.mem_append.mp hMem with hOld | hNew
      · exact Or.inr hOld
      · exact Or.inl (List.mem_singleton.mp hNew)
  by_cases hSameSb : vm.sandbox = sb
  · refine ⟨{ idx with vms := vs' }, ?_, ?_⟩
    · rw [hSameSb] at hPutRi
      exact store_get_put_same SandboxId.Insts.CoreCmpPartialEqSandboxId sandboxId_lawful_eq
        world.resource_indexes ri' sb { idx with vms := vs' } hPutRi
    · rcases hOldOrNew with hNew | hOld
      · have hKEq : k = vmId := congrArg Prod.fst hNew
        rw [hKEq]
        exact hVmIn
      · rcases hIdx k w hOld hWSb with ⟨idxOld, hOldGet, hKInOld⟩
        rw [hSameSb] at hResIdx
        have hIdxEq : idxOld = idx := by
          have hResOld := resource_index_of_get_some world sb idxOld hOldGet
          exact Result.ok_injective (hResOld.symm.trans hResIdx)
        subst hIdxEq
        exact hOldSub k hKInOld
  · rcases hOldOrNew with hNew | hOld
    · have hWEq : w = vm := congrArg Prod.snd hNew
      exact absurd (by rw [← hWEq]; exact hWSb) hSameSb
    · rcases hIdx k w hOld hWSb with ⟨idxOld, hOldGet, hKInOld⟩
      refine ⟨idxOld, ?_, hKInOld⟩
      have hOther := store_get_put_other SandboxId.Insts.CoreCmpPartialEqSandboxId
        sandboxId_lawful_eq world.resource_indexes ri' vm.sandbox sb { idx with vms := vs' }
        (Ne.symm hSameSb) hPutRi
      rw [hOther, hOldGet]

/-! ## Emptiness of `executingVmsFor` from Resource-Index Checks -/

private theorem vmStatus_ne_eq_ok (a b : VmStatus) (r : Bool)
    (h : core.cmp.PartialEq.ne.trait_default VmStatus.Insts.CoreCmpPartialEqVmStatus a b = ok r) :
    r = true ↔ a ≠ b := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    VmStatus.Insts.CoreCmpPartialEqVmStatus.eq] at h
  cases a <;> cases b <;>
    simp [VmStatus.read_discriminant] at h <;>
    (subst h; simp)

/-- General emptiness lemma: if every indexed VM for `sb` is not `Executing` and all VMs
belonging to `sb` are indexed, then `executingVmsFor world sb = []`.
Once `qedup sync` extracts `worker.indexed_no_executing_vm`, `indexed_no_executing_vm_implies_empty`
is a direct corollary. -/
theorem executingVmsFor_eq_nil_of_indexed_no_executing
    (world : CoreWorld) (sb : CoreSandboxId)
    (hIdx : AllSandboxVmsIndexed world sb)
    (hUniq : StoreKeysUnique world.vms)
    (hNone : ∀ (idx : CoreResourceIndex),
      model.World.resource_index world sb = ok idx →
      ∀ vi ∈ idx.vms.val,
        ∃ vm, store.Store.get VmId.Insts.CoreCmpPartialEqVmId world.vms vi = ok (some vm) ∧
              vm.status ≠ VmStatus.Executing) :
    executingVmsFor world sb = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  rcases List.mem_map.mp hx with ⟨⟨vmId, vm⟩, hEntryF, _⟩
  rcases List.mem_filter.mp hEntryF with ⟨hMem, hExec⟩
  rcases (isExecutingVmFor_true_iff sb (vmId, vm)).mp hExec with ⟨hSb, hSt⟩
  rcases hIdx vmId vm hMem hSb with ⟨idx, hRiGet, hInIdx⟩
  rcases hNone idx (resource_index_of_get_some world sb idx hRiGet) vmId hInIdx with
    ⟨vm', hVmGet, hNotExec⟩
  have hExact := store_get_some_of_unique_mem VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq
    world.vms vmId vm hUniq hMem
  have hVmEq : vm' = vm := Option.some.inj (Result.ok_injective (hVmGet.symm.trans hExact))
  exact hNotExec (hVmEq ▸ hSt)

private theorem indexed_vms_closed_loop_spec
    (world : CoreWorld) (idx : CoreResourceIndex) :
    ∀ (fuel : Nat) (cursor : Std.Usize),
      idx.vms.val.length - cursor.val ≤ fuel →
      publication.indexed_vms_closed_loop world idx cursor = ok true →
      ∀ (j : Nat) (hjLt : j < idx.vms.val.length), cursor.val ≤ j →
        ∃ vm, store.Store.get VmId.Insts.CoreCmpPartialEqVmId world.vms idx.vms.val[j] =
                ok (some vm) ∧
              (vm.status = VmStatus.Stopped ∨ vm.status = VmStatus.Reclaimed) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cursor hFuel _ j hjLt hjGe
    have hGe : idx.vms.val.length ≤ cursor.val :=
      Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hFuel)
    omega
  | succ n ih =>
    intro cursor hFuel hLoop j hjLt hjGe
    unfold publication.indexed_vms_closed_loop at hLoop
    unfold loop at hLoop
    rcases bind_eq_ok hLoop with ⟨r, hr, hNext⟩
    unfold publication.indexed_vms_closed_loop.body at hr
    by_cases hLt : cursor < alloc.vec.Vec.len idx.vms
    · have hLtVal : cursor.val < idx.vms.val.length := by scalar_tac
      rw [if_pos hLt, vec_index_eq_ok idx.vms cursor hLtVal, bind_tc_ok] at hr
      rcases bind_eq_ok hr with ⟨o, hGet, hr'⟩
      cases o with
      | none =>
        have hrEq : r = ControlFlow.done false := (Result.ok_injective hr').symm
        subst hrEq
        simp at hNext
      | some vm =>
        rcases bind_eq_ok hr' with ⟨bNotStopped, hNeS, hr''⟩
        have hNeSIff := vmStatus_ne_eq_ok vm.status VmStatus.Stopped bNotStopped hNeS
        cases bNotStopped with
        | false =>
          have hStopped : vm.status = VmStatus.Stopped := by
            by_contra hne
            exact Bool.false_ne_true (hNeSIff.mpr hne)
          simp only [Bool.false_eq_true, ↓reduceIte] at hr''
          rcases usize_add_one_eq_ok cursor idx.vms.val.length hLtVal
            (alloc.vec.Vec.property idx.vms) with ⟨cursor1, hAddEq, hAddVal⟩
          rw [hAddEq, bind_tc_ok] at hr''
          have hrEq : r = ControlFlow.cont cursor1 := (Result.ok_injective hr'').symm
          subst hrEq
          by_cases hEqJ : j = cursor.val
          · subst hEqJ; exact ⟨vm, hGet, Or.inl hStopped⟩
          · exact ih cursor1 (by omega) hNext j hjLt (by omega)
        | true =>
          simp only [↓reduceIte] at hr''
          rcases bind_eq_ok hr'' with ⟨bNotRec, hNeR, hr'''⟩
          have hNeRIff := vmStatus_ne_eq_ok vm.status VmStatus.Reclaimed bNotRec hNeR
          cases bNotRec with
          | true =>
            simp only [↓reduceIte] at hr'''
            have hrEq : r = ControlFlow.done false := (Result.ok_injective hr''').symm
            subst hrEq
            simp at hNext
          | false =>
            have hReclaimed : vm.status = VmStatus.Reclaimed := by
              by_contra hne
              exact Bool.false_ne_true (hNeRIff.mpr hne)
            simp only [Bool.false_eq_true, ↓reduceIte] at hr'''
            rcases usize_add_one_eq_ok cursor idx.vms.val.length hLtVal
              (alloc.vec.Vec.property idx.vms) with ⟨cursor1, hAddEq, hAddVal⟩
            rw [hAddEq, bind_tc_ok] at hr'''
            have hrEq : r = ControlFlow.cont cursor1 := (Result.ok_injective hr''').symm
            subst hrEq
            by_cases hEqJ : j = cursor.val
            · subst hEqJ; exact ⟨vm, hGet, Or.inr hReclaimed⟩
            · exact ih cursor1 (by omega) hNext j hjLt (by omega)
    · have hGe : idx.vms.val.length ≤ cursor.val := by scalar_tac
      omega

theorem indexed_vms_closed_implies_empty
    (world : CoreWorld) (sb : CoreSandboxId)
    (hIdx : AllSandboxVmsIndexed world sb)
    (hUniq : StoreKeysUnique world.vms)
    (hClosed : publication.indexed_vms_closed world sb = ok true) :
    executingVmsFor world sb = [] := by
  apply executingVmsFor_eq_nil_of_indexed_no_executing world sb hIdx hUniq
  intro idx hRi vi hViMem
  unfold publication.indexed_vms_closed at hClosed
  rcases bind_eq_ok hClosed with ⟨idx', hRi', hLoop⟩
  have hSameIdx : idx' = idx := Result.ok_injective (hRi'.symm.trans hRi)
  subst hSameIdx
  rcases List.mem_iff_getElem.mp hViMem with ⟨j, hjLt, hjEq⟩
  rw [← hjEq]
  rcases indexed_vms_closed_loop_spec world idx' idx'.vms.val.length 0#usize (by simp) hLoop
    j hjLt (Nat.zero_le _) with ⟨vm, hVmGet, hSt⟩
  refine ⟨vm, hVmGet, ?_⟩
  rcases hSt with hS | hR
  · simp [hS]
  · simp [hR]

private theorem vmStatus_eq_eq_ok (a b : VmStatus) (r : Bool)
    (h : VmStatus.Insts.CoreCmpPartialEqVmStatus.eq a b = ok r) :
    r = true ↔ a = b := by
  simp only [VmStatus.Insts.CoreCmpPartialEqVmStatus.eq] at h
  cases a <;> cases b <;>
    simp [VmStatus.read_discriminant] at h <;>
    (subst h; simp)

private theorem indexed_no_executing_vm_loop_spec
    (world : CoreWorld) (idx : CoreResourceIndex) :
    ∀ (fuel : Nat) (cursor : Std.Usize),
      idx.vms.val.length - cursor.val ≤ fuel →
      worker.indexed_no_executing_vm_loop world idx cursor = ok true →
      ∀ (j : Nat) (hjLt : j < idx.vms.val.length), cursor.val ≤ j →
        ∃ vm, store.Store.get VmId.Insts.CoreCmpPartialEqVmId world.vms idx.vms.val[j] =
                ok (some vm) ∧
              vm.status ≠ VmStatus.Executing := by
  intro fuel
  induction fuel with
  | zero =>
    intro cursor hFuel _ j hjLt hjGe
    have hGe : idx.vms.val.length ≤ cursor.val :=
      Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hFuel)
    omega
  | succ n ih =>
    intro cursor hFuel hLoop j hjLt hjGe
    unfold worker.indexed_no_executing_vm_loop at hLoop
    unfold loop at hLoop
    rcases bind_eq_ok hLoop with ⟨r, hr, hNext⟩
    unfold worker.indexed_no_executing_vm_loop.body at hr
    by_cases hLt : cursor < alloc.vec.Vec.len idx.vms
    · have hLtVal : cursor.val < idx.vms.val.length := by scalar_tac
      rw [if_pos hLt, vec_index_eq_ok idx.vms cursor hLtVal, bind_tc_ok] at hr
      rcases bind_eq_ok hr with ⟨o, hGet, hr'⟩
      cases o with
      | none =>
        have hrEq : r = ControlFlow.done false := (Result.ok_injective hr').symm
        subst hrEq
        simp at hNext
      | some vm =>
        rcases bind_eq_ok hr' with ⟨bExec, hEqExec, hr''⟩
        have hEqIff := vmStatus_eq_eq_ok vm.status VmStatus.Executing bExec hEqExec
        cases bExec with
        | true =>
          simp only [↓reduceIte] at hr''
          have hrEq : r = ControlFlow.done false := (Result.ok_injective hr'').symm
          subst hrEq
          simp at hNext
        | false =>
          have hNotExec : vm.status ≠ VmStatus.Executing := fun h =>
            Bool.false_ne_true (hEqIff.mpr h)
          simp only [Bool.false_eq_true, ↓reduceIte] at hr''
          rcases usize_add_one_eq_ok cursor idx.vms.val.length hLtVal
            (alloc.vec.Vec.property idx.vms) with ⟨cursor1, hAddEq, hAddVal⟩
          rw [hAddEq, bind_tc_ok] at hr''
          have hrEq : r = ControlFlow.cont cursor1 := (Result.ok_injective hr'').symm
          subst hrEq
          by_cases hEqJ : j = cursor.val
          · subst hEqJ; exact ⟨vm, hGet, hNotExec⟩
          · exact ih cursor1 (by omega) hNext j hjLt (by omega)
    · have hGe : idx.vms.val.length ≤ cursor.val := by scalar_tac
      omega

theorem indexed_no_executing_vm_implies_empty
    (world : CoreWorld) (sb : CoreSandboxId)
    (hIdx : AllSandboxVmsIndexed world sb)
    (hUniq : StoreKeysUnique world.vms)
    (hNoExec : worker.indexed_no_executing_vm world sb = ok true) :
    executingVmsFor world sb = [] := by
  apply executingVmsFor_eq_nil_of_indexed_no_executing world sb hIdx hUniq
  intro idx hRi vi hViMem
  unfold worker.indexed_no_executing_vm at hNoExec
  rcases bind_eq_ok hNoExec with ⟨idx', hRi', hLoop⟩
  have hSameIdx : idx' = idx := Result.ok_injective (hRi'.symm.trans hRi)
  subst hSameIdx
  rcases List.mem_iff_getElem.mp hViMem with ⟨j, hjLt, hjEq⟩
  rw [← hjEq]
  exact indexed_no_executing_vm_loop_spec world idx' idx'.vms.val.length 0#usize (by simp) hLoop
    j hjLt (Nat.zero_le _)

/-! ## Shared Branch, Equality, Clone & `current_capture` Helpers -/

theorem if_err_eq_ok {α ε : Type} {b : Bool} {e : ε}
    {k : Result (core.result.Result α ε)} {d : α}
    (h : (if b then ok (core.result.Result.Err e) else k) = ok (core.result.Result.Ok d)) :
    b = false ∧ k = ok (core.result.Result.Ok d) := by
  cases b
  · exact ⟨rfl, by simpa using h⟩
  · simp at h

theorem if_not_err_eq_ok {α ε : Type} {b : Bool} {e : ε}
    {k : Result (core.result.Result α ε)} {d : α}
    (h : (if b then k else ok (core.result.Result.Err e)) = ok (core.result.Result.Ok d)) :
    b = true ∧ k = ok (core.result.Result.Ok d) := by
  cases b
  · simp at h
  · exact ⟨rfl, by simpa using h⟩

theorem phase_eq_ok_iff (a b : Phase) (r : Bool)
    (h : Phase.Insts.CoreCmpPartialEqPhase.eq a b = ok r) :
    r = true ↔ a = b := by
  simp only [Phase.Insts.CoreCmpPartialEqPhase.eq] at h
  cases a <;> cases b <;> simp [Phase.read_discriminant] at h <;> (subst h; simp)

theorem phase_ne_ok_iff (a b : Phase) (r : Bool)
    (h : core.cmp.PartialEq.ne.trait_default Phase.Insts.CoreCmpPartialEqPhase a b = ok r) :
    r = true ↔ a ≠ b := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    Phase.Insts.CoreCmpPartialEqPhase.eq] at h
  cases a <;> cases b <;> simp [Phase.read_discriminant] at h <;> (subst h; simp)

theorem opKind_eq_ok_iff (a b : OperationKind) (r : Bool)
    (h : OperationKind.Insts.CoreCmpPartialEqOperationKind.eq a b = ok r) :
    r = true ↔ a = b := by
  simp only [OperationKind.Insts.CoreCmpPartialEqOperationKind.eq] at h
  cases a <;> cases b <;> simp [OperationKind.read_discriminant] at h <;> (subst h; simp)

theorem opKind_ne_ok_iff (a b : OperationKind) (r : Bool)
    (h : core.cmp.PartialEq.ne.trait_default OperationKind.Insts.CoreCmpPartialEqOperationKind a b = ok r) :
    r = true ↔ a ≠ b := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    OperationKind.Insts.CoreCmpPartialEqOperationKind.eq] at h
  cases a <;> cases b <;> simp [OperationKind.read_discriminant] at h <;> (subst h; simp)

theorem opKey_ne_ok_iff (a b : OperationKey) (r : Bool)
    (h : core.cmp.PartialEq.ne.trait_default OperationKey.Insts.CoreCmpPartialEqOperationKey a b = ok r) :
    r = true ↔ a ≠ b := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default] at h
  rcases bind_eq_ok h with ⟨b1, hb1, h⟩
  rcases operationKey_lawful_eq a b with ⟨b0, hb0, hb0Iff⟩
  have hSame : b1 = b0 := Result.ok_injective (hb1.symm.trans hb0)
  subst hSame
  have hr : r = decide (¬ b1 = true) := (Result.ok_injective h).symm
  subst hr
  cases b1 <;> simp_all

theorem vmStatus_eq_ok_iff (a b : VmStatus) (r : Bool)
    (h : VmStatus.Insts.CoreCmpPartialEqVmStatus.eq a b = ok r) :
    r = true ↔ a = b :=
  vmStatus_eq_eq_ok a b r h

theorem vmStatus_ne_ok_iff (a b : VmStatus) (r : Bool)
    (h : core.cmp.PartialEq.ne.trait_default VmStatus.Insts.CoreCmpPartialEqVmStatus a b = ok r) :
    r = true ↔ a ≠ b :=
  vmStatus_ne_eq_ok a b r h

theorem captureCommit_ne_ok_iff (a b : capture.CaptureCommit) (r : Bool)
    (h : core.cmp.PartialEq.ne.trait_default
      capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit a b = ok r) :
    r = true ↔ a ≠ b := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq] at h
  cases a <;> cases b <;> simp [capture.CaptureCommit.read_discriminant] at h <;> (subst h; simp)

theorem restoreEligibility_ne_ok_iff (a b : capture.RestoreEligibility) (r : Bool)
    (h : core.cmp.PartialEq.ne.trait_default
      capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility a b = ok r) :
    r = true ↔ a ≠ b := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq] at h
  cases a <;> cases b <;>
    simp [capture.RestoreEligibility.read_discriminant] at h <;> (subst h; simp)

theorem vec_clone_eq {T : Type} (inst : core.clone.Clone T) (v : alloc.vec.Vec T)
    (hCl : ∀ x, inst.clone x = ok x) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  unfold alloc.vec.CloneVec.clone
  rcases wp_spec_exists (Slice.clone_spec (s := v.slice) (fun x _ => hCl x)) with
    ⟨s', hs', hEq⟩
  rw [hs', ← hEq, bind_tc_ok]

theorem store_clone_eq {K V : Type}
    (instK : core.clone.Clone K) (instV : core.clone.Clone V)
    (s : store.Store K V) :
    store.Store.Insts.CoreCloneClone.clone instK instV s = ok s := by
  unfold store.Store.Insts.CoreCloneClone.clone
  have h := vec_clone_eq (BuiltinClone (K × V)) s.entries (fun _ => rfl)
  cases s with
  | mk entries => simp only [h, bind_tc_ok]

theorem option_clone_eq {T : Type} (inst : core.clone.Clone T) (o : Option T)
    (hCl : ∀ x, inst.clone x = ok x) :
    core.option.Option.Insts.CoreCloneClone.clone inst o = ok o := by
  unfold core.option.Option.Insts.CoreCloneClone.clone
  cases o with
  | none => rfl
  | some x => simp [hCl, bind_tc_ok]

private theorem endpoint_clone_eq (e : Endpoint) :
    Endpoint.Insts.CoreCloneClone.clone e = ok e := by
  unfold Endpoint.Insts.CoreCloneClone.clone
  cases e with
  | mk addr plen prot port =>
    cases prot <;>
      simp [alloc.string.String.Insts.CoreCloneClone.clone,
        core.clone.impls.CloneU64.clone,
        Protocol.Insts.CoreCloneClone.clone, lift, bind_tc_ok]

private theorem network_policy_clone_eq (p : NetworkPolicy) :
    NetworkPolicy.Insts.CoreCloneClone.clone p = ok p := by
  unfold NetworkPolicy.Insts.CoreCloneClone.clone
  cases p with
  | DenyAll => rfl
  | StaticAllowlist v =>
    simp [vec_clone_eq Endpoint.Insts.CoreCloneClone v endpoint_clone_eq, bind_tc_ok]
  | Ipv4 b v1 v2 =>
    simp [core.clone.impls.CloneBool.clone,
      vec_clone_eq Ipv4Cidr.Insts.CoreCloneClone v1 (fun _ => rfl),
      vec_clone_eq Ipv4Cidr.Insts.CoreCloneClone v2 (fun _ => rfl), lift, bind_tc_ok]

private theorem authority_clone_eq (a : Authority) :
    Authority.Insts.CoreCloneClone.clone a = ok a := by
  unfold Authority.Insts.CoreCloneClone.clone
  cases a with
  | Closed => rfl
  | Running sb gen vm ws acc sl pol =>
    cases acc
    simp [ids.SandboxId.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneU64.clone,
      ids.VmId.Insts.CoreCloneClone.clone,
      ids.FsId.Insts.CoreCloneClone.clone,
      WorkspaceApiAccess.Insts.CoreCloneClone.clone,
      ids.NetSlotId.Insts.CoreCloneClone.clone,
      network_policy_clone_eq, lift, bind_tc_ok]
  | Paused sb src =>
    simp [ids.SandboxId.Insts.CoreCloneClone.clone,
      RestoreSource.Insts.CoreCloneClone.clone, bind_tc_ok]

theorem net_slot_clone_eq (s : NetSlot) :
    NetSlot.Insts.CoreCloneClone.clone s = ok s := by
  unfold NetSlot.Insts.CoreCloneClone.clone
  cases s with
  | mk owner sb gen vm pol conf act recl =>
    simp [ids.TenantId.Insts.CoreCloneClone.clone,
      ids.SandboxId.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneU64.clone,
      ids.VmId.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneBool.clone,
      network_policy_clone_eq, lift, bind_tc_ok]

theorem sandbox_record_clone_eq (r : SandboxRecord) :
    SandboxRecord.Insts.CoreCloneClone.clone r = ok r := by
  unfold SandboxRecord.Insts.CoreCloneClone.clone
  cases r with
  | mk owner phase term ep gen cvm ws wsa fp dsnap rfrom nslot pol des eff cop =>
    simp [ids.TenantId.Insts.CoreCloneClone.clone,
      Phase.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneBool.clone,
      core.clone.impls.CloneU64.clone,
      ids.FsId.Insts.CoreCloneClone.clone,
      WorkspaceApiAccess.Insts.CoreCloneClone.clone,
      FilePolicyRef.Insts.CoreCloneClone.clone,
      option_clone_eq ids.VmId.Insts.CoreCloneClone cvm (fun _ => rfl),
      option_clone_eq RestoreSource.Insts.CoreCloneClone dsnap (fun _ => rfl),
      option_clone_eq RestoreSource.Insts.CoreCloneClone rfrom (fun _ => rfl),
      option_clone_eq ids.NetSlotId.Insts.CoreCloneClone nslot (fun _ => rfl),
      option_clone_eq Operation.Insts.CoreCloneClone cop (fun _ => rfl),
      network_policy_clone_eq, authority_clone_eq, lift, bind_tc_ok]

theorem operation_ledger_record_clone_eq (r : OperationLedgerRecord) :
    OperationLedgerRecord.Insts.CoreCloneClone.clone r = ok r := by
  unfold OperationLedgerRecord.Insts.CoreCloneClone.clone
  cases r with
  | mk sb op inp res =>
    have hInp : OperationInput.Insts.CoreCloneClone.clone inp = ok inp := by
      cases inp <;>
        simp [OperationInput.Insts.CoreCloneClone.clone,
          ids.FsId.Insts.CoreCloneClone.clone,
          FilePolicyRef.Insts.CoreCloneClone.clone,
          RestoreSource.Insts.CoreCloneClone.clone,
          core.clone.impls.CloneU64.clone,
          network_policy_clone_eq, lift, bind_tc_ok]
    simp [ids.SandboxId.Insts.CoreCloneClone.clone,
      Operation.Insts.CoreCloneClone.clone, hInp,
      option_clone_eq OperationResult.Insts.CoreCloneClone res (fun _ => rfl),
      bind_tc_ok]

theorem operation_plan_clone_eq (p : OperationPlan) :
    OperationPlan.Insts.CoreCloneClone.clone p = ok p := by
  unfold OperationPlan.Insts.CoreCloneClone.clone
  cases p with
  | mk key ep gen vm slot rfrom tsnap cap svms cslots rlim sealed =>
    simp [OperationKey.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneU64.clone, core.clone.impls.CloneBool.clone,
      option_clone_eq ids.VmId.Insts.CoreCloneClone vm (fun _ => rfl),
      option_clone_eq ids.NetSlotId.Insts.CoreCloneClone slot (fun _ => rfl),
      option_clone_eq RestoreSource.Insts.CoreCloneClone rfrom (fun _ => rfl),
      option_clone_eq RestoreSource.Insts.CoreCloneClone tsnap (fun _ => rfl),
      option_clone_eq capture.CaptureHandoff.Insts.CoreCloneClone cap (fun _ => rfl),
      vec_clone_eq ids.VmId.Insts.CoreCloneClone svms (fun _ => rfl),
      vec_clone_eq ids.NetSlotId.Insts.CoreCloneClone cslots (fun _ => rfl),
      lift, bind_tc_ok]

theorem command_clone_eq (c : Command) :
    Command.Insts.CoreCloneClone.clone c = ok c := by
  cases c <;>
    simp [Command.Insts.CoreCloneClone.clone,
      ids.SandboxId.Insts.CoreCloneClone.clone,
      ids.VmId.Insts.CoreCloneClone.clone,
      ids.NetSlotId.Insts.CoreCloneClone.clone,
      ids.FsId.Insts.CoreCloneClone.clone,
      ids.SnapshotId.Insts.CoreCloneClone.clone,
      FilePolicyRef.Insts.CoreCloneClone.clone,
      SnapshotManifestRef.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneU64.clone, core.clone.impls.CloneBool.clone,
      option_clone_eq RestoreSource.Insts.CoreCloneClone _ (fun _ => rfl),
      network_policy_clone_eq, lift, bind_tc_ok]

theorem effect_id_clone_eq (e : EffectId) :
    EffectId.Insts.CoreCloneClone.clone e = ok e := by
  cases e with
  | mk log att =>
    cases log with
    | mk cmd =>
      simp [EffectId.Insts.CoreCloneClone.clone,
        LogicalEffectId.Insts.CoreCloneClone.clone,
        command_clone_eq, core.clone.impls.CloneU64.clone, lift, bind_tc_ok]

private theorem maintenance_state_clone_eq (m : maintenance.MaintenanceState) :
    maintenance.MaintenanceState.Insts.CoreCloneClone.clone m = ok m := by
  cases m with
  | mk sf wf ret tf mrr mhs sl win =>
    cases win with
    | mk lim ithr tfm op =>
      simp [maintenance.MaintenanceState.Insts.CoreCloneClone.clone,
        maintenance.windows.WindowState.Insts.CoreCloneClone.clone,
        maintenance.windows.WindowLimits.Insts.CoreCloneClone.clone,
        option_clone_eq core.clone.CloneU64 _ (fun _ => rfl),
        store_clone_eq,
        vec_clone_eq maintenance.windows.WindowRecord.Insts.CoreCloneClone op (fun _ => rfl),
        core.clone.impls.CloneU64.clone, lift, bind_tc_ok]

theorem world_clone_eq (w : CoreWorld) :
    World.Insts.CoreCloneClone.clone w = ok w := by
  unfold World.Insts.CoreCloneClone.clone
  cases w
  simp [option_clone_eq maintenance.MaintenanceState.Insts.CoreCloneClone _
      maintenance_state_clone_eq,
    store_clone_eq,
    vec_clone_eq EffectId.Insts.CoreCloneClone _ effect_id_clone_eq,
    core.clone.impls.CloneU64.clone, core.clone.impls.CloneBool.clone,
    lift, bind_tc_ok]

theorem commit_effect_preserves (world next : CoreWorld) (cmd : Command)
    (h : transition.commit_effect world cmd = ok next) :
    next.sandboxes = world.sandboxes ∧
    next.vms = world.vms ∧
    next.snapshots = world.snapshots ∧
    next.net_slots = world.net_slots ∧
    next.operation_plans = world.operation_plans ∧
    next.operations = world.operations ∧
    next.resource_indexes = world.resource_indexes ∧
    next.controller_up = world.controller_up := by
  unfold transition.commit_effect at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨b, _, h⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨b1, _, h⟩
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      have hEq := Result.ok_injective h
      rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [↓reduceIte] at h
      have hEq := Result.ok_injective h
      rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte] at h
    have hEq := Result.ok_injective h
    rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem enqueue_preserves (world next : CoreWorld) (cmd : Command)
    (h : transition.enqueue world cmd = ok next) :
    next.sandboxes = world.sandboxes ∧
    next.vms = world.vms ∧
    next.snapshots = world.snapshots ∧
    next.net_slots = world.net_slots ∧
    next.operation_plans = world.operation_plans ∧
    next.operations = world.operations ∧
    next.resource_indexes = world.resource_indexes ∧
    next.controller_up = world.controller_up := by
  unfold transition.enqueue at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨w1, hCommit, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  have hEq := Result.ok_injective h
  rw [← hEq]
  exact commit_effect_preserves world w1 cmd hCommit

theorem current_capture_congr (w1 w2 : CoreWorld) (sb : CoreSandboxId) (rec : SandboxRecord)
    (h : w1.operation_plans = w2.operation_plans) :
    transition.current_capture w1 sb rec = transition.current_capture w2 sb rec := by
  unfold transition.current_capture
  rw [h]

theorem store_put_ok_of_mem {K V : Type}
    (inst : core.cmp.PartialEq K K) (hEq : LawfulPartialEq inst)
    (s : store.Store K V) (k : K) (v : V) (i : Nat) (hiLt : i < s.entries.val.length)
    (hiKey : (s.entries.val[i]).1 = k)
    (_hiMin : ∀ (j : Nat) (hjLt : j < s.entries.val.length), j < i → (s.entries.val[j]).1 ≠ k) :
    ∃ out, store.Store.put inst s k v = ok out := by
  unfold store.Store.put store.Store.put_loop
  have hSpec :
      loop (fun index1 => store.Store.put_loop.body inst s k v index1) 0#usize
        ⦃ fun _ => True ⦄ := by
    refine loop.spec_decr_nat
      (measure := fun idx : Std.Usize => (alloc.vec.Vec.len s.entries).val - idx.val)
      (inv := fun idx : Std.Usize => idx.val ≤ i)
      (post := fun _ => True)
      _ 0#usize ?_ (Nat.zero_le _)
    intro idx hInv
    unfold store.Store.put_loop.body
    have hLtVal : idx.val < s.entries.val.length := by omega
    have hLt : idx < alloc.vec.Vec.len s.entries := by scalar_tac
    rw [if_pos hLt, vec_index_eq_ok s.entries idx hLtVal, bind_tc_ok]
    rcases hPair : s.entries.val[idx.val] with ⟨k0, v0⟩
    change
      (do
        let b ← inst.eq k0 k
        if b = true then do
          let ((t1, _), index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (K × V)) s.entries idx
          ok (ControlFlow.done (index_mut_back (t1, v)))
        else do
          let index1 ← idx + 1#usize
          ok (ControlFlow.cont index1)) ⦃ _ ⦄
    rcases hEq k0 k with ⟨bEq, hbEq, hbIff⟩
    simp only [hbEq, bind_tc_ok]
    cases bEq with
    | true =>
      simp only [↓reduceIte]
      rcases vec_index_mut_eq_ok s.entries idx hLtVal with ⟨back, hIm, _⟩
      simp only [hIm, bind_tc_ok]
      exact WP.spec.ret trivial
    | false =>
      have hNeI : idx.val ≠ i := by
        intro hEqI
        have hK0 : k0 = k := by
          have : (s.entries.val[idx.val]).1 = k := by simpa [hEqI] using hiKey
          simpa [hPair] using this
        exact Bool.false_ne_true (hbIff.mpr hK0)
      have hLtI : idx.val < i := by omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases usize_add_one_eq_ok idx s.entries.val.length hLtVal
        (alloc.vec.Vec.property s.entries) with ⟨idx1, hAddEq, hAddVal⟩
      rw [hAddEq, bind_tc_ok]
      refine WP.spec.ret ⟨?_, ?_⟩
      · omega
      · simpa [alloc.vec.Vec.len_val] using
          (show s.entries.val.length - idx1.val < s.entries.val.length - idx.val by omega)
  rcases wp_spec_exists hSpec with ⟨vec, hLoop, _⟩
  exact ⟨{ entries := vec }, by simp [hLoop, bind_tc_ok]⟩

theorem store_put_self {K V : Type}
    (inst : core.cmp.PartialEq K K) (hEq : LawfulPartialEq inst)
    (s : store.Store K V) (k : K) (v : V)
    (hGet : store.Store.get inst s k = ok (some v)) :
    store.Store.put inst s k v = ok s := by
  rcases store_get_spec inst hEq s k (some v) hGet with ⟨i, hiLt, hiEq, hiMin⟩
  rcases store_put_ok_of_mem inst hEq s k v i hiLt (by rw [hiEq]) hiMin with ⟨out, hPut⟩
  rcases store_put_entries inst hEq s out k v hPut with
    ⟨i', hi'Lt, hi'Key, hi'Min, hSet⟩ | ⟨hAbs, _⟩
  · have hEqI : i' = i := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hiMin i' hi'Lt hlt hi'Key
      · exact hi'Min i hiLt hgt (by rw [hiEq])
    subst hEqI
    have hValEq : out.entries.val = s.entries.val := by
      rw [hSet, ← hiEq, List.set_getElem_self]
    have hOutEq : out = s := by
      cases out with
      | mk oe =>
        cases s with
        | mk se =>
          have hE : oe = se := alloc.vec.Vec.ext oe se hValEq
          rw [hE]
    rw [hPut, hOutEq]
  · exact absurd (by rw [hiEq]) (hAbs i hiLt)

theorem current_capture_none_of_kind_ne_pause (w : CoreWorld) (sb : CoreSandboxId)
    (rec : SandboxRecord) (op : Operation)
    (hOp : rec.current_operation = some op)
    (hNe : op.kind ≠ OperationKind.Pause) :
    transition.current_capture w sb rec = ok none := by
  unfold transition.current_capture
  rw [hOp]
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  have hNeTrue :
      core.cmp.PartialEq.ne.trait_default
        OperationKind.Insts.CoreCmpPartialEqOperationKind op.kind OperationKind.Pause = ok true := by
    cases hk : op.kind <;>
      simp [hk, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
        OperationKind.read_discriminant] at hNe ⊢
  simp [hNeTrue]

theorem current_capture_some_spec (w : CoreWorld) (sb : CoreSandboxId) (rec : SandboxRecord)
    (h : capture.CaptureHandoff)
    (hCap : transition.current_capture w sb rec = ok (some h)) :
    ∃ op plan,
      rec.current_operation = some op ∧
      op.kind = OperationKind.Pause ∧
      op.epoch = rec.epoch ∧
      store.Store.get OperationKey.Insts.CoreCmpPartialEqOperationKey
        w.operation_plans { sandbox := sb, operation := op.id } = ok (some plan) ∧
      plan.key = { sandbox := sb, operation := op.id } ∧
      plan.epoch = rec.epoch ∧
      plan.generation = rec.generation ∧
      plan.capture = some h := by
  unfold transition.current_capture at hCap
  cases hOp : rec.current_operation with
  | none =>
    simp [hOp, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at hCap
  | some op =>
    simp only [hOp, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok] at hCap
    rcases bind_eq_ok hCap with ⟨bNe, hbNe, hCap⟩
    have hNeIff := opKind_ne_ok_iff op.kind OperationKind.Pause bNe hbNe
    cases bNe with
    | true => simp at hCap
    | false =>
      have hKind : op.kind = OperationKind.Pause := by
        by_contra hne; exact Bool.false_ne_true (hNeIff.mpr hne)
      simp only [Bool.false_eq_true, ↓reduceIte] at hCap
      by_cases hEp : (op.epoch != rec.epoch) = true
      · simp [hEp] at hCap
      · simp only [hEp, Bool.false_eq_true, ↓reduceIte] at hCap
        have hEpEq : op.epoch = rec.epoch := by
          have : op.epoch.val = rec.epoch.val := by simpa [bne_iff_ne] using hEp
          exact UScalar.eq_of_val_eq this
        simp only [transition.operation_key, bind_tc_ok] at hCap
        rcases bind_eq_ok hCap with ⟨oPlan, hGetPlan, hCap⟩
        cases oPlan with
        | none =>
          simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at hCap
        | some plan =>
          simp only [bind_tc_ok] at hCap
          rcases bind_eq_ok hCap with ⟨bKeyNe, hbKeyNe, hCap⟩
          have hKeyIff := opKey_ne_ok_iff plan.key { sandbox := sb, operation := op.id } bKeyNe hbKeyNe
          cases bKeyNe with
          | true => simp at hCap
          | false =>
            have hKeyEq : plan.key = { sandbox := sb, operation := op.id } := by
              by_contra hne; exact Bool.false_ne_true (hKeyIff.mpr hne)
            simp only [Bool.false_eq_true, ↓reduceIte] at hCap
            by_cases hPEp : (plan.epoch != rec.epoch) = true
            · simp [hPEp] at hCap
            · simp only [hPEp, Bool.false_eq_true, ↓reduceIte] at hCap
              have hPEpEq : plan.epoch = rec.epoch := by
                have : plan.epoch.val = rec.epoch.val := by simpa [bne_iff_ne] using hPEp
                exact UScalar.eq_of_val_eq this
              by_cases hPGen : (plan.generation != rec.generation) = true
              · simp [hPGen] at hCap
              · simp only [hPGen, Bool.false_eq_true, ↓reduceIte] at hCap
                have hPGenEq : plan.generation = rec.generation := by
                  have : plan.generation.val = rec.generation.val := by simpa [bne_iff_ne] using hPGen
                  exact UScalar.eq_of_val_eq this
                exact ⟨op, plan, rfl, hKind, hEpEq, hGetPlan, hKeyEq, hPEpEq, hPGenEq,
                  Result.ok_injective hCap⟩

theorem current_capture_of_plan (w : CoreWorld) (sb : CoreSandboxId) (rec : SandboxRecord)
    (op : Operation) (plan : OperationPlan)
    (hOp : rec.current_operation = some op)
    (hKind : op.kind = OperationKind.Pause)
    (hEp : op.epoch = rec.epoch)
    (hGet : store.Store.get OperationKey.Insts.CoreCmpPartialEqOperationKey
      w.operation_plans { sandbox := sb, operation := op.id } = ok (some plan))
    (hKey : plan.key = { sandbox := sb, operation := op.id })
    (hPEp : plan.epoch = rec.epoch)
    (hPGen : plan.generation = rec.generation) :
    transition.current_capture w sb rec = ok plan.capture := by
  unfold transition.current_capture
  rw [hOp]
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, hKind, hEp,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
    OperationKind.read_discriminant, transition.operation_key, hGet,
    hKey, hPEp, hPGen]
  simp [OperationKey.Insts.CoreCmpPartialEqOperationKey.eq,
    SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    OperationId.Insts.CoreCmpPartialEqOperationId.eq]

end Proofs.Units.ControllerCore.CoreSteps
