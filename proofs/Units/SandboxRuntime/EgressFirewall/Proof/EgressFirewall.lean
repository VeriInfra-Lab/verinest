import Qedup
import Aeneas
import Proofs.Units.SandboxRuntime.EgressFirewall.Contract

/-!
# SandboxRuntime EgressFirewall Proofs (`M4 / #1351 S3`)

Proves all 8 S3 specs in `Proofs.Units.SandboxRuntime.EgressFirewall.Contract`:
- fail-closed empty host boundary rejection
- universal IPv6 / non-IPv4 drop for every rule list
- unconditional platform-protected and host-local IPv4 drops
- exact refinement of `decide_ipv4_egress` for non-host-local IPv4 packets
- deny-all closed mode drops every packet
- exact root-namespace FORWARD guard characterization
- disjointness and `100.64.0.0/10` containment of `/30` uplink subnets
-/

namespace Proofs.Units.SandboxRuntime.EgressFirewall

open Aeneas Aeneas.Std Result
open Extracted.SandboxRuntime
open Extracted.SandboxRuntime.egress
open Extracted.SandboxRuntime.uplink

private abbrev SrIpv4Cidr :=
  Extracted.SandboxRuntime.sandbox_controller_core.model.Ipv4Cidr
private abbrev CoreIpv4Cidr :=
  Extracted.SandboxControllerCore.model.Ipv4Cidr

/-! ### Generic Aeneas `Result` / `loop` / `Slice` / `Vec` helpers -/

private theorem wp_spec_exists {α : Type} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ x, m = ok x ∧ p x := by
  cases h with
  | ret hx => exact ⟨_, rfl, hx⟩

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (m >>= f) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  refine Result.cases
    (motive := fun m => (m >>= f) = ok b → ∃ a, m = ok a ∧ f a = ok b) m ?_ ?_ ?_ h
  · intro a ha
    exact ⟨a, rfl, by simpa [Bind.bind] using ha⟩
  · intro i k hk
    simp only [Bind.bind, bind_vis] at hk
    exact absurd hk vis_not_ok
  · intro hd
    simp only [Bind.bind, bind_div] at hd
    exact absurd hd div_not_ok

private theorem std_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    Std.bind (ok a) f = f a := by
  unfold Std.bind
  exact bind_tc_ok a f

private theorem loop_unfold {α β : Type}
    (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x =
      Std.bind (body x) (fun r =>
        match r with
        | ControlFlow.cont x' => loop body x'
        | ControlFlow.done y => ok y) := by
  conv_lhs => unfold loop
  rfl

private theorem loop_eq_ok_inv {α β : Type}
    (measure : α → Nat)
    (inv : α → Prop)
    (post : β → Prop)
    (body : α → Result (ControlFlow α β))
    (hStep : ∀ x r, inv x → body x = ok r →
      match r with
      | ControlFlow.done y => post y
      | ControlFlow.cont x' => inv x' ∧ measure x' < measure x)
    (x : α) (y : β)
    (hInv : inv x) (hOk : loop body x = ok y) :
    post y := by
  suffices ∀ n x, measure x = n → inv x → loop body x = ok y → post y from
    this (measure x) x rfl hInv hOk
  intro n
  refine Nat.strongRecOn n (fun n ih x hMeas hInv hOk => ?_)
  rw [loop_unfold] at hOk
  rcases bind_eq_ok hOk with ⟨r, hr, hNext⟩
  have hS := hStep x r hInv hr
  cases r with
  | done y' =>
    have hEq := Result.ok_injective hNext
    rw [← hEq]
    exact hS
  | cont x' =>
    have hLt : measure x' < n := by rw [← hMeas]; exact hS.2
    exact ih (measure x') hLt x' rfl hS.1 hNext

private theorem slice_from_val {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max) :
    (Slice.from l h).val = l := by
  change (Data.ListN.ListN.fromList l).toList = l
  exact Data.ListN.ListN.from_to_inverse

private theorem rulesToSlice_val (v : alloc.vec.Vec GuestFirewallRule) :
    (rulesToSlice v).val = v.val :=
  slice_from_val v.val v.len_ineq

private theorem toCoreCidrSlice_val (s : Slice SrIpv4Cidr) :
    (toCoreCidrSlice s).val = s.val.map toCoreCidr :=
  slice_from_val (s.val.map toCoreCidr) (by simp [s.property])

private theorem slice_new_val {α : Type} : (Slice.new α).val = [] := rfl

private theorem slice_is_empty_eq {α : Type} (s : Slice α) :
    core.slice.Slice.is_empty s = ok s.val.isEmpty := by
  unfold core.slice.Slice.is_empty
  cases h : s.val <;> simp [h]

private theorem slice_index_usize_eq {α : Type} (s : Slice α) (i : Std.Usize)
    (hlt : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  have hs : Slice.index_usize s i ⦃ fun x => x = s.val[i.val] ⦄ := by
    step
    assumption
  rcases wp_spec_exists hs with ⟨x, hx, hxeq⟩
  rw [hxeq] at hx
  exact hx

private theorem usize_add_one_eq (i : Std.Usize) (h : i.val + 1 ≤ Std.Usize.max) :
    ∃ i2 : Std.Usize, (i + 1#usize) = ok i2 ∧ i2.val = i.val + 1 := by
  have hs : (i + 1#usize) ⦃ fun i2 => i2.val = i.val + 1 ⦄ := by
    step
    assumption
  exact wp_spec_exists hs

private theorem vec_push_val_of_eq_ok {T : Type}
    (v v' : alloc.vec.Vec T) (x : T)
    (h : alloc.vec.Vec.push v x = ok v') :
    v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · have heq := Result.ok_injective h
    rw [← heq]
    change (Data.ListN.ListN.fromList (List.concat v.val x)).toList = v.val ++ [x]
    rw [Data.ListN.ListN.from_to_inverse, List.concat_eq_append]
  · simp [fail] at h

/-! ### Cross-crate `Ipv4Cidr` / `PLATFORM_DENY_IPV4` bridge -/

private def fromCoreCidr (c : CoreIpv4Cidr) : SrIpv4Cidr :=
  { network := c.network, prefix_length := c.prefix_length }

private theorem toCoreCidr_fromCoreCidr (c : CoreIpv4Cidr) :
    toCoreCidr (fromCoreCidr c) = c := rfl

private theorem sr_contains_eq (c : SrIpv4Cidr) (addr : Std.U32) :
    sandbox_controller_core.model.Ipv4Cidr.contains c addr =
      Extracted.SandboxControllerCore.model.Ipv4Cidr.contains (toCoreCidr c) addr := rfl

private theorem sr_platform_protected_eq (addr : Std.U32) :
    sandbox_controller_core.network.platform_protected_ipv4 addr =
      Extracted.SandboxControllerCore.network.platform_protected_ipv4 addr := rfl

private theorem sr_platform_deny_val :
    ∃ pdeny : Slice SrIpv4Cidr,
      sandbox_controller_core.network.PLATFORM_DENY_IPV4 = ok pdeny ∧
      pdeny.val.map toCoreCidr =
        Extracted.SandboxControllerCore.network.PLATFORM_DENY_IPV4.val := by
  refine ⟨Slice.from
    (Extracted.SandboxControllerCore.network.PLATFORM_DENY_IPV4.val.map fromCoreCidr)
    (by simp [Extracted.SandboxControllerCore.network.PLATFORM_DENY_IPV4.property]), ?_, ?_⟩
  · rfl
  · rw [slice_from_val]
    simp [List.map_map, Function.comp_def, toCoreCidr_fromCoreCidr]

/-! ### Totality & declarative spec for `ipv4_list_contains` and `platform_protected_ipv4` -/

private theorem core_cidr_contains_total (c : CoreIpv4Cidr) (addr : Std.U32) :
    ∃ b : Bool, Extracted.SandboxControllerCore.model.Ipv4Cidr.contains c addr = ok b := by
  unfold Extracted.SandboxControllerCore.model.Ipv4Cidr.contains
  by_cases h0 : c.prefix_length = 0#u8
  · simp only [h0, ↓reduceIte, lift, bind_tc_ok]
    split <;> exact ⟨_, rfl⟩
  · by_cases hle : c.prefix_length ≤ 32#u8
    · simp only [h0, hle, ↓reduceIte]
      have hpos : 0 < c.prefix_length.val := by
        by_contra hnp
        apply h0
        scalar_tac
      have hleVal : c.prefix_length.val ≤ 32 := by scalar_tac
      have hsubSpec : (32#u8 - c.prefix_length) ⦃ fun i => i.val = 32 - c.prefix_length.val ⦄ := by
        step
        assumption
      rcases wp_spec_exists hsubSpec with ⟨i, hi, hival⟩
      have hilt : i.val < UScalarTy.U32.numBits := by
        change i.val < 32
        omega
      have hshlSpec : (core.num.U32.MAX <<< i) ⦃ fun _ => True ⦄ := by
        step
      rcases wp_spec_exists hshlSpec with ⟨mask, hmask, _⟩
      simp only [hi, hmask, lift, bind_tc_ok]
      split <;> exact ⟨_, rfl⟩
    · simp only [h0, hle, ↓reduceIte]
      exact ⟨false, rfl⟩

private def listContainsCore (cs : List CoreIpv4Cidr) (addr : Std.U32) : Result Bool :=
  match cs with
  | [] => ok false
  | c :: rest => do
    let b ← Extracted.SandboxControllerCore.model.Ipv4Cidr.contains c addr
    if b then ok true else listContainsCore rest addr

private theorem listContainsCore_total (cs : List CoreIpv4Cidr) (addr : Std.U32) :
    ∃ b : Bool, listContainsCore cs addr = ok b := by
  induction cs with
  | nil => exact ⟨false, rfl⟩
  | cons c rest ih =>
    rcases core_cidr_contains_total c addr with ⟨bc, hbc⟩
    simp only [listContainsCore, hbc, bind_tc_ok]
    cases bc
    · exact ih
    · exact ⟨true, rfl⟩

private theorem ipv4_list_contains_loop_eq
    (ranges : Slice CoreIpv4Cidr) (addr : Std.U32) (cursor : Std.Usize)
    (hle : cursor.val ≤ ranges.val.length) :
    Extracted.SandboxControllerCore.network.ipv4_list_contains_loop ranges addr cursor =
      listContainsCore (ranges.val.drop cursor.val) addr := by
  have h : ∀ n (cursor : Std.Usize),
      ranges.val.length - cursor.val = n →
      cursor.val ≤ ranges.val.length →
      Extracted.SandboxControllerCore.network.ipv4_list_contains_loop ranges addr cursor =
        listContainsCore (ranges.val.drop cursor.val) addr := by
    intro n
    induction n with
    | zero =>
      intro cursor hdiff hcur
      have heq : cursor.val = ranges.val.length := by omega
      have hnotlt : ¬ (cursor < Slice.len ranges) := by
        simp only [Slice.len]
        scalar_tac
      unfold Extracted.SandboxControllerCore.network.ipv4_list_contains_loop
      rw [loop_unfold]
      unfold Extracted.SandboxControllerCore.network.ipv4_list_contains_loop.body
      simp [hnotlt, heq, listContainsCore]
    | succ k ih =>
      intro cursor hdiff hcur
      have hltVal : cursor.val < ranges.val.length := by omega
      have hlt : cursor < Slice.len ranges := by
        simp only [Slice.len]
        scalar_tac
      have hidx := slice_index_usize_eq ranges cursor hltVal
      have hdrop : ranges.val.drop cursor.val =
          ranges.val[cursor.val] :: ranges.val.drop (cursor.val + 1) :=
        List.drop_eq_getElem_cons hltVal
      have hbc_ex := core_cidr_contains_total ranges.val[cursor.val] addr
      rcases hbc_ex with ⟨bc, hbc⟩
      unfold Extracted.SandboxControllerCore.network.ipv4_list_contains_loop
      rw [loop_unfold]
      conv_lhs =>
        arg 1
        simp only [Extracted.SandboxControllerCore.network.ipv4_list_contains_loop.body,
          hlt, ↓reduceIte, hidx, bind_tc_ok]
      rw [hdrop, listContainsCore]
      have hstep :
          ∀ (m : Result Bool), m = ok bc →
          Std.bind (m >>= fun b => if b = true then ok (ControlFlow.done true)
            else do let cursor1 ← cursor + 1#usize; ok (ControlFlow.cont cursor1))
            (fun r => match r with
              | ControlFlow.cont x' =>
                loop (fun cursor1 =>
                  Extracted.SandboxControllerCore.network.ipv4_list_contains_loop.body
                    ranges addr cursor1) x'
              | ControlFlow.done y => ok y) =
          (m >>= fun b => if b = true then ok true
            else listContainsCore (ranges.val.drop (cursor.val + 1)) addr) := by
        intro m hm
        rw [hm]
        cases bc
        · rcases usize_add_one_eq cursor (by have hr := ranges.property; omega) with
            ⟨next, hnext, hnextVal⟩
          simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, hnext, std_bind_ok]
          have hrec := ih next (by omega) (by omega)
          rw [hnextVal] at hrec
          exact hrec
        · simp only [bind_tc_ok, ↓reduceIte, std_bind_ok]
      convert hstep _ hbc using 1
      congr 1
      funext r
      cases r <;> rfl
  exact h (ranges.val.length - cursor.val) cursor rfl hle

private theorem ipv4_list_contains_eq (ranges : Slice CoreIpv4Cidr) (addr : Std.U32) :
    Extracted.SandboxControllerCore.network.ipv4_list_contains ranges addr =
      listContainsCore ranges.val addr := by
  have h := ipv4_list_contains_loop_eq ranges addr 0#usize (Nat.zero_le _)
  simpa [Extracted.SandboxControllerCore.network.ipv4_list_contains] using h

private theorem platform_protected_ipv4_eq (addr : Std.U32) :
    Extracted.SandboxControllerCore.network.platform_protected_ipv4 addr =
      listContainsCore Extracted.SandboxControllerCore.network.PLATFORM_DENY_IPV4.val addr := by
  unfold Extracted.SandboxControllerCore.network.platform_protected_ipv4
  exact ipv4_list_contains_eq _ addr

private theorem platform_protected_ipv4_total (addr : Std.U32) :
    ∃ b : Bool, Extracted.SandboxControllerCore.network.platform_protected_ipv4 addr = ok b := by
  rw [platform_protected_ipv4_eq]
  exact listContainsCore_total _ addr

/-! ### Exact specifications for `push_*` loops and `compile_guest_firewall_rules` -/

private theorem push_drop_cidrs_loop_eq_ok
    (cidrs : Slice SrIpv4Cidr) (compiled res : alloc.vec.Vec GuestFirewallRule)
    (i : Std.Usize) (hle : i.val ≤ cidrs.val.length)
    (hok : push_drop_cidrs_loop compiled cidrs i = ok res) :
    res.val = compiled.val ++ (cidrs.val.drop i.val).map GuestFirewallRule.DropIpv4Cidr := by
  unfold push_drop_cidrs_loop at hok
  refine loop_eq_ok_inv
    (measure := fun p : alloc.vec.Vec GuestFirewallRule × Std.Usize => cidrs.val.length - p.2.val)
    (inv := fun p => p.2.val ≤ cidrs.val.length ∧
      p.1.val ++ (cidrs.val.drop p.2.val).map GuestFirewallRule.DropIpv4Cidr =
        compiled.val ++ (cidrs.val.drop i.val).map GuestFirewallRule.DropIpv4Cidr)
    (post := fun r => r.val =
      compiled.val ++ (cidrs.val.drop i.val).map GuestFirewallRule.DropIpv4Cidr)
    (fun (c, j) => push_drop_cidrs_loop.body cidrs c j)
    ?_ (compiled, i) res ⟨hle, rfl⟩ hok
  intro ⟨c, j⟩ r ⟨hj, hinv⟩ hbody
  dsimp only at hj hinv
  unfold push_drop_cidrs_loop.body at hbody
  dsimp only at hbody
  by_cases hlt : j < Slice.len cidrs
  · have hltVal : j.val < cidrs.val.length := by
      simp only [Slice.len] at hlt
      scalar_tac
    have hidx := slice_index_usize_eq cidrs j hltVal
    simp only [hlt, ↓reduceIte, hidx, bind_tc_ok] at hbody
    rcases bind_eq_ok hbody with ⟨c1, hc1, hbody⟩
    rcases bind_eq_ok hbody with ⟨j2, hj2, hbody⟩
    have hdone := Result.ok_injective hbody
    rw [← hdone]
    have hc1Val := vec_push_val_of_eq_ok c c1 _ hc1
    rcases usize_add_one_eq j (by have hc := cidrs.property; omega) with ⟨j2', hj2', hj2'Val⟩
    rw [hj2'] at hj2
    have hj2Eq : j2 = j2' := (Result.ok_injective hj2).symm
    subst hj2Eq
    dsimp only
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    rw [hc1Val, hj2'Val, ← hinv, List.append_assoc]
    have hdrop : cidrs.val.drop j.val = cidrs.val[j.val] :: cidrs.val.drop (j.val + 1) :=
      List.drop_eq_getElem_cons hltVal
    simp only [List.singleton_append, ← List.map_cons, ← hdrop]
  · have heq : j.val = cidrs.val.length := by
      simp only [Slice.len] at hlt
      scalar_tac
    simp only [hlt, ↓reduceIte] at hbody
    have hdone := Result.ok_injective hbody
    rw [← hdone, ← hinv, heq]
    simp

private theorem push_drop_hosts_loop_eq_ok
    (hosts : Slice Std.U32) (compiled res : alloc.vec.Vec GuestFirewallRule)
    (i : Std.Usize) (hle : i.val ≤ hosts.val.length)
    (hok : push_drop_hosts_loop compiled hosts i = ok res) :
    res.val = compiled.val ++ (hosts.val.drop i.val).map GuestFirewallRule.DropHostIpv4 := by
  unfold push_drop_hosts_loop at hok
  refine loop_eq_ok_inv
    (measure := fun p : alloc.vec.Vec GuestFirewallRule × Std.Usize => hosts.val.length - p.2.val)
    (inv := fun p => p.2.val ≤ hosts.val.length ∧
      p.1.val ++ (hosts.val.drop p.2.val).map GuestFirewallRule.DropHostIpv4 =
        compiled.val ++ (hosts.val.drop i.val).map GuestFirewallRule.DropHostIpv4)
    (post := fun r => r.val =
      compiled.val ++ (hosts.val.drop i.val).map GuestFirewallRule.DropHostIpv4)
    (fun (c, j) => push_drop_hosts_loop.body hosts c j)
    ?_ (compiled, i) res ⟨hle, rfl⟩ hok
  intro ⟨c, j⟩ r ⟨hj, hinv⟩ hbody
  dsimp only at hj hinv
  unfold push_drop_hosts_loop.body at hbody
  dsimp only at hbody
  by_cases hlt : j < Slice.len hosts
  · have hltVal : j.val < hosts.val.length := by
      simp only [Slice.len] at hlt
      scalar_tac
    have hidx := slice_index_usize_eq hosts j hltVal
    simp only [hlt, ↓reduceIte, hidx, bind_tc_ok] at hbody
    rcases bind_eq_ok hbody with ⟨c1, hc1, hbody⟩
    rcases bind_eq_ok hbody with ⟨j2, hj2, hbody⟩
    have hdone := Result.ok_injective hbody
    rw [← hdone]
    have hc1Val := vec_push_val_of_eq_ok c c1 _ hc1
    rcases usize_add_one_eq j (by have hc := hosts.property; omega) with ⟨j2', hj2', hj2'Val⟩
    rw [hj2'] at hj2
    have hj2Eq : j2 = j2' := (Result.ok_injective hj2).symm
    subst hj2Eq
    dsimp only
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    rw [hc1Val, hj2'Val, ← hinv, List.append_assoc]
    have hdrop : hosts.val.drop j.val = hosts.val[j.val] :: hosts.val.drop (j.val + 1) :=
      List.drop_eq_getElem_cons hltVal
    simp only [List.singleton_append, ← List.map_cons, ← hdrop]
  · have heq : j.val = hosts.val.length := by
      simp only [Slice.len] at hlt
      scalar_tac
    simp only [hlt, ↓reduceIte] at hbody
    have hdone := Result.ok_injective hbody
    rw [← hdone, ← hinv, heq]
    simp

private theorem push_accept_cidrs_loop_eq_ok
    (cidrs : Slice SrIpv4Cidr) (compiled res : alloc.vec.Vec GuestFirewallRule)
    (i : Std.Usize) (hle : i.val ≤ cidrs.val.length)
    (hok : push_accept_cidrs_loop compiled cidrs i = ok res) :
    res.val = compiled.val ++ (cidrs.val.drop i.val).map GuestFirewallRule.AcceptIpv4Cidr := by
  unfold push_accept_cidrs_loop at hok
  refine loop_eq_ok_inv
    (measure := fun p : alloc.vec.Vec GuestFirewallRule × Std.Usize => cidrs.val.length - p.2.val)
    (inv := fun p => p.2.val ≤ cidrs.val.length ∧
      p.1.val ++ (cidrs.val.drop p.2.val).map GuestFirewallRule.AcceptIpv4Cidr =
        compiled.val ++ (cidrs.val.drop i.val).map GuestFirewallRule.AcceptIpv4Cidr)
    (post := fun r => r.val =
      compiled.val ++ (cidrs.val.drop i.val).map GuestFirewallRule.AcceptIpv4Cidr)
    (fun (c, j) => push_accept_cidrs_loop.body cidrs c j)
    ?_ (compiled, i) res ⟨hle, rfl⟩ hok
  intro ⟨c, j⟩ r ⟨hj, hinv⟩ hbody
  dsimp only at hj hinv
  unfold push_accept_cidrs_loop.body at hbody
  dsimp only at hbody
  by_cases hlt : j < Slice.len cidrs
  · have hltVal : j.val < cidrs.val.length := by
      simp only [Slice.len] at hlt
      scalar_tac
    have hidx := slice_index_usize_eq cidrs j hltVal
    simp only [hlt, ↓reduceIte, hidx, bind_tc_ok] at hbody
    rcases bind_eq_ok hbody with ⟨c1, hc1, hbody⟩
    rcases bind_eq_ok hbody with ⟨j2, hj2, hbody⟩
    have hdone := Result.ok_injective hbody
    rw [← hdone]
    have hc1Val := vec_push_val_of_eq_ok c c1 _ hc1
    rcases usize_add_one_eq j (by have hc := cidrs.property; omega) with ⟨j2', hj2', hj2'Val⟩
    rw [hj2'] at hj2
    have hj2Eq : j2 = j2' := (Result.ok_injective hj2).symm
    subst hj2Eq
    dsimp only
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    rw [hc1Val, hj2'Val, ← hinv, List.append_assoc]
    have hdrop : cidrs.val.drop j.val = cidrs.val[j.val] :: cidrs.val.drop (j.val + 1) :=
      List.drop_eq_getElem_cons hltVal
    simp only [List.singleton_append, ← List.map_cons, ← hdrop]
  · have heq : j.val = cidrs.val.length := by
      simp only [Slice.len] at hlt
      scalar_tac
    simp only [hlt, ↓reduceIte] at hbody
    have hdone := Result.ok_injective hbody
    rw [← hdone, ← hinv, heq]
    simp

private theorem compile_guest_firewall_rules_ok_spec
    (is_ipv4_mode internet_access : Bool)
    (allow_out deny_out : Slice SrIpv4Cidr)
    (host_addresses : Slice Std.U32)
    (rules : alloc.vec.Vec GuestFirewallRule)
    (h : compile_guest_firewall_rules is_ipv4_mode internet_access allow_out deny_out host_addresses =
      ok (core.result.Result.Ok rules)) :
    (is_ipv4_mode = false ∧ rules.val = [GuestFirewallRule.DropAllTap0]) ∨
    (is_ipv4_mode = true ∧
     host_addresses.val ≠ [] ∧
     ∃ pdeny : List SrIpv4Cidr,
       pdeny.map toCoreCidr = Extracted.SandboxControllerCore.network.PLATFORM_DENY_IPV4.val ∧
       rules.val =
         pdeny.map GuestFirewallRule.DropIpv4Cidr ++
         host_addresses.val.map GuestFirewallRule.DropHostIpv4 ++
         allow_out.val.map GuestFirewallRule.AcceptIpv4Cidr ++
         deny_out.val.map GuestFirewallRule.DropIpv4Cidr ++
         (if internet_access then [GuestFirewallRule.AcceptAllIpv4] else []) ++
         [GuestFirewallRule.DropAllTap0]) := by
  unfold compile_guest_firewall_rules at h
  cases is_ipv4_mode
  · left
    refine ⟨rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨compiled, hpush, hret⟩
    have heq := core.result.Result.Ok.inj (Result.ok_injective hret)
    rw [← heq]
    have hv := vec_push_val_of_eq_ok _ compiled _ hpush
    simpa [alloc.vec.Vec.new] using hv
  · right
    simp only [↓reduceIte, slice_is_empty_eq, bind_tc_ok] at h
    cases hne : host_addresses.val.isEmpty
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      have hneList : host_addresses.val ≠ [] := by
        intro hnil
        simp [hnil] at hne
      rcases sr_platform_deny_val with ⟨pdeny, hpdenyOk, hpdenyVal⟩
      simp only [hpdenyOk, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨c0, h0, h⟩
      rcases bind_eq_ok h with ⟨c1, h1, h⟩
      rcases bind_eq_ok h with ⟨c2, h2, h⟩
      rcases bind_eq_ok h with ⟨c3, h3, h⟩
      have hc0 : c0.val = pdeny.val.map GuestFirewallRule.DropIpv4Cidr := by
        have hv := push_drop_cidrs_loop_eq_ok pdeny _ c0 0#usize (Nat.zero_le _) h0
        simpa [alloc.vec.Vec.new] using hv
      have hc1 : c1.val = c0.val ++ host_addresses.val.map GuestFirewallRule.DropHostIpv4 := by
        have hv := push_drop_hosts_loop_eq_ok host_addresses c0 c1 0#usize (Nat.zero_le _) h1
        simpa using hv
      have hc2 : c2.val = c1.val ++ allow_out.val.map GuestFirewallRule.AcceptIpv4Cidr := by
        have hv := push_accept_cidrs_loop_eq_ok allow_out c1 c2 0#usize (Nat.zero_le _) h2
        simpa using hv
      have hc3 : c3.val = c2.val ++ deny_out.val.map GuestFirewallRule.DropIpv4Cidr := by
        have hv := push_drop_cidrs_loop_eq_ok deny_out c2 c3 0#usize (Nat.zero_le _) h3
        simpa using hv
      cases internet_access
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok] at h
        rcases bind_eq_ok h with ⟨c5, h5, hret⟩
        have heq := core.result.Result.Ok.inj (Result.ok_injective hret)
        rw [← heq]
        have hc5 := vec_push_val_of_eq_ok c3 c5 _ h5
        refine ⟨rfl, hneList, pdeny.val, hpdenyVal, ?_⟩
        rw [hc5, hc3, hc2, hc1, hc0]
        simp [List.append_assoc]
      · simp only [↓reduceIte] at h
        rcases bind_eq_ok h with ⟨c4, h4, h⟩
        rcases bind_eq_ok h with ⟨c5, h5, hret⟩
        have heq := core.result.Result.Ok.inj (Result.ok_injective hret)
        rw [← heq]
        have hc4 := vec_push_val_of_eq_ok c3 c4 _ h4
        have hc5 := vec_push_val_of_eq_ok c4 c5 _ h5
        refine ⟨rfl, hneList, pdeny.val, hpdenyVal, ?_⟩
        rw [hc5, hc4, hc3, hc2, hc1, hc0]
        simp [List.append_assoc]
    · simp only [hne, ↓reduceIte] at h
      have hbad := Result.ok_injective h
      cases hbad

/-! ### Declarative list evaluator for `eval_guest_firewall_rules` -/

private def evalGuestRuleList (rs : List GuestFirewallRule) (pkt : GuestPacket) :
    Result FirewallVerdict :=
  match rs with
  | [] => ok FirewallVerdict.Drop
  | r :: rest =>
    match r with
    | GuestFirewallRule.DropIpv4Cidr cidr =>
      match pkt with
      | GuestPacket.Ipv4 addr => do
        let b ← sandbox_controller_core.model.Ipv4Cidr.contains cidr addr
        if b then ok FirewallVerdict.Drop else evalGuestRuleList rest pkt
      | _ => evalGuestRuleList rest pkt
    | GuestFirewallRule.DropHostIpv4 host =>
      match pkt with
      | GuestPacket.Ipv4 addr =>
        if addr = host then ok FirewallVerdict.Drop else evalGuestRuleList rest pkt
      | _ => evalGuestRuleList rest pkt
    | GuestFirewallRule.AcceptIpv4Cidr cidr =>
      match pkt with
      | GuestPacket.Ipv4 addr => do
        let b ← sandbox_controller_core.model.Ipv4Cidr.contains cidr addr
        if b then ok FirewallVerdict.Accept else evalGuestRuleList rest pkt
      | _ => evalGuestRuleList rest pkt
    | GuestFirewallRule.AcceptAllIpv4 =>
      match pkt with
      | GuestPacket.Ipv4 _ => ok FirewallVerdict.Accept
      | _ => evalGuestRuleList rest pkt
    | GuestFirewallRule.DropAllTap0 =>
      ok FirewallVerdict.Drop

private theorem eval_guest_firewall_rules_loop_eq
    (rules : Slice GuestFirewallRule) (pkt : GuestPacket) (i : Std.Usize)
    (hle : i.val ≤ rules.val.length) :
    eval_guest_firewall_rules_loop rules pkt i = evalGuestRuleList (rules.val.drop i.val) pkt := by
  suffices h : ∀ n (i : Std.Usize),
      rules.val.length - i.val = n →
      i.val ≤ rules.val.length →
      eval_guest_firewall_rules_loop rules pkt i = evalGuestRuleList (rules.val.drop i.val) pkt from
    h (rules.val.length - i.val) i rfl hle
  intro n
  induction n with
  | zero =>
    intro i hdiff hi
    have heq : i.val = rules.val.length := by omega
    have hnotlt : ¬ (i < Slice.len rules) := by
      simp only [Slice.len]
      scalar_tac
    unfold eval_guest_firewall_rules_loop
    rw [loop_unfold]
    unfold eval_guest_firewall_rules_loop.body
    simp [hnotlt, heq, evalGuestRuleList]
  | succ k ih =>
    intro i hdiff hi
    have hltVal : i.val < rules.val.length := by omega
    have hlt : i < Slice.len rules := by
      simp only [Slice.len]
      scalar_tac
    have hidx := slice_index_usize_eq rules i hltVal
    have hdrop : rules.val.drop i.val = rules.val[i.val] :: rules.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hltVal
    rcases usize_add_one_eq i (by have hr := rules.property; omega) with ⟨i2, hi2, hi2Val⟩
    have hrec : eval_guest_firewall_rules_loop rules pkt i2 =
        evalGuestRuleList (rules.val.drop (i.val + 1)) pkt := by
      have hstep := ih i2 (by omega) (by omega)
      rw [hi2Val] at hstep
      exact hstep
    unfold eval_guest_firewall_rules_loop
    rw [loop_unfold]
    simp only [eval_guest_firewall_rules_loop.body, hlt, ↓reduceIte, hidx, bind_tc_ok, hdrop]
    cases rules.val[i.val] with
    | DropIpv4Cidr cidr =>
      cases pkt with
      | Ipv4 addr =>
        rcases core_cidr_contains_total (toCoreCidr cidr) addr with ⟨bc, hbc⟩
        simp only [evalGuestRuleList, sr_contains_eq, hbc, bind_tc_ok]
        cases bc
        · simp only [Bool.false_eq_true, ↓reduceIte, hi2, bind_tc_ok, std_bind_ok]
          exact hrec
        · simp
      | Ipv6 =>
        simp only [evalGuestRuleList, hi2, bind_tc_ok, std_bind_ok]
        exact hrec
      | OtherL3 =>
        simp only [evalGuestRuleList, hi2, bind_tc_ok, std_bind_ok]
        exact hrec
    | DropHostIpv4 host =>
      cases pkt with
      | Ipv4 addr =>
        by_cases heq : addr = host
        · simp [evalGuestRuleList, heq]
        · simp only [evalGuestRuleList, heq, ↓reduceIte, hi2, bind_tc_ok, std_bind_ok]
          exact hrec
      | Ipv6 =>
        simp only [evalGuestRuleList, hi2, bind_tc_ok, std_bind_ok]
        exact hrec
      | OtherL3 =>
        simp only [evalGuestRuleList, hi2, bind_tc_ok, std_bind_ok]
        exact hrec
    | AcceptIpv4Cidr cidr =>
      cases pkt with
      | Ipv4 addr =>
        rcases core_cidr_contains_total (toCoreCidr cidr) addr with ⟨bc, hbc⟩
        simp only [evalGuestRuleList, sr_contains_eq, hbc, bind_tc_ok]
        cases bc
        · simp only [Bool.false_eq_true, ↓reduceIte, hi2, bind_tc_ok, std_bind_ok]
          exact hrec
        · simp
      | Ipv6 =>
        simp only [evalGuestRuleList, hi2, bind_tc_ok, std_bind_ok]
        exact hrec
      | OtherL3 =>
        simp only [evalGuestRuleList, hi2, bind_tc_ok, std_bind_ok]
        exact hrec
    | AcceptAllIpv4 =>
      cases pkt with
      | Ipv4 _ => simp [evalGuestRuleList]
      | Ipv6 =>
        simp only [evalGuestRuleList, hi2, bind_tc_ok, std_bind_ok]
        exact hrec
      | OtherL3 =>
        simp only [evalGuestRuleList, hi2, bind_tc_ok, std_bind_ok]
        exact hrec
    | DropAllTap0 =>
      simp [evalGuestRuleList]

private theorem eval_guest_firewall_rules_eq
    (rules : Slice GuestFirewallRule) (pkt : GuestPacket) :
    eval_guest_firewall_rules rules pkt = evalGuestRuleList rules.val pkt := by
  unfold eval_guest_firewall_rules
  simp only [slice_is_empty_eq, bind_tc_ok]
  cases h : rules.val.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hloop := eval_guest_firewall_rules_loop_eq rules pkt 0#usize (Nat.zero_le _)
    simpa using hloop
  · have hnil : rules.val = [] := by
      cases hv : rules.val
      · rfl
      · simp [hv] at h
    simp [hnil, evalGuestRuleList]

private theorem evalGuestRuleList_ipv6_drop (rs : List GuestFirewallRule) :
    evalGuestRuleList rs GuestPacket.Ipv6 = ok FirewallVerdict.Drop := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    cases r <;> simp [evalGuestRuleList, ih]

private theorem evalGuestRuleList_other_drop (rs : List GuestFirewallRule) :
    evalGuestRuleList rs GuestPacket.OtherL3 = ok FirewallVerdict.Drop := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    cases r <;> simp [evalGuestRuleList, ih]

private theorem evalGuestRuleList_drop_cidrs_append
    (cidrs : List SrIpv4Cidr) (rest : List GuestFirewallRule) (addr : Std.U32) :
    evalGuestRuleList (cidrs.map GuestFirewallRule.DropIpv4Cidr ++ rest) (GuestPacket.Ipv4 addr) =
      (do
        let b ← listContainsCore (cidrs.map toCoreCidr) addr
        if b then ok FirewallVerdict.Drop else evalGuestRuleList rest (GuestPacket.Ipv4 addr)) := by
  induction cidrs with
  | nil => simp [listContainsCore]
  | cons c cs ih =>
    simp only [List.map_cons, List.cons_append, evalGuestRuleList, sr_contains_eq, listContainsCore]
    rcases core_cidr_contains_total (toCoreCidr c) addr with ⟨bc, hbc⟩
    simp only [hbc, bind_tc_ok]
    cases bc
    · simpa using ih
    · simp

private theorem evalGuestRuleList_drop_hosts_append
    (hosts : List Std.U32) (rest : List GuestFirewallRule) (addr : Std.U32) :
    evalGuestRuleList (hosts.map GuestFirewallRule.DropHostIpv4 ++ rest) (GuestPacket.Ipv4 addr) =
      if addr ∈ hosts then ok FirewallVerdict.Drop else evalGuestRuleList rest (GuestPacket.Ipv4 addr) := by
  induction hosts with
  | nil => simp
  | cons h hs ih =>
    simp only [List.map_cons, List.cons_append, evalGuestRuleList, List.mem_cons]
    by_cases heq : addr = h
    · simp [heq]
    · simp [heq, ih]

private theorem evalGuestRuleList_accept_cidrs_append
    (cidrs : List SrIpv4Cidr) (rest : List GuestFirewallRule) (addr : Std.U32) :
    evalGuestRuleList (cidrs.map GuestFirewallRule.AcceptIpv4Cidr ++ rest) (GuestPacket.Ipv4 addr) =
      (do
        let b ← listContainsCore (cidrs.map toCoreCidr) addr
        if b then ok FirewallVerdict.Accept else evalGuestRuleList rest (GuestPacket.Ipv4 addr)) := by
  induction cidrs with
  | nil => simp [listContainsCore]
  | cons c cs ih =>
    simp only [List.map_cons, List.cons_append, evalGuestRuleList, sr_contains_eq, listContainsCore]
    rcases core_cidr_contains_total (toCoreCidr c) addr with ⟨bc, hbc⟩
    simp only [hbc, bind_tc_ok]
    cases bc
    · simpa using ih
    · simp

private theorem evalGuestRuleList_tail_ipv4 (internet_access : Bool) (addr : Std.U32) :
    evalGuestRuleList
      ((if internet_access then [GuestFirewallRule.AcceptAllIpv4] else []) ++
       [GuestFirewallRule.DropAllTap0])
      (GuestPacket.Ipv4 addr) =
      ok (if internet_access then FirewallVerdict.Accept else FirewallVerdict.Drop) := by
  cases internet_access <;> simp [evalGuestRuleList]

private theorem eval_compiled_ipv4_eq
    (internet_access : Bool)
    (allow_out deny_out : Slice SrIpv4Cidr)
    (host_addresses : Slice Std.U32)
    (pdeny : List SrIpv4Cidr)
    (rules : alloc.vec.Vec GuestFirewallRule)
    (addr : Std.U32)
    (hpdeny : pdeny.map toCoreCidr = Extracted.SandboxControllerCore.network.PLATFORM_DENY_IPV4.val)
    (hrules : rules.val =
      pdeny.map GuestFirewallRule.DropIpv4Cidr ++
      host_addresses.val.map GuestFirewallRule.DropHostIpv4 ++
      allow_out.val.map GuestFirewallRule.AcceptIpv4Cidr ++
      deny_out.val.map GuestFirewallRule.DropIpv4Cidr ++
      (if internet_access then [GuestFirewallRule.AcceptAllIpv4] else []) ++
      [GuestFirewallRule.DropAllTap0]) :
    eval_guest_firewall_rules (rulesToSlice rules) (GuestPacket.Ipv4 addr) =
      (do
        let bp ← Extracted.SandboxControllerCore.network.platform_protected_ipv4 addr
        if bp then ok FirewallVerdict.Drop
        else if addr ∈ host_addresses.val then ok FirewallVerdict.Drop
        else do
          let ba ← Extracted.SandboxControllerCore.network.ipv4_list_contains
            (toCoreCidrSlice allow_out) addr
          if ba then ok FirewallVerdict.Accept
          else do
            let bd ← Extracted.SandboxControllerCore.network.ipv4_list_contains
              (toCoreCidrSlice deny_out) addr
            if bd then ok FirewallVerdict.Drop
            else ok (if internet_access then FirewallVerdict.Accept else FirewallVerdict.Drop)) := by
  rw [eval_guest_firewall_rules_eq, rulesToSlice_val, hrules]
  simp only [List.append_assoc]
  rw [evalGuestRuleList_drop_cidrs_append, hpdeny, ← platform_protected_ipv4_eq]
  rcases platform_protected_ipv4_total addr with ⟨bp, hbp⟩
  simp only [hbp, bind_tc_ok]
  cases bp
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalGuestRuleList_drop_hosts_append]
    by_cases hmem : addr ∈ host_addresses.val
    · simp [hmem]
    · simp only [hmem, ↓reduceIte]
      rw [evalGuestRuleList_accept_cidrs_append,
        ← toCoreCidrSlice_val allow_out,
        ← ipv4_list_contains_eq]
      rcases listContainsCore_total (toCoreCidrSlice allow_out).val addr with ⟨ba, hba⟩
      rw [← ipv4_list_contains_eq] at hba
      simp only [hba, bind_tc_ok]
      cases ba
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [evalGuestRuleList_drop_cidrs_append,
          ← toCoreCidrSlice_val deny_out,
          ← ipv4_list_contains_eq]
        rcases listContainsCore_total (toCoreCidrSlice deny_out).val addr with ⟨bd, hbd⟩
        rw [← ipv4_list_contains_eq] at hbd
        simp only [hbd, bind_tc_ok]
        cases bd
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact evalGuestRuleList_tail_ipv4 internet_access addr
        · simp
      · simp
  · simp

/-! ### Contract theorem proofs (8 / 8) -/

@[qedup.proof of := CompileGuestRejectsEmptyHostBoundary]
theorem compile_guest_rejects_empty_host_boundary_ok :
    CompileGuestRejectsEmptyHostBoundary := by
  intro internet_access allow_out deny_out
  unfold compile_guest_firewall_rules
  simp

@[qedup.proof of := CompiledGuestRulesAlwaysDropIpv6AndOther]
theorem compiled_guest_rules_always_drop_ipv6_and_other_ok :
    CompiledGuestRulesAlwaysDropIpv6AndOther := by
  intro _ _ _ _ _ rules _
  constructor
  · rw [eval_guest_firewall_rules_eq]
    exact evalGuestRuleList_ipv6_drop _
  · rw [eval_guest_firewall_rules_eq]
    exact evalGuestRuleList_other_drop _

@[qedup.proof of := CompiledGuestRulesAlwaysDropPlatformProtected]
theorem compiled_guest_rules_always_drop_platform_protected_ok :
    CompiledGuestRulesAlwaysDropPlatformProtected := by
  intro is_ipv4_mode internet_access allow_out deny_out host_addresses rules addr hcomp hprot
  rcases compile_guest_firewall_rules_ok_spec _ _ _ _ _ _ hcomp with
    ⟨_, hrules⟩ | ⟨_, _, pdeny, hpdeny, hrules⟩
  · rw [eval_guest_firewall_rules_eq, rulesToSlice_val]
    simp [hrules, evalGuestRuleList]
  · rw [eval_compiled_ipv4_eq internet_access allow_out deny_out host_addresses pdeny rules addr
      hpdeny hrules]
    simp [hprot]

@[qedup.proof of := CompiledGuestRulesAlwaysDropHostLocal]
theorem compiled_guest_rules_always_drop_host_local_ok :
    CompiledGuestRulesAlwaysDropHostLocal := by
  intro is_ipv4_mode internet_access allow_out deny_out host_addresses rules addr hcomp hmem
  rcases compile_guest_firewall_rules_ok_spec _ _ _ _ _ _ hcomp with
    ⟨_, hrules⟩ | ⟨_, _, pdeny, hpdeny, hrules⟩
  · rw [eval_guest_firewall_rules_eq, rulesToSlice_val]
    simp [hrules, evalGuestRuleList]
  · rw [eval_compiled_ipv4_eq internet_access allow_out deny_out host_addresses pdeny rules addr
      hpdeny hrules]
    rcases platform_protected_ipv4_total addr with ⟨bp, hbp⟩
    simp only [hbp, bind_tc_ok]
    cases bp <;> simp [hmem]

@[qedup.proof of := CompiledGuestRulesRefinesNetworkPolicy]
theorem compiled_guest_rules_refines_network_policy_ok :
    CompiledGuestRulesRefinesNetworkPolicy := by
  intro is_ipv4_mode internet_access allow_out deny_out host_addresses rules addr hcomp hnotmem
  rcases compile_guest_firewall_rules_ok_spec _ _ _ _ _ _ hcomp with
    ⟨hfalse, hrules⟩ | ⟨htrue, _, pdeny, hpdeny, hrules⟩
  · rw [eval_guest_firewall_rules_eq, rulesToSlice_val]
    simp [hrules, evalGuestRuleList, hfalse]
  · rw [eval_compiled_ipv4_eq internet_access allow_out deny_out host_addresses pdeny rules addr
      hpdeny hrules]
    rw [htrue]
    simp only [true_and]
    unfold Extracted.SandboxControllerCore.network.decide_ipv4_egress
    rcases platform_protected_ipv4_total addr with ⟨bp, hbp⟩
    simp only [hbp, bind_tc_ok]
    cases bp
    · simp only [Bool.false_eq_true, ↓reduceIte, hnotmem]
      rcases listContainsCore_total (toCoreCidrSlice allow_out).val addr with ⟨ba, hba⟩
      rw [← ipv4_list_contains_eq] at hba
      simp only [hba, bind_tc_ok]
      cases ba
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases listContainsCore_total (toCoreCidrSlice deny_out).val addr with ⟨bd, hbd⟩
        rw [← ipv4_list_contains_eq] at hbd
        simp only [hbd, bind_tc_ok]
        cases bd
        · cases internet_access <;> simp
        · simp
      · simp
    · simp

@[qedup.proof of := CompiledGuestRulesDenyAllDropsAll]
theorem compiled_guest_rules_deny_all_drops_all_ok :
    CompiledGuestRulesDenyAllDropsAll := by
  intro internet_access allow_out deny_out host_addresses rules pkt hcomp
  rcases compile_guest_firewall_rules_ok_spec _ _ _ _ _ _ hcomp with
    ⟨_, hrules⟩ | ⟨habs, _⟩
  · rw [eval_guest_firewall_rules_eq, rulesToSlice_val]
    simp [hrules, evalGuestRuleList]
  · cases habs

/-! ### Exact specifications for `compile_root_forward_rules` / `eval_root_forward_rules` -/

private theorem rootRulesToSlice_val (v : alloc.vec.Vec RootForwardRule) :
    (rootRulesToSlice v).val = v.val :=
  slice_from_val v.val v.len_ineq

private theorem push_root_drop_cidrs_loop_eq_ok
    (cidrs : Slice SrIpv4Cidr) (compiled res : alloc.vec.Vec RootForwardRule)
    (i : Std.Usize) (hle : i.val ≤ cidrs.val.length)
    (hok : push_root_drop_cidrs_loop compiled cidrs i = ok res) :
    res.val = compiled.val ++ (cidrs.val.drop i.val).map RootForwardRule.DropIpv4Cidr := by
  unfold push_root_drop_cidrs_loop at hok
  refine loop_eq_ok_inv
    (measure := fun p : alloc.vec.Vec RootForwardRule × Std.Usize => cidrs.val.length - p.2.val)
    (inv := fun p => p.2.val ≤ cidrs.val.length ∧
      p.1.val ++ (cidrs.val.drop p.2.val).map RootForwardRule.DropIpv4Cidr =
        compiled.val ++ (cidrs.val.drop i.val).map RootForwardRule.DropIpv4Cidr)
    (post := fun r => r.val =
      compiled.val ++ (cidrs.val.drop i.val).map RootForwardRule.DropIpv4Cidr)
    (fun (c, j) => push_root_drop_cidrs_loop.body cidrs c j)
    ?_ (compiled, i) res ⟨hle, rfl⟩ hok
  intro ⟨c, j⟩ r ⟨hj, hinv⟩ hbody
  dsimp only at hj hinv
  unfold push_root_drop_cidrs_loop.body at hbody
  dsimp only at hbody
  by_cases hlt : j < Slice.len cidrs
  · have hltVal : j.val < cidrs.val.length := by
      simp only [Slice.len] at hlt
      scalar_tac
    have hidx := slice_index_usize_eq cidrs j hltVal
    simp only [hlt, ↓reduceIte, hidx, bind_tc_ok] at hbody
    rcases bind_eq_ok hbody with ⟨c1, hc1, hbody⟩
    rcases bind_eq_ok hbody with ⟨j2, hj2, hbody⟩
    have hdone := Result.ok_injective hbody
    rw [← hdone]
    have hc1Val := vec_push_val_of_eq_ok c c1 _ hc1
    rcases usize_add_one_eq j (by have hc := cidrs.property; omega) with ⟨j2', hj2', hj2'Val⟩
    rw [hj2'] at hj2
    have hj2Eq : j2 = j2' := (Result.ok_injective hj2).symm
    subst hj2Eq
    dsimp only
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    rw [hc1Val, hj2'Val, ← hinv, List.append_assoc]
    have hdrop : cidrs.val.drop j.val = cidrs.val[j.val] :: cidrs.val.drop (j.val + 1) :=
      List.drop_eq_getElem_cons hltVal
    simp only [List.singleton_append, ← List.map_cons, ← hdrop]
  · have heq : j.val = cidrs.val.length := by
      simp only [Slice.len] at hlt
      scalar_tac
    simp only [hlt, ↓reduceIte] at hbody
    have hdone := Result.ok_injective hbody
    rw [← hdone]
    dsimp only
    have hnil : cidrs.val.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil, List.map_nil, List.append_nil] at hinv
    exact hinv

private theorem push_root_drop_cidrs_eq_ok
    (cidrs : Slice SrIpv4Cidr) (compiled res : alloc.vec.Vec RootForwardRule)
    (hok : push_root_drop_cidrs compiled cidrs = ok res) :
    res.val = compiled.val ++ cidrs.val.map RootForwardRule.DropIpv4Cidr := by
  have h := push_root_drop_cidrs_loop_eq_ok cidrs compiled res 0#usize (Nat.zero_le _) hok
  simpa using h

private theorem compile_root_forward_rules_val
    (expected_ns_addr : Std.U32) (rules : alloc.vec.Vec RootForwardRule)
    (hcomp : compile_root_forward_rules expected_ns_addr = ok rules) :
    ∃ pdeny : Slice SrIpv4Cidr,
      sandbox_controller_core.network.PLATFORM_DENY_IPV4 = ok pdeny ∧
      pdeny.val.map toCoreCidr =
        Extracted.SandboxControllerCore.network.PLATFORM_DENY_IPV4.val ∧
      rules.val =
        [RootForwardRule.DropIpv6,
         RootForwardRule.DropSourceMismatch expected_ns_addr,
         RootForwardRule.DropFibLocal] ++
        pdeny.val.map RootForwardRule.DropIpv4Cidr ++
        [RootForwardRule.AcceptAll] := by
  unfold compile_root_forward_rules at hcomp
  rcases bind_eq_ok hcomp with ⟨v1, hv1, hcomp⟩
  rcases bind_eq_ok hcomp with ⟨v2, hv2, hcomp⟩
  rcases bind_eq_ok hcomp with ⟨v3, hv3, hcomp⟩
  rcases bind_eq_ok hcomp with ⟨pdeny, hpdeny, hcomp⟩
  rcases bind_eq_ok hcomp with ⟨v4, hv4, hcomp⟩
  have hv5 := vec_push_val_of_eq_ok v4 rules _ hcomp
  have hv4Val := push_root_drop_cidrs_eq_ok pdeny v3 v4 hv4
  have hv3Val := vec_push_val_of_eq_ok v2 v3 _ hv3
  have hv2Val := vec_push_val_of_eq_ok v1 v2 _ hv2
  have hv1Val := vec_push_val_of_eq_ok (alloc.vec.Vec.new RootForwardRule) v1 _ hv1
  rcases sr_platform_deny_val with ⟨pdeny', hpdeny', hmap⟩
  rw [hpdeny] at hpdeny'
  have hpEq : pdeny = pdeny' := Result.ok_injective hpdeny'
  subst hpEq
  refine ⟨pdeny, hpdeny, hmap, ?_⟩
  simp [hv5, hv4Val, hv3Val, hv2Val, hv1Val, alloc.vec.Vec.new, List.append_assoc]

private def evalRootRuleList (rs : List RootForwardRule)
    (is_ipv6 : Bool) (saddr : Std.U32) (is_fib_local : Bool) (daddr : Std.U32) :
    Result FirewallVerdict :=
  match rs with
  | [] => ok FirewallVerdict.Drop
  | RootForwardRule.DropIpv6 :: rest =>
    if is_ipv6 then ok FirewallVerdict.Drop
    else evalRootRuleList rest is_ipv6 saddr is_fib_local daddr
  | RootForwardRule.DropSourceMismatch expected :: rest =>
    if saddr != expected then ok FirewallVerdict.Drop
    else evalRootRuleList rest is_ipv6 saddr is_fib_local daddr
  | RootForwardRule.DropFibLocal :: rest =>
    if is_fib_local then ok FirewallVerdict.Drop
    else evalRootRuleList rest is_ipv6 saddr is_fib_local daddr
  | RootForwardRule.DropIpv4Cidr cidr :: rest => do
    let b ← Extracted.SandboxControllerCore.model.Ipv4Cidr.contains (toCoreCidr cidr) daddr
    if b then ok FirewallVerdict.Drop
    else evalRootRuleList rest is_ipv6 saddr is_fib_local daddr
  | RootForwardRule.AcceptAll :: _ => ok FirewallVerdict.Accept

private theorem eval_root_forward_rules_loop_eq
    (rules : Slice RootForwardRule) (is_ipv6 : Bool) (saddr : Std.U32)
    (is_fib_local : Bool) (daddr : Std.U32) (i : Std.Usize) (hle : i.val ≤ rules.val.length) :
    eval_root_forward_rules_loop rules is_ipv6 saddr is_fib_local daddr i =
      evalRootRuleList (rules.val.drop i.val) is_ipv6 saddr is_fib_local daddr := by
  have h : ∀ n (i : Std.Usize),
      rules.val.length - i.val = n →
      i.val ≤ rules.val.length →
      eval_root_forward_rules_loop rules is_ipv6 saddr is_fib_local daddr i =
        evalRootRuleList (rules.val.drop i.val) is_ipv6 saddr is_fib_local daddr := by
    intro n
    induction n with
    | zero =>
      intro i hdiff hcur
      have heq : i.val = rules.val.length := by omega
      have hnotlt : ¬ (i < Slice.len rules) := by simp only [Slice.len]; scalar_tac
      unfold eval_root_forward_rules_loop
      rw [loop_unfold]
      unfold eval_root_forward_rules_loop.body
      simp [hnotlt, heq, evalRootRuleList]
    | succ k ih =>
      intro i hdiff hcur
      have hltVal : i.val < rules.val.length := by omega
      have hlt : i < Slice.len rules := by simp only [Slice.len]; scalar_tac
      have hidx := slice_index_usize_eq rules i hltVal
      have hdrop : rules.val.drop i.val = rules.val[i.val] :: rules.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons hltVal
      rcases usize_add_one_eq i (by have hr := rules.property; omega) with
        ⟨next, hnext, hnextVal⟩
      have hrec :
          eval_root_forward_rules_loop rules is_ipv6 saddr is_fib_local daddr next =
            evalRootRuleList (rules.val.drop (i.val + 1)) is_ipv6 saddr is_fib_local daddr := by
        have := ih next (by omega) (by omega)
        rw [hnextVal] at this
        exact this
      unfold eval_root_forward_rules_loop
      rw [loop_unfold]
      conv_lhs =>
        arg 1
        simp only [eval_root_forward_rules_loop.body, hlt, ↓reduceIte, hidx, bind_tc_ok]
      rw [hdrop]
      cases hrule : rules.val[i.val] with
      | DropIpv6 =>
        cases is_ipv6
        · simp [evalRootRuleList, hnext, std_bind_ok, ← hrec, eval_root_forward_rules_loop]
        · simp [evalRootRuleList, std_bind_ok]
      | DropSourceMismatch expected =>
        by_cases hne : saddr != expected
        · simp [evalRootRuleList, hne, std_bind_ok]
        · simp [evalRootRuleList, hne, hnext, std_bind_ok, ← hrec, eval_root_forward_rules_loop]
      | DropFibLocal =>
        cases is_fib_local
        · simp [evalRootRuleList, hnext, std_bind_ok, ← hrec, eval_root_forward_rules_loop]
        · simp [evalRootRuleList, std_bind_ok]
      | DropIpv4Cidr cidr =>
        rcases core_cidr_contains_total (toCoreCidr cidr) daddr with ⟨bc, hbc⟩
        simp only [evalRootRuleList, sr_contains_eq, hbc, bind_tc_ok]
        cases bc
        · simp [hnext, std_bind_ok, ← hrec, eval_root_forward_rules_loop]
        · simp [std_bind_ok]
      | AcceptAll =>
        simp [evalRootRuleList, std_bind_ok]
  exact h (rules.val.length - i.val) i rfl hle

private theorem eval_root_forward_rules_eq
    (rules : Slice RootForwardRule) (is_ipv6 : Bool) (saddr : Std.U32)
    (is_fib_local : Bool) (daddr : Std.U32) :
    eval_root_forward_rules rules is_ipv6 saddr is_fib_local daddr =
      evalRootRuleList rules.val is_ipv6 saddr is_fib_local daddr := by
  unfold eval_root_forward_rules
  rw [slice_is_empty_eq]
  cases h : rules.val with
  | nil => simp [evalRootRuleList]
  | cons hd tl =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    have hl := eval_root_forward_rules_loop_eq rules is_ipv6 saddr is_fib_local daddr
      0#usize (Nat.zero_le _)
    simpa [h] using hl

private theorem eval_root_drop_cidrs_accept_eq
    (cs : List SrIpv4Cidr) (is_ipv6 : Bool) (saddr : Std.U32)
    (is_fib_local : Bool) (daddr : Std.U32) :
    evalRootRuleList (cs.map RootForwardRule.DropIpv4Cidr ++ [RootForwardRule.AcceptAll])
      is_ipv6 saddr is_fib_local daddr =
    (do
      let hit ← listContainsCore (cs.map toCoreCidr) daddr
      if hit then ok FirewallVerdict.Drop else ok FirewallVerdict.Accept) := by
  induction cs with
  | nil => simp [evalRootRuleList, listContainsCore, bind_tc_ok]
  | cons c rest ih =>
    rcases core_cidr_contains_total (toCoreCidr c) daddr with ⟨bc, hbc⟩
    simp only [List.map_cons, List.cons_append, evalRootRuleList, listContainsCore, hbc, bind_tc_ok]
    cases bc
    · exact ih
    · simp

private theorem eval_compiled_root_eq
    (expected_ns_addr : Std.U32) (rules : alloc.vec.Vec RootForwardRule)
    (is_ipv6 : Bool) (saddr : Std.U32) (is_fib_local : Bool) (daddr : Std.U32)
    (hcomp : compile_root_forward_rules expected_ns_addr = ok rules) :
    eval_root_forward_rules (rootRulesToSlice rules) is_ipv6 saddr is_fib_local daddr =
      if is_ipv6 then ok FirewallVerdict.Drop
      else if saddr != expected_ns_addr then ok FirewallVerdict.Drop
      else if is_fib_local then ok FirewallVerdict.Drop
      else (do
        let bp ← Extracted.SandboxControllerCore.network.platform_protected_ipv4 daddr
        if bp then ok FirewallVerdict.Drop else ok FirewallVerdict.Accept) := by
  rcases compile_root_forward_rules_val expected_ns_addr rules hcomp with ⟨pdeny, _, hmap, hval⟩
  rw [eval_root_forward_rules_eq, rootRulesToSlice_val, hval]
  cases is_ipv6
  · by_cases hs : saddr = expected_ns_addr
    · cases is_fib_local
      · simp only [Bool.false_eq_true, ↓reduceIte, hs, bne_self_eq_false, evalRootRuleList,
          List.cons_append, List.nil_append]
        rw [eval_root_drop_cidrs_accept_eq, hmap, ← platform_protected_ipv4_eq]
      · simp [hs, evalRootRuleList]
    · simp [hs, evalRootRuleList]
  · simp [evalRootRuleList]

@[qedup.proof of := EvalRootForwardRulesEmptyDrops]
theorem eval_root_forward_rules_empty_drops_ok : EvalRootForwardRulesEmptyDrops := by
  intro is_ipv6 saddr is_fib_local daddr
  rw [eval_root_forward_rules_eq, slice_new_val]
  rfl

@[qedup.proof of := CompiledRootRulesAlwaysDropIpv6SpoofLocalAndPlatform]
theorem compiled_root_rules_always_drop_ipv6_spoof_local_and_platform_ok :
    CompiledRootRulesAlwaysDropIpv6SpoofLocalAndPlatform := by
  intro expected_ns_addr rules is_ipv6 saddr is_fib_local daddr hcomp hdrop
  rw [eval_compiled_root_eq expected_ns_addr rules is_ipv6 saddr is_fib_local daddr hcomp]
  rcases platform_protected_ipv4_total daddr with ⟨bp, hbp⟩
  cases is_ipv6
  · by_cases hs : saddr = expected_ns_addr
    · cases is_fib_local
      · simp only [Bool.false_eq_true, ↓reduceIte, hs, bne_self_eq_false, hbp, bind_tc_ok]
        rcases hdrop with h6 | hne | hfl | hp
        · cases h6
        · exact absurd hs hne
        · cases hfl
        · rw [hbp] at hp
          have htrue : bp = true := Result.ok_injective hp
          simp [htrue]
      · simp [hs]
    · simp [hs]
  · simp

@[qedup.proof of := CompiledRootRulesRefinesGuard]
theorem compiled_root_rules_refines_guard_ok : CompiledRootRulesRefinesGuard := by
  intro expected_ns_addr rules is_ipv6 saddr is_fib_local daddr hcomp
  rw [eval_compiled_root_eq expected_ns_addr rules is_ipv6 saddr is_fib_local daddr hcomp]
  rcases platform_protected_ipv4_total daddr with ⟨bp, hbp⟩
  cases is_ipv6
  · by_cases hs : saddr = expected_ns_addr
    · cases is_fib_local
      · simp only [Bool.false_eq_true, ↓reduceIte, hs, bne_self_eq_false, hbp, bind_tc_ok]
        cases bp <;> simp
      · simp [hs]
    · simp [hs]
  · simp

private theorem vec_push_ok_of_lt {T : Type}
    (v : alloc.vec.Vec T) (x : T) (hlt : v.val.length < Std.Usize.max) :
    ∃ v' : alloc.vec.Vec T, alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push
  dsimp only
  split
  · refine ⟨_, rfl, ?_⟩
    change (Data.ListN.ListN.fromList (List.concat v.val x)).toList = v.val ++ [x]
    rw [Data.ListN.ListN.from_to_inverse, List.concat_eq_append]
  · rename_i hge
    exfalso
    apply hge
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    right
    omega

private theorem push_root_drop_cidrs_loop_total
    (cidrs : Slice SrIpv4Cidr) (compiled : alloc.vec.Vec RootForwardRule)
    (i : Std.Usize) (hle : i.val ≤ cidrs.val.length)
    (hcap : compiled.val.length + (cidrs.val.length - i.val) ≤ Std.Usize.max) :
    ∃ res : alloc.vec.Vec RootForwardRule,
      push_root_drop_cidrs_loop compiled cidrs i = ok res := by
  have h : ∀ n (compiled : alloc.vec.Vec RootForwardRule) (i : Std.Usize),
      cidrs.val.length - i.val = n →
      i.val ≤ cidrs.val.length →
      compiled.val.length + (cidrs.val.length - i.val) ≤ Std.Usize.max →
      ∃ res, push_root_drop_cidrs_loop compiled cidrs i = ok res := by
    intro n
    induction n with
    | zero =>
      intro compiled i hdiff hcur _
      have hnotlt : ¬ (i < Slice.len cidrs) := by simp only [Slice.len]; scalar_tac
      refine ⟨compiled, ?_⟩
      unfold push_root_drop_cidrs_loop
      rw [loop_unfold]
      unfold push_root_drop_cidrs_loop.body
      simp [hnotlt, std_bind_ok]
    | succ k ih =>
      intro compiled i hdiff hcur hcap
      have hltVal : i.val < cidrs.val.length := by omega
      have hlt : i < Slice.len cidrs := by simp only [Slice.len]; scalar_tac
      have hidx := slice_index_usize_eq cidrs i hltVal
      rcases vec_push_ok_of_lt compiled (RootForwardRule.DropIpv4Cidr cidrs.val[i.val])
        (by omega) with ⟨c1, hc1, hc1Val⟩
      rcases usize_add_one_eq i (by have hc := cidrs.property; omega) with
        ⟨i2, hi2, hi2Val⟩
      rcases ih c1 i2 (by omega) (by omega)
        (by rw [hc1Val, List.length_append, List.length_singleton]; omega) with
        ⟨res, hres⟩
      refine ⟨res, ?_⟩
      unfold push_root_drop_cidrs_loop
      rw [loop_unfold]
      unfold push_root_drop_cidrs_loop.body
      dsimp only
      simp only [hlt, ↓reduceIte, hidx, bind_tc_ok]
      erw [hc1]
      simp only [bind_tc_ok, hi2, std_bind_ok]
      exact hres
  exact h (cidrs.val.length - i.val) compiled i rfl hle hcap

private theorem compile_root_forward_rules_total (expected_ns_addr : Std.U32) :
    ∃ rules : alloc.vec.Vec RootForwardRule,
      compile_root_forward_rules expected_ns_addr = ok rules := by
  rcases sr_platform_deny_val with ⟨pdeny, hpdeny, hmap⟩
  have hlen : pdeny.val.length = 15 := by
    have hmapLen : (pdeny.val.map toCoreCidr).length = 15 := by
      rw [hmap]
      unfold Extracted.SandboxControllerCore.network.PLATFORM_DENY_IPV4
      decide
    simpa using hmapLen
  have hmax : 19 ≤ Std.Usize.max := by
    have hnb := System.Platform.numBits_eq
    rcases hnb with h | h <;> simp [Std.Usize.max, Usize.numBits, h]
  unfold compile_root_forward_rules
  rcases vec_push_ok_of_lt (alloc.vec.Vec.new RootForwardRule) RootForwardRule.DropIpv6
    (by simp [alloc.vec.Vec.new]; omega) with ⟨v1, hv1, hv1Val⟩
  rcases vec_push_ok_of_lt v1 (RootForwardRule.DropSourceMismatch expected_ns_addr)
    (by simp [hv1Val, alloc.vec.Vec.new]; omega) with ⟨v2, hv2, hv2Val⟩
  rcases vec_push_ok_of_lt v2 RootForwardRule.DropFibLocal
    (by simp [hv2Val, hv1Val, alloc.vec.Vec.new]; omega) with ⟨v3, hv3, hv3Val⟩
  rcases push_root_drop_cidrs_loop_total pdeny v3 0#usize (Nat.zero_le _)
    (by simp [hv3Val, hv2Val, hv1Val, alloc.vec.Vec.new, hlen]; omega) with ⟨v4, hv4⟩
  have hv4Len : v4.val.length = 18 := by
    have hv4Val := push_root_drop_cidrs_eq_ok pdeny v3 v4 hv4
    simp [hv4Val, hv3Val, hv2Val, hv1Val, alloc.vec.Vec.new, hlen]
  rcases vec_push_ok_of_lt v4 RootForwardRule.AcceptAll (by omega) with ⟨v5, hv5, _⟩
  exact ⟨v5, by simp [hv1, hv2, hv3, hpdeny, hv4, hv5, bind_tc_ok]⟩

@[qedup.proof of := EvalRootForwardGuardBlocksIpv6SpoofLocalAndPlatform]
theorem eval_root_forward_guard_blocks_ipv6_spoof_local_and_platform_ok :
    EvalRootForwardGuardBlocksIpv6SpoofLocalAndPlatform := by
  intro is_ipv6 saddr expected_ns_addr is_fib_local daddr
  unfold eval_root_forward_guard
  rcases compile_root_forward_rules_total expected_ns_addr with ⟨rules, hcomp⟩
  simp only [hcomp, bind_tc_ok]
  exact ⟨
    compiled_root_rules_always_drop_ipv6_spoof_local_and_platform_ok
      expected_ns_addr rules is_ipv6 saddr is_fib_local daddr hcomp,
    compiled_root_rules_refines_guard_ok
      expected_ns_addr rules is_ipv6 saddr is_fib_local daddr hcomp⟩

private theorem uplink_subnet_base_eq_some
    (n : Std.U64) (hn : n.val ≤ 1048575) :
    ∃ b : Std.U32,
      uplink_subnet_base n = ok (some b) ∧
      b.val = 0x64400000 + 4 * n.val := by
  unfold uplink_subnet_base
  have hnotgt : ¬ (n > MAX_UPLINK_VM_NUMBER) := by
    have hm : MAX_UPLINK_VM_NUMBER.val = 1048575 := by
      simp [MAX_UPLINK_VM_NUMBER]
    scalar_tac
  simp only [hnotgt, ↓reduceIte, lift, bind_tc_ok]
  have hcastVal : (UScalar.cast .U32 n).val = n.val := by
    simp only [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by change n.val < 2 ^ 32; omega)
  have hmulSpec : (UScalar.cast .U32 n * 4#u32) ⦃ fun off => off.val = 4 * n.val ⦄ := by
    step
    omega
  rcases wp_spec_exists hmulSpec with ⟨off, hoff, hoffVal⟩
  have hstart : UPLINK_POOL_START.val = 0x64400000 := by
    simp [UPLINK_POOL_START]
  have haddSpec : (UPLINK_POOL_START + off) ⦃ fun b => b.val = 0x64400000 + 4 * n.val ⦄ := by
    step
    omega
  rcases wp_spec_exists haddSpec with ⟨b, hb, hbVal⟩
  exact ⟨b, by simp [hoff, hb], hbVal⟩

@[qedup.proof of := UplinkSubnetDisjointAndInCgnatPool]
theorem uplink_subnet_disjoint_and_in_cgnat_pool_ok :
    UplinkSubnetDisjointAndInCgnatPool := by
  constructor
  · intro n
    constructor
    · intro hgt
      unfold uplink_subnet_base
      have hm : MAX_UPLINK_VM_NUMBER.val = 1048575 := by
        simp [MAX_UPLINK_VM_NUMBER]
      have hgtU : n > MAX_UPLINK_VM_NUMBER := by scalar_tac
      simp [hgtU]
    · intro hle
      rcases uplink_subnet_base_eq_some n hle with ⟨b, hb, hbVal⟩
      exact ⟨b, hb, by omega, by omega⟩
  · intro n1 n2 b1 b2 h1 h2 hne hb1 hb2
    rcases uplink_subnet_base_eq_some n1 h1 with ⟨b1', hb1', hb1Val⟩
    rcases uplink_subnet_base_eq_some n2 h2 with ⟨b2', hb2', hb2Val⟩
    rw [hb1] at hb1'
    rw [hb2] at hb2'
    have heq1 : b1 = b1' := Option.some.inj (Result.ok_injective hb1')
    have heq2 : b2 = b2' := Option.some.inj (Result.ok_injective hb2')
    subst heq1
    subst heq2
    have hvalNe : n1.val ≠ n2.val := by
      intro heq
      apply hne
      scalar_tac
    omega

end Proofs.Units.SandboxRuntime.EgressFirewall
