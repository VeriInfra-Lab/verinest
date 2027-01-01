import Qedup
import Aeneas
import Proofs.Units.ControllerCore.AccessGate.Contract

namespace Proofs.Units.ControllerCore.AccessGate

open Aeneas Aeneas.Std Result
open Extracted.SandboxControllerCore
open Extracted.SandboxControllerCore.auxiliary
open Extracted.SandboxControllerCore.model

@[qedup.proof of := HandleFileWriteRejectsNonRunning]
theorem handle_file_write_rejects_non_running_ok :
    HandleFileWriteRejectsNonRunning := by
  intro w actor sid gen rec hGet hNotRunning
  unfold handle_file_write
  rw [hGet, bind_tc_ok]
  dsimp only
  cases hp : rec.phase
  · simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant, bind_tc_ok]
  · exact absurd hp hNotRunning
  · simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant, bind_tc_ok]
  · simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant, bind_tc_ok]
  · simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant, bind_tc_ok]
  · simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant, bind_tc_ok]

@[qedup.proof of := HandleFileWriteRejectsWrongGeneration]
theorem handle_file_write_rejects_wrong_generation_ok :
    HandleFileWriteRejectsWrongGeneration := by
  intro w actor sid gen rec hGet hRunning hNonTerm hNeGen
  unfold handle_file_write
  rw [hGet, bind_tc_ok]
  dsimp only
  rw [hRunning]
  simp [hNonTerm, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant, bind_tc_ok,
    bne_iff_ne, hNeGen]

private theorem phase_ne_running_or_terminal_gate {α : Type} (rec : SandboxRecord)
    (hBad : rec.phase ≠ Phase.Running ∨ rec.terminal = true)
    (k : Result (core.result.Result α AuxiliaryReject)) :
    (do
      let b ← core.cmp.PartialEq.ne.trait_default
        Phase.Insts.CoreCmpPartialEqPhase rec.phase Phase.Running
      if b then ok (core.result.Result.Err AuxiliaryReject.WrongPhase)
      else if rec.terminal then ok (core.result.Result.Err AuxiliaryReject.WrongPhase)
      else k) = ok (core.result.Result.Err AuxiliaryReject.WrongPhase) := by
  rcases hBad with hNotRunning | hTerm
  · cases hp : rec.phase
    · simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant, bind_tc_ok]
    · exact absurd hp hNotRunning
    · simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant, bind_tc_ok]
    · simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant, bind_tc_ok]
    · simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant, bind_tc_ok]
    · simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant, bind_tc_ok]
  · cases rec.phase <;>
      simp [hTerm, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant, bind_tc_ok]

@[qedup.proof of := HandleFileReadRejectsNonRunningOrTerminal]
theorem handle_file_read_rejects_non_running_or_terminal_ok :
    HandleFileReadRejectsNonRunningOrTerminal := by
  intro w actor sid gen rec hGet hBad
  unfold handle_file_read
  rw [hGet, bind_tc_ok]
  dsimp only
  exact phase_ne_running_or_terminal_gate rec hBad _

@[qedup.proof of := HandleFileWriteRejectsNonRunningOrTerminal]
theorem handle_file_write_rejects_non_running_or_terminal_ok :
    HandleFileWriteRejectsNonRunningOrTerminal := by
  intro w actor sid gen rec hGet hBad
  unfold handle_file_write
  rw [hGet, bind_tc_ok]
  dsimp only
  exact phase_ne_running_or_terminal_gate rec hBad _

@[qedup.proof of := HandleExecRejectsNonRunningOrTerminal]
theorem handle_exec_rejects_non_running_or_terminal_ok :
    HandleExecRejectsNonRunningOrTerminal := by
  intro w actor sid vm rec hGet hBad
  unfold handle_exec
  rw [hGet, bind_tc_ok]
  dsimp only
  exact phase_ne_running_or_terminal_gate rec hBad _

@[qedup.proof of := HandleIngressRejectsNonRunningOrTerminal]
theorem handle_ingress_rejects_non_running_or_terminal_ok :
    HandleIngressRejectsNonRunningOrTerminal := by
  intro w actor sid vm slot rec hGet hBad
  unfold handle_ingress
  rw [hGet, bind_tc_ok]
  dsimp only
  exact phase_ne_running_or_terminal_gate rec hBad _

@[qedup.proof of := HandleEgressRejectsNonRunningOrTerminal]
theorem handle_egress_rejects_non_running_or_terminal_ok :
    HandleEgressRejectsNonRunningOrTerminal := by
  intro w sid vm slot rec hGet hBad
  unfold egress_admission_gate
  rw [hGet, bind_tc_ok]
  dsimp only
  exact phase_ne_running_or_terminal_gate rec hBad _

/-! ## M4 (#1351 S1): Multi-Tenant Access Non-Interference & Capability Guards -/

private theorem phase_running_non_term_gate {α : Type} (rec : SandboxRecord)
    (hRunning : rec.phase = Phase.Running) (hNonTerm : rec.terminal = false)
    (k : Result (core.result.Result α AuxiliaryReject)) :
    (do
      let b ← core.cmp.PartialEq.ne.trait_default
        Phase.Insts.CoreCmpPartialEqPhase rec.phase Phase.Running
      if b then ok (core.result.Result.Err AuxiliaryReject.WrongPhase)
      else if rec.terminal then ok (core.result.Result.Err AuxiliaryReject.WrongPhase)
      else k) = k := by
  simp [hRunning, hNonTerm, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant, bind_tc_ok]

private theorem wp_spec_exists {α : Type} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ x, m = ok x ∧ p x := by
  cases h with
  | ret hx => exact ⟨_, rfl, hx⟩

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

private theorem pure_eq_ok {α : Type} (x : α) : (pure x : Result α) = ok x :=
  rfl

private theorem eq_and_then_iff {m n : Result Bool} {P Q : Prop}
    (hmTot : ∃ r, m = ok r) (hmIff : m = ok true ↔ P) (hnIff : n = ok true ↔ Q) :
    (do let b ← m; if b = true then n else ok false) = ok true ↔ P ∧ Q := by
  rcases hmTot with ⟨r, hr⟩
  rw [hr, bind_tc_ok]
  cases r
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h; exact absurd (Result.ok_injective h) (by decide)
    · rintro ⟨hP, _⟩
      have ht := hmIff.mpr hP
      rw [ht] at hr
      exact absurd (Result.ok_injective hr) (by decide)
  · simp only [↓reduceIte, hnIff]
    have hP : P := hmIff.mp hr
    constructor
    · intro hQ; exact ⟨hP, hQ⟩
    · rintro ⟨_, hQ⟩; exact hQ

private theorem eq_and_then_tot (m n : Result Bool)
    (hm : ∃ r, m = ok r) (hn : ∃ r, n = ok r) :
    ∃ r, (do let b ← m; if b = true then n else ok false) = ok r := by
  rcases hm with ⟨b, hb⟩
  rw [hb, bind_tc_ok]
  cases b
  · exact ⟨false, rfl⟩
  · exact hn

private theorem list_allM_total {α : Type} (f : α → Result Bool)
    (hTot : ∀ x, ∃ b, f x = ok b) : ∀ l : List α, ∃ r : Bool, List.allM f l = ok r
  | [] => ⟨true, rfl⟩
  | a :: t => by
    rcases hTot a with ⟨b, hb⟩
    rcases list_allM_total f hTot t with ⟨rt, hrt⟩
    cases b with
    | false => exact ⟨false, by simp [List.allM, hb, bind_tc_ok, pure_eq_ok]⟩
    | true => exact ⟨rt, by simp [List.allM, hb, hrt, bind_tc_ok]⟩

private theorem list_allM_eq_true_iff {α : Type} (inst : core.cmp.PartialEq α α)
    (hEq : ∀ a b : α, inst.eq a b = ok true ↔ a = b)
    (hTot : ∀ a b : α, ∃ r : Bool, inst.eq a b = ok r) :
    ∀ (xs ys : List α), xs.length = ys.length →
      (List.allM (fun (p : α × α) => inst.eq p.1 p.2) (List.zip xs ys) = ok true ↔ xs = ys)
  | [], [], _ => by simp [pure_eq_ok]
  | x :: xs, y :: ys, hLen => by
    have hLen' : xs.length = ys.length := by simpa using hLen
    have ih := list_allM_eq_true_iff inst hEq hTot xs ys hLen'
    simp only [List.zip_cons_cons, List.allM]
    rcases hTot x y with ⟨b, hb⟩
    rw [hb, bind_tc_ok]
    cases b
    · simp only [pure_eq_ok]
      constructor
      · intro h; exact absurd (Result.ok_injective h) (by decide)
      · intro h
        have hxy : x = y := by injection h
        subst hxy
        have ht := (hEq x x).mpr rfl
        rw [ht] at hb
        exact absurd (Result.ok_injective hb) (by decide)
    · dsimp only
      rw [ih]
      constructor
      · intro htl
        have hxy : x = y := (hEq x y).mp hb
        subst hxy htl
        rfl
      · intro h
        injection h

private theorem vec_eq_iff {α : Type} (inst : core.cmp.PartialEq α α)
    (hEq : ∀ a b : α, inst.eq a b = ok true ↔ a = b)
    (hTot : ∀ a b : α, ∃ r : Bool, inst.eq a b = ok r)
    (v1 v2 : alloc.vec.Vec α) :
    alloc.vec.partial_eq.PartialEqVec.eq inst v1 v2 = ok true ↔ v1 = v2 := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  by_cases hLen : v1.length = v2.length
  · simp only [hLen, ↓reduceIte]
    have hL := list_allM_eq_true_iff inst hEq hTot v1.val v2.val
      (by simpa [alloc.vec.Vec.length] using hLen)
    rw [hL]
    constructor
    · intro hVal
      exact alloc.vec.Vec.ext v1 v2 hVal
    · intro h
      subst h
      rfl
  · simp only [hLen, ↓reduceIte]
    constructor
    · intro h; exact absurd (Result.ok_injective h) (by decide)
    · intro h; subst h; exact absurd rfl hLen

private theorem vec_eq_tot {α : Type} (inst : core.cmp.PartialEq α α)
    (hTot : ∀ a b : α, ∃ r : Bool, inst.eq a b = ok r)
    (v1 v2 : alloc.vec.Vec α) :
    ∃ r : Bool, alloc.vec.partial_eq.PartialEqVec.eq inst v1 v2 = ok r := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  by_cases hLen : v1.length = v2.length
  · simp only [hLen, ↓reduceIte]
    exact list_allM_total (fun (p : α × α) => inst.eq p.1 p.2) (fun p => hTot p.1 p.2)
      (List.zip v1.val v2.val)
  · exact ⟨false, by simp [hLen]⟩

private theorem endpoint_eq_iff (a b : Endpoint) :
    Endpoint.Insts.CoreCmpPartialEqEndpoint.eq a b = ok true ↔ a = b := by
  cases a with | mk a1 p1 pr1 po1 =>
  cases b with | mk a2 p2 pr2 po2 =>
  cases pr1 <;> cases pr2 <;>
    simp [Endpoint.Insts.CoreCmpPartialEqEndpoint.eq,
      Protocol.Insts.CoreCmpPartialEqProtocol.eq, Protocol.read_discriminant,
      alloc.string.String.Insts.CoreCmpPartialEqString.eq, bind_tc_ok]
  · by_cases hp : p1 = p2 <;> by_cases hpo : po1 = po2 <;> by_cases ha : a1 = a2 <;>
      simp [hp, hpo, ha, Result.ok.injEq]
  · by_cases hp : p1 = p2 <;> by_cases hpo : po1 = po2 <;> by_cases ha : a1 = a2 <;>
      simp [hp, hpo, ha, Result.ok.injEq]

private theorem endpoint_eq_tot (a b : Endpoint) :
    ∃ r, Endpoint.Insts.CoreCmpPartialEqEndpoint.eq a b = ok r := by
  cases a with | mk a1 p1 pr1 po1 =>
  cases b with | mk a2 p2 pr2 po2 =>
  unfold Endpoint.Insts.CoreCmpPartialEqEndpoint.eq
  cases pr1 <;> cases pr2 <;>
    simp only [Protocol.Insts.CoreCmpPartialEqProtocol.eq, Protocol.read_discriminant,
      alloc.string.String.Insts.CoreCmpPartialEqString.eq, bind_tc_ok] <;>
    (repeat (split <;> try exact ⟨_, rfl⟩))

private theorem ipv4_cidr_eq_iff (a b : Ipv4Cidr) :
    Ipv4Cidr.Insts.CoreCmpPartialEqIpv4Cidr.eq a b = ok true ↔ a = b := by
  cases a; cases b
  unfold Ipv4Cidr.Insts.CoreCmpPartialEqIpv4Cidr.eq
  split <;> simp_all [Result.ok.injEq]

private theorem ipv4_cidr_eq_tot (a b : Ipv4Cidr) :
    ∃ r, Ipv4Cidr.Insts.CoreCmpPartialEqIpv4Cidr.eq a b = ok r := by
  cases a; cases b
  unfold Ipv4Cidr.Insts.CoreCmpPartialEqIpv4Cidr.eq
  split <;> exact ⟨_, rfl⟩

private theorem network_policy_eq_iff (a b : NetworkPolicy) :
    NetworkPolicy.Insts.CoreCmpPartialEqNetworkPolicy.eq a b = ok true ↔ a = b := by
  unfold NetworkPolicy.Insts.CoreCmpPartialEqNetworkPolicy.eq
  cases a <;> cases b <;>
    simp only [NetworkPolicy.read_discriminant]
  · simp
  · simp
  · simp
  · simp
  · simp only [↓reduceIte]
    rw [vec_eq_iff Endpoint.Insts.CoreCmpPartialEqEndpoint endpoint_eq_iff endpoint_eq_tot]
    simp
  · simp
  · simp
  · simp
  · rename_i b1 v1 w1 b2 v2 w2
    simp only [↓reduceIte, core.cmp.impls.PartialEqBool.eq, bind_tc_ok]
    by_cases hb : b1 = b2
    · subst hb
      simp only [decide_true, ↓reduceIte]
      rw [eq_and_then_iff
        (vec_eq_tot Ipv4Cidr.Insts.CoreCmpPartialEqIpv4Cidr ipv4_cidr_eq_tot v1 v2)
        (vec_eq_iff Ipv4Cidr.Insts.CoreCmpPartialEqIpv4Cidr ipv4_cidr_eq_iff ipv4_cidr_eq_tot v1 v2)
        (vec_eq_iff Ipv4Cidr.Insts.CoreCmpPartialEqIpv4Cidr ipv4_cidr_eq_iff ipv4_cidr_eq_tot w1 w2)]
      simp
    · simp [hb]

private theorem network_policy_eq_tot (a b : NetworkPolicy) :
    ∃ r, NetworkPolicy.Insts.CoreCmpPartialEqNetworkPolicy.eq a b = ok r := by
  unfold NetworkPolicy.Insts.CoreCmpPartialEqNetworkPolicy.eq
  cases a <;> cases b <;>
    simp only [NetworkPolicy.read_discriminant]
  · exact ⟨true, rfl⟩
  · exact ⟨false, by simp⟩
  · exact ⟨false, by simp⟩
  · exact ⟨false, by simp⟩
  · simp only [↓reduceIte]
    exact vec_eq_tot Endpoint.Insts.CoreCmpPartialEqEndpoint endpoint_eq_tot _ _
  · exact ⟨false, by simp⟩
  · exact ⟨false, by simp⟩
  · exact ⟨false, by simp⟩
  · rename_i b1 v1 w1 b2 v2 w2
    simp only [↓reduceIte, core.cmp.impls.PartialEqBool.eq, bind_tc_ok]
    by_cases hb : b1 = b2
    · subst hb
      simp only [decide_true, ↓reduceIte]
      exact eq_and_then_tot _ _
        (vec_eq_tot Ipv4Cidr.Insts.CoreCmpPartialEqIpv4Cidr ipv4_cidr_eq_tot v1 v2)
        (vec_eq_tot Ipv4Cidr.Insts.CoreCmpPartialEqIpv4Cidr ipv4_cidr_eq_tot w1 w2)
    · exact ⟨false, by simp [hb]⟩

private theorem vec_clone_eq {T : Type} (inst : core.clone.Clone T) (v : alloc.vec.Vec T)
    (hCl : ∀ x, inst.clone x = ok x) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  unfold alloc.vec.CloneVec.clone
  rcases wp_spec_exists (Slice.clone_spec (s := v.slice) (fun x _ => hCl x)) with
    ⟨s', hs', hEq⟩
  rw [hs', ← hEq, bind_tc_ok]

private theorem store_clone_eq {K V : Type}
    (instK : core.clone.Clone K) (instV : core.clone.Clone V)
    (s : store.Store K V) :
    store.Store.Insts.CoreCloneClone.clone instK instV s = ok s := by
  unfold store.Store.Insts.CoreCloneClone.clone
  have h := vec_clone_eq (BuiltinClone (K × V)) s.entries (fun _ => rfl)
  cases s with
  | mk entries => simp only [h, bind_tc_ok]

private theorem option_clone_eq {T : Type} (inst : core.clone.Clone T) (o : Option T)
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

private theorem command_clone_eq (c : Command) :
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

private theorem effect_id_clone_eq (e : EffectId) :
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

private theorem world_clone_eq (w : World) :
    World.Insts.CoreCloneClone.clone w = ok w := by
  unfold World.Insts.CoreCloneClone.clone
  cases w
  simp [option_clone_eq maintenance.MaintenanceState.Insts.CoreCloneClone _
      maintenance_state_clone_eq,
    store_clone_eq,
    vec_clone_eq EffectId.Insts.CoreCloneClone _ effect_id_clone_eq,
    core.clone.impls.CloneU64.clone, core.clone.impls.CloneBool.clone,
    lift, bind_tc_ok]

private theorem authorized_eq_false (actor : Actor) (owner : ids.TenantId)
    (h1 : actor ≠ Actor.Tenant owner) (h2 : actor ≠ Actor.SystemController) :
    transition.authorized actor owner = ok false := by
  cases actor with
  | Tenant t =>
    have ht : t ≠ owner := fun h => h1 (by rw [h])
    simp [transition.authorized, model.Actor.Insts.CoreCmpPartialEqActor.eq,
      model.Actor.read_discriminant,
      ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
      bind_tc_ok, ht]
  | SystemController => exact absurd rfl h2

private theorem allows_exec_eq_true_iff (rec : SandboxRecord) (sid : ids.SandboxId) (vm : ids.VmId) :
    allows_exec rec sid vm = ok true ↔
      ∃ (ws : ids.FsId) (acc : WorkspaceApiAccess) (slot : ids.NetSlotId) (pol : NetworkPolicy),
        rec.effective = Authority.Running sid rec.generation vm ws acc slot pol := by
  unfold allows_exec
  cases he : rec.effective with
  | Closed => simp [Result.ok.injEq]
  | Paused _ _ => simp [Result.ok.injEq]
  | Running asb gen avm ws acc slot pol =>
    simp only [ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      ids.VmId.Insts.CoreCmpPartialEqVmId.eq, bind_tc_ok]
    by_cases hsb : asb = sid <;> by_cases hgen : gen = rec.generation <;> by_cases hvm : avm = vm <;>
      simp [hsb, hgen, hvm, Result.ok.injEq]
    exact ⟨acc⟩

private theorem allows_exec_tot (rec : SandboxRecord) (sid : ids.SandboxId) (vm : ids.VmId) :
    ∃ b, allows_exec rec sid vm = ok b := by
  unfold allows_exec
  cases rec.effective with
  | Closed => exact ⟨false, rfl⟩
  | Paused _ _ => exact ⟨false, rfl⟩
  | Running asb gen avm ws acc slot pol =>
    simp only [ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      ids.VmId.Insts.CoreCmpPartialEqVmId.eq, bind_tc_ok]
    by_cases hsb : asb = sid
    · by_cases hgen : gen = rec.generation
      · exact ⟨decide (avm = vm), by simp [hsb, hgen]⟩
      · exact ⟨false, by simp [hsb, hgen]⟩
    · exact ⟨false, by simp [hsb]⟩

private theorem allows_network_eq_true_iff (rec : SandboxRecord) (sid : ids.SandboxId)
    (vm : ids.VmId) (slot : ids.NetSlotId) :
    allows_network rec sid vm slot = ok true ↔
      ∃ (ws : ids.FsId) (acc : WorkspaceApiAccess),
        rec.effective = Authority.Running sid rec.generation vm ws acc slot rec.policy := by
  unfold allows_network
  cases he : rec.effective with
  | Closed => simp [Result.ok.injEq]
  | Paused _ _ => simp [Result.ok.injEq]
  | Running asb gen avm ws acc aslot pol =>
    simp only [ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
      ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId.eq, bind_tc_ok]
    by_cases hsb : asb = sid <;> by_cases hgen : gen = rec.generation <;>
      by_cases hvm : avm = vm <;> by_cases hslot : aslot = slot
    · simp only [hsb, hgen, hvm, hslot, decide_true, ↓reduceIte]
      rw [network_policy_eq_iff]
      simp
      exact fun _ => ⟨acc⟩
    · simp [hsb, hgen, hvm, hslot, Result.ok.injEq]
    · simp [hsb, hgen, hvm, hslot, Result.ok.injEq]
    · simp [hsb, hgen, hvm, hslot, Result.ok.injEq]
    · simp [hsb, hgen, hvm, hslot, Result.ok.injEq]
    · simp [hsb, hgen, hvm, hslot, Result.ok.injEq]
    · simp [hsb, hgen, hvm, hslot, Result.ok.injEq]
    · simp [hsb, hgen, hvm, hslot, Result.ok.injEq]
    · simp [hsb, hgen, hvm, hslot, Result.ok.injEq]
    · simp [hsb, hgen, hvm, hslot, Result.ok.injEq]
    · simp [hsb, hgen, hvm, hslot, Result.ok.injEq]
    · simp [hsb, hgen, hvm, hslot, Result.ok.injEq]
    · simp [hsb, hgen, hvm, hslot, Result.ok.injEq]
    · simp [hsb, hgen, hvm, hslot, Result.ok.injEq]
    · simp [hsb, hgen, hvm, hslot, Result.ok.injEq]
    · simp [hsb, hgen, hvm, hslot, Result.ok.injEq]

private theorem allows_network_tot (rec : SandboxRecord) (sid : ids.SandboxId)
    (vm : ids.VmId) (slot : ids.NetSlotId) :
    ∃ b, allows_network rec sid vm slot = ok b := by
  unfold allows_network
  cases rec.effective with
  | Closed => exact ⟨false, rfl⟩
  | Paused _ _ => exact ⟨false, rfl⟩
  | Running asb gen avm ws acc aslot pol =>
    simp only [ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
      ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId.eq, bind_tc_ok]
    by_cases hsb : asb = sid
    · by_cases hgen : gen = rec.generation
      · by_cases hvm : avm = vm
        · by_cases hslot : aslot = slot
          · simp only [hsb, hgen, hvm, hslot, decide_true, ↓reduceIte]
            exact network_policy_eq_tot pol rec.policy
          · exact ⟨false, by simp [hsb, hgen, hvm, hslot]⟩
        · exact ⟨false, by simp [hsb, hgen, hvm]⟩
      · exact ⟨false, by simp [hsb, hgen]⟩
    · exact ⟨false, by simp [hsb]⟩

private theorem authorized_eq_true_iff (actor : Actor) (owner : ids.TenantId) :
    transition.authorized actor owner = ok true ↔
      (actor = Actor.Tenant owner ∨ actor = Actor.SystemController) := by
  unfold transition.authorized
  cases actor with
  | Tenant t =>
    by_cases h : t = owner <;>
      simp [h, model.Actor.Insts.CoreCmpPartialEqActor.eq,
        model.Actor.read_discriminant,
        ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
        bind_tc_ok]
  | SystemController =>
    simp [model.Actor.Insts.CoreCmpPartialEqActor.eq,
      model.Actor.read_discriminant,
      bind_tc_ok]

@[qedup.proof of := HandleExecRejectsForeignTenant]
theorem handle_exec_rejects_foreign_tenant_ok :
    HandleExecRejectsForeignTenant := by
  intro w t sid vm rec hGet hRunning hNonTerm hNe
  unfold handle_exec
  rw [hGet, bind_tc_ok]
  dsimp only
  rw [phase_running_non_term_gate rec hRunning hNonTerm]
  have hUnauth := authorized_eq_false (Actor.Tenant t) rec.owner
    (by simp [hNe]) (by simp)
  rw [hUnauth, bind_tc_ok]
  rfl

@[qedup.proof of := HandleFileReadGuards]
theorem handle_file_read_guards_ok :
    HandleFileReadGuards := by
  intro w actor sid gen rec hGet
  refine ⟨?_, ?_, ?_⟩
  · intro hBad
    exact handle_file_read_rejects_non_running_or_terminal_ok w actor sid gen rec hGet hBad
  · intro hRunning hNonTerm hNeGen
    unfold handle_file_read
    rw [hGet, bind_tc_ok]
    dsimp only
    rw [phase_running_non_term_gate rec hRunning hNonTerm]
    simp [bne_iff_ne, hNeGen]
  · intro hRunning hNonTerm hEqGen hNeOwner hNeSys
    unfold handle_file_read
    rw [hGet, bind_tc_ok]
    dsimp only
    rw [phase_running_non_term_gate rec hRunning hNonTerm]
    simp [hEqGen, authorized_eq_false actor rec.owner hNeOwner hNeSys, bind_tc_ok]

@[qedup.proof of := HandleFileWriteRejectsForeignTenant]
theorem handle_file_write_rejects_foreign_tenant_ok :
    HandleFileWriteRejectsForeignTenant := by
  intro w t sid gen rec hGet hRunning hNonTerm hEqGen hNe
  unfold handle_file_write
  rw [hGet, bind_tc_ok]
  dsimp only
  rw [phase_running_non_term_gate rec hRunning hNonTerm]
  have hUnauth := authorized_eq_false (Actor.Tenant t) rec.owner
    (by simp [hNe]) (by simp)
  simp [hEqGen, hUnauth, bind_tc_ok]

@[qedup.proof of := HandleIngressRejectsForeignTenant]
theorem handle_ingress_rejects_foreign_tenant_ok :
    HandleIngressRejectsForeignTenant := by
  intro w t sid vm slot rec hGet hRunning hNonTerm hNe
  unfold handle_ingress
  rw [hGet, bind_tc_ok]
  dsimp only
  rw [phase_running_non_term_gate rec hRunning hNonTerm]
  have hUnauth := authorized_eq_false (Actor.Tenant t) rec.owner
    (by simp [hNe]) (by simp)
  rw [hUnauth, bind_tc_ok]
  rfl

@[qedup.proof of := HandleExecCapabilityIff]
theorem handle_exec_capability_iff_ok :
    HandleExecCapabilityIff := by
  intro w actor sid vm rec hGet hRunning hNonTerm hAuth
  unfold handle_exec
  rw [hGet, bind_tc_ok]
  dsimp only
  rw [phase_running_non_term_gate rec hRunning hNonTerm]
  have hAuthOk : transition.authorized actor rec.owner = ok true :=
    (authorized_eq_true_iff actor rec.owner).mpr hAuth
  rw [hAuthOk, bind_tc_ok]
  rw [← allows_exec_eq_true_iff]
  rcases allows_exec_tot rec sid vm with ⟨b, hb⟩
  rw [hb, bind_tc_ok]
  cases b
  · simp [Result.ok.injEq]
  · simp [world_clone_eq w, bind_tc_ok]

@[qedup.proof of := HandleIngressCapabilityIff]
theorem handle_ingress_capability_iff_ok :
    HandleIngressCapabilityIff := by
  intro w actor sid vm slot rec hGet hRunning hNonTerm hAuth
  unfold handle_ingress
  rw [hGet, bind_tc_ok]
  dsimp only
  rw [phase_running_non_term_gate rec hRunning hNonTerm]
  have hAuthOk : transition.authorized actor rec.owner = ok true :=
    (authorized_eq_true_iff actor rec.owner).mpr hAuth
  rw [hAuthOk, bind_tc_ok]
  rw [← allows_network_eq_true_iff]
  rcases allows_network_tot rec sid vm slot with ⟨b, hb⟩
  rw [hb, bind_tc_ok]
  cases b
  · simp [Result.ok.injEq]
  · simp [world_clone_eq w, bind_tc_ok]

private theorem allows_file_eq_true_iff (rec : SandboxRecord) (sid : ids.SandboxId) (gen : Std.U64) :
    allows_file rec sid gen = ok true ↔
      ∃ (vm : ids.VmId) (slot : ids.NetSlotId) (pol : NetworkPolicy),
        rec.effective =
          Authority.Running sid gen vm rec.workspace rec.workspace_access slot pol := by
  unfold allows_file
  cases he : rec.effective with
  | Closed => simp [Result.ok.injEq]
  | Paused _ _ => simp [Result.ok.injEq]
  | Running asb agen avm ws acc slot pol =>
    simp only [ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      ids.FsId.Insts.CoreCmpPartialEqFsId.eq,
      WorkspaceApiAccess.Insts.CoreCmpPartialEqWorkspaceApiAccess.eq,
      bind_tc_ok]
    cases acc; cases hwa : rec.workspace_access;
      by_cases hsb : asb = sid <;> by_cases hgen : agen = gen <;>
      by_cases hws : ws = rec.workspace <;>
      simp [hsb, hgen, hws, Result.ok.injEq]

private theorem allows_file_tot (rec : SandboxRecord) (sid : ids.SandboxId) (gen : Std.U64) :
    ∃ b, allows_file rec sid gen = ok b := by
  unfold allows_file
  cases rec.effective with
  | Closed => exact ⟨false, rfl⟩
  | Paused _ _ => exact ⟨false, rfl⟩
  | Running asb agen avm ws acc slot pol =>
    simp only [ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      ids.FsId.Insts.CoreCmpPartialEqFsId.eq,
      WorkspaceApiAccess.Insts.CoreCmpPartialEqWorkspaceApiAccess.eq,
      bind_tc_ok]
    by_cases hsb : asb = sid
    · by_cases hgen : agen = gen
      · by_cases hws : ws = rec.workspace
        · cases acc; cases rec.workspace_access;
            simp [hsb, hgen, hws]
        · exact ⟨false, by simp [hsb, hgen, hws]⟩
      · exact ⟨false, by simp [hsb, hgen]⟩
    · exact ⟨false, by simp [hsb]⟩

@[qedup.proof of := HandleFileReadCapabilityIff]
theorem handle_file_read_capability_iff_ok :
    HandleFileReadCapabilityIff := by
  intro w actor sid gen rec hGet hRunning hNonTerm hEqGen hAuth
  unfold handle_file_read
  rw [hGet, bind_tc_ok]
  dsimp only
  rw [phase_running_non_term_gate rec hRunning hNonTerm]
  have hAuthOk : transition.authorized actor rec.owner = ok true :=
    (authorized_eq_true_iff actor rec.owner).mpr hAuth
  simp only [hEqGen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hAuthOk, bind_tc_ok]
  rw [← allows_file_eq_true_iff]
  rcases allows_file_tot rec sid rec.generation with ⟨b, hb⟩
  rw [hb, bind_tc_ok]
  cases b
  · simp [Result.ok.injEq]
  · simp [world_clone_eq w, bind_tc_ok]

@[qedup.proof of := HandleFileWriteCapabilityIff]
theorem handle_file_write_capability_iff_ok :
    HandleFileWriteCapabilityIff := by
  intro w actor sid gen rec hGet hRunning hNonTerm hEqGen hAuth
  unfold handle_file_write
  rw [hGet, bind_tc_ok]
  dsimp only
  rw [phase_running_non_term_gate rec hRunning hNonTerm]
  have hAuthOk : transition.authorized actor rec.owner = ok true :=
    (authorized_eq_true_iff actor rec.owner).mpr hAuth
  simp only [hEqGen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hAuthOk, bind_tc_ok]
  rw [← allows_file_eq_true_iff]
  rcases allows_file_tot rec sid rec.generation with ⟨b, hb⟩
  rw [hb, bind_tc_ok]
  cases b
  · simp [Result.ok.injEq]
  · simp [world_clone_eq w, bind_tc_ok]

@[qedup.proof of := EgressAdmissionGateIff]
theorem egress_admission_gate_iff_ok :
    EgressAdmissionGateIff := by
  intro w sid vm slot rec hGet
  unfold egress_admission_gate
  rw [hGet, bind_tc_ok]
  dsimp only
  by_cases hBad : rec.phase ≠ Phase.Running ∨ rec.terminal = true
  · rw [phase_ne_running_or_terminal_gate rec hBad]
    constructor
    · intro h; simp [Result.ok.injEq] at h
    · rintro ⟨hp, ht, _⟩
      rcases hBad with hnp | htm
      · exact absurd hp hnp
      · simp [htm] at ht
  · push Not at hBad
    rcases hBad with ⟨hRun, hTerm⟩
    have hTermF : rec.terminal = false := by
      cases h : rec.terminal <;> simp_all
    rw [phase_running_non_term_gate rec hRun hTermF]
    rcases allows_network_tot rec sid vm slot with ⟨b, hb⟩
    rw [hb, bind_tc_ok]
    rw [← allows_network_eq_true_iff]
    cases b
    · simp [hRun, hTermF, hb]
    · simp [hRun, hTermF, hb]

end Proofs.Units.ControllerCore.AccessGate
