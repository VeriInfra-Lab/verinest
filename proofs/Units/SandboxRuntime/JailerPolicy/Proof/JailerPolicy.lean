import Qedup
import Aeneas
import Proofs.Units.SandboxRuntime.JailerPolicy.Contract

namespace Proofs.Units.SandboxRuntime.JailerPolicy

open Aeneas Aeneas.Std Result
open Extracted.SandboxRuntime
open Extracted.SandboxRuntime.linux
open Extracted.SandboxRuntime.linux.jail

private theorem jailer_machine_check_eq
    (vm_uid vm_gid : Std.U32) (vcpu_count : Std.U8) (memory_mib : Std.U32) :
    (if vm_uid = 0#u32 then ok JailerLaunchDecision.RejectRootOrInvalidMachine
     else if vm_gid = 0#u32 then ok JailerLaunchDecision.RejectRootOrInvalidMachine
     else if vcpu_count = 0#u8 then ok JailerLaunchDecision.RejectRootOrInvalidMachine
     else if memory_mib < MIN_VM_MEMORY_MIB then ok JailerLaunchDecision.RejectRootOrInvalidMachine
     else ok JailerLaunchDecision.Admit) =
    ok (if vm_uid.val = 0 ∨ vm_gid.val = 0 ∨ vcpu_count.val = 0 ∨ memory_mib.val < 128
        then JailerLaunchDecision.RejectRootOrInvalidMachine
        else JailerLaunchDecision.Admit) := by
  unfold MIN_VM_MEMORY_MIB
  by_cases h1 : vm_uid = 0#u32
  · simp [h1]
  · have h1v : vm_uid.val ≠ 0 := by scalar_tac
    by_cases h2 : vm_gid = 0#u32
    · simp [h1, h2]
    · have h2v : vm_gid.val ≠ 0 := by scalar_tac
      by_cases h3 : vcpu_count = 0#u8
      · simp [h1, h2, h3]
      · have h3v : vcpu_count.val ≠ 0 := by scalar_tac
        by_cases h4 : memory_mib < 128#u32
        · have h4v : memory_mib.val < 128 := by scalar_tac
          simp [h1, h2, h3, h4, h4v]
        · have h4v : ¬ memory_mib.val < 128 := by scalar_tac
          simp [h1, h2, h3, h4, h1v, h2v, h3v, h4v]

private theorem jailer_slot_and_machine_eq
    (vm_uid vm_gid : Std.U32) (vcpu_count : Std.U8) (memory_mib : Std.U32)
    (has_host_slot : Bool) (slot_position slot_uplink_index : Std.U64) :
    (if has_host_slot then
       if slot_position > MAX_HOST_SLOT_INDEX then ok JailerLaunchDecision.RejectSlotOutOfRange
       else if slot_uplink_index > MAX_HOST_SLOT_INDEX then ok JailerLaunchDecision.RejectSlotOutOfRange
       else
         if vm_uid = 0#u32 then ok JailerLaunchDecision.RejectRootOrInvalidMachine
         else if vm_gid = 0#u32 then ok JailerLaunchDecision.RejectRootOrInvalidMachine
         else if vcpu_count = 0#u8 then ok JailerLaunchDecision.RejectRootOrInvalidMachine
         else if memory_mib < MIN_VM_MEMORY_MIB then ok JailerLaunchDecision.RejectRootOrInvalidMachine
         else ok JailerLaunchDecision.Admit
     else
       if vm_uid = 0#u32 then ok JailerLaunchDecision.RejectRootOrInvalidMachine
       else if vm_gid = 0#u32 then ok JailerLaunchDecision.RejectRootOrInvalidMachine
       else if vcpu_count = 0#u8 then ok JailerLaunchDecision.RejectRootOrInvalidMachine
       else if memory_mib < MIN_VM_MEMORY_MIB then ok JailerLaunchDecision.RejectRootOrInvalidMachine
       else ok JailerLaunchDecision.Admit) =
    ok (if has_host_slot = true ∧ (1048575 < slot_position.val ∨ 1048575 < slot_uplink_index.val)
        then JailerLaunchDecision.RejectSlotOutOfRange
        else if vm_uid.val = 0 ∨ vm_gid.val = 0 ∨ vcpu_count.val = 0 ∨ memory_mib.val < 128
        then JailerLaunchDecision.RejectRootOrInvalidMachine
        else JailerLaunchDecision.Admit) := by
  have hm := jailer_machine_check_eq vm_uid vm_gid vcpu_count memory_mib
  unfold MAX_HOST_SLOT_INDEX
  cases has_host_slot
  · simpa using hm
  · by_cases hsp : slot_position > 1048575#u64
    · have hspv : 1048575 < slot_position.val := by scalar_tac
      simp [hsp, hspv]
    · have hspv : ¬ 1048575 < slot_position.val := by scalar_tac
      by_cases hsu : slot_uplink_index > 1048575#u64
      · have hsuv : 1048575 < slot_uplink_index.val := by scalar_tac
        simp [hsp, hsu, hsuv]
      · have hsuv : ¬ 1048575 < slot_uplink_index.val := by scalar_tac
        simp only [↓reduceIte, hsp, hsu, hspv, hsuv, or_self, and_false]
        exact hm

private theorem decide_jailer_launch_limits_eq
    (vm_uid vm_gid : Std.U32) (vcpu_count : Std.U8) (memory_mib : Std.U32)
    (has_host_slot : Bool) (slot_position slot_uplink_index : Std.U64)
    (has_wc wc_legacy : Bool) :
    decide_jailer_launch_limits vm_uid vm_gid vcpu_count memory_mib
      has_host_slot slot_position slot_uplink_index has_wc wc_legacy =
    ok (if has_wc = true ∧ wc_legacy = false
        then JailerLaunchDecision.RejectWorkcheckpointLegacyMmio
        else if has_host_slot = true ∧ (1048575 < slot_position.val ∨ 1048575 < slot_uplink_index.val)
        then JailerLaunchDecision.RejectSlotOutOfRange
        else if vm_uid.val = 0 ∨ vm_gid.val = 0 ∨ vcpu_count.val = 0 ∨ memory_mib.val < 128
        then JailerLaunchDecision.RejectRootOrInvalidMachine
        else JailerLaunchDecision.Admit) := by
  unfold decide_jailer_launch_limits
  have hsm := jailer_slot_and_machine_eq vm_uid vm_gid vcpu_count memory_mib
    has_host_slot slot_position slot_uplink_index
  cases has_wc <;> cases wc_legacy
  · simpa using hsm
  · simpa using hsm
  · simp
  · simpa using hsm

@[qedup.proof of := DecideJailerLaunchLimitsExhaustive]
theorem decide_jailer_launch_limits_exhaustive_ok : DecideJailerLaunchLimitsExhaustive := by
  intro vm_uid vm_gid vcpu_count memory_mib has_host_slot slot_position slot_uplink_index
    has_wc wc_legacy
  rw [decide_jailer_launch_limits_eq]
  dsimp only
  by_cases hwc : has_wc = true ∧ wc_legacy = false
  · simp [hwc]
  · by_cases hsl : has_host_slot = true ∧
        (1048575 < slot_position.val ∨ 1048575 < slot_uplink_index.val)
    · simp [hwc, hsl]
    · by_cases hmc : vm_uid.val = 0 ∨ vm_gid.val = 0 ∨ vcpu_count.val = 0 ∨ memory_mib.val < 128
      · simp [hwc, hsl, hmc]
      · simp [hwc, hsl, hmc]

@[qedup.proof of := DecideJailerLaunchForbidsRootUidOrGid]
theorem decide_jailer_launch_forbids_root_uid_or_gid_ok :
    DecideJailerLaunchForbidsRootUidOrGid := by
  intro vm_uid vm_gid vcpu_count memory_mib has_host_slot slot_position slot_uplink_index
    has_wc wc_legacy hroot hadmit
  have hexh := (decide_jailer_launch_limits_exhaustive_ok vm_uid vm_gid vcpu_count memory_mib
    has_host_slot slot_position slot_uplink_index has_wc wc_legacy).2.2.2
  have hnot_mc := (hexh.mp hadmit).2.2
  apply hnot_mc
  rcases hroot with rfl | rfl
  · left; rfl
  · right; left; rfl

private theorem is_ascii_hex_byte_spec (b : Std.U8) :
    Aeneas.Std.WP.spec (is_ascii_hex_byte b) (fun res => res = true ↔ isAsciiHexByteSpec b) := by
  unfold is_ascii_hex_byte isAsciiHexByteSpec
  split_ifs <;> simp only [Aeneas.Std.WP.spec_ok, true_iff] <;> scalar_tac

private theorem all_ascii_hex_bytes_loop_spec (bytes : Slice Std.U8) :
    Aeneas.Std.WP.spec
      (all_ascii_hex_bytes_loop bytes 0#usize true)
      (fun res => res = true ↔ ∀ i : Nat, i < bytes.length → isAsciiHexByteSpec bytes[i]!) := by
  unfold all_ascii_hex_bytes_loop
  apply Aeneas.Std.loop.spec_decr_nat
    (measure := fun (s : Std.Usize × Bool) => bytes.length - s.1.val)
    (inv := fun (s : Std.Usize × Bool) =>
      s.1.val ≤ bytes.length ∧
      (s.2 = true ↔ ∀ k : Nat, k < s.1.val → isAsciiHexByteSpec bytes[k]!))
    (post := fun res => res = true ↔ ∀ i : Nat, i < bytes.length → isAsciiHexByteSpec bytes[i]!)
  · intro ⟨idx, ok1⟩ ⟨hidx_le, hinv⟩
    unfold all_ascii_hex_bytes_loop.body
    by_cases hlt : idx < Slice.len bytes
    · have hlt_nat : idx.val < bytes.length := by scalar_tac
      cases ok1
      · simp only [hlt, ↓reduceIte, Bool.false_eq_true, Aeneas.Std.WP.spec_ok, false_iff]
        intro hall
        have : false = true := hinv.mpr (fun k hk => hall k (by omega))
        cases this
      · simp only [hlt, ↓reduceIte]
        obtain ⟨byte, hbyte_eq, hbyte_val⟩ :=
          Aeneas.Std.WP.spec_imp_exists (Slice.index_usize_spec bytes idx hlt_nat)
        rw [hbyte_eq, bind_tc_ok]
        subst hbyte_val
        obtain ⟨b, hb_eq, hb_iff⟩ :=
          Aeneas.Std.WP.spec_imp_exists (is_ascii_hex_byte_spec bytes.val[idx.val])
        rw [hb_eq, bind_tc_ok]
        have hok2 : (if b then (ok true : Result Bool) else ok false) = ok b := by
          cases b <;> rfl
        rw [hok2, bind_tc_ok]
        obtain ⟨next, hnext, hnext_val⟩ :=
          Aeneas.Std.WP.spec_imp_exists
            (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
        rw [hnext, bind_tc_ok]
        simp only [Aeneas.Std.WP.spec_ok]
        have hget : bytes[idx.val]! = bytes.val[idx.val] := by
          simp [Slice.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt_nat]
        refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac⟩
        constructor
        · intro hb k hk
          by_cases hkeq : k = idx.val
          · subst hkeq
            rw [hget]
            exact hb_iff.mp hb
          · exact hinv.mp rfl k (by scalar_tac)
        · intro hall
          apply hb_iff.mpr
          rw [← hget]
          exact hall idx.val (by scalar_tac)
    · have heq : idx.val = bytes.length := by scalar_tac
      simp only [hlt, ↓reduceIte, Aeneas.Std.WP.spec_ok]
      simpa [heq] using hinv
  · exact ⟨by scalar_tac, by simp⟩

@[qedup.proof of := DecideMmdsAuthConfigNetworkedRequiresSha512]
theorem decide_mmds_auth_config_networked_requires_sha512_ok :
    DecideMmdsAuthConfigNetworkedRequiresSha512 := by
  intro netns_under_run_netns has_token_hash token_hash_bytes
  unfold decide_mmds_auth_config
  cases netns_under_run_netns
  · simp
  · cases has_token_hash
    · simp
    · by_cases hlen : token_hash_bytes.length = 128
      · have hlen_u : Slice.len token_hash_bytes = 128#usize := by
          apply UScalar.eq_of_val_eq
          simpa using hlen
        simp only [↓reduceIte, hlen_u, bne_self_eq_false, Bool.false_eq_true, true_and, hlen]
        unfold all_ascii_hex_bytes
        obtain ⟨res, hres_eq, hres_iff⟩ :=
          Aeneas.Std.WP.spec_imp_exists (all_ascii_hex_bytes_loop_spec token_hash_bytes)
        rw [hres_eq, bind_tc_ok]
        rw [hlen] at hres_iff
        cases res
        · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, reduceCtorEq, false_iff,
            true_iff, true_and, and_self, iff_self]
          intro hall
          have hfalse := hres_iff.mpr hall
          cases hfalse
        · simp only [↓reduceIte, ok.injEq, reduceCtorEq, true_iff, false_iff, true_and,
            and_self, iff_self, not_not]
          exact hres_iff.mp rfl
      · have hlen_ne : (Slice.len token_hash_bytes != 128#usize) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro heq
          apply hlen
          have hv : (Slice.len token_hash_bytes).val = (128#usize).val :=
            congrArg UScalar.val heq
          simpa using hv
        simp [hlen_ne, hlen]

@[qedup.proof of := DecideMmdsAuthConfigUnnetworkedForbidsOrphanHash]
theorem decide_mmds_auth_config_unnetworked_forbids_orphan_hash_ok :
    DecideMmdsAuthConfigUnnetworkedForbidsOrphanHash := by
  intro netns_under_run_netns has_token_hash token_hash_bytes
  unfold decide_mmds_auth_config
  cases has_token_hash <;> simp

private theorem u32_and_63_val (mode : Std.U32) :
    (mode &&& 63#u32).val = mode.val &&& 0o077 := by
  have h : (mode &&& 63#u32).val = mode.val &&& (63#u32).val := UScalar.val_and mode 63#u32
  rw [h]
  rfl

@[qedup.proof of := AcceptsJailWitnessForbidsRootOrGroupWorldBits]
theorem accepts_jail_witness_forbids_root_or_group_world_bits_ok :
    AcceptsJailWitnessForbidsRootOrGroupWorldBits := by
  intro version resource_id_matches vm_uid vm_gid parent_matches jail_matches owner_matches mode hbad
  unfold accepts_jail_witness_record
  rcases hbad with rfl | rfl | hmode
  · by_cases hv : version = 1#u32 <;>
      cases resource_id_matches <;>
      simp [hv]
  · by_cases hv : version = 1#u32 <;>
      cases resource_id_matches <;>
      by_cases hu : vm_uid = 0#u32 <;>
      simp [hv, hu]
  · have hne : (mode &&& 63#u32) ≠ 0#u32 := by
      intro heq
      apply hmode
      rw [← u32_and_63_val mode, heq]
      rfl
    by_cases hv : version = 1#u32 <;>
      cases resource_id_matches <;>
      by_cases hu : vm_uid = 0#u32 <;>
      by_cases hg : vm_gid = 0#u32 <;>
      cases parent_matches <;>
      cases jail_matches <;>
      cases owner_matches <;>
      simp [hv, hu, hg, hne, lift]

@[qedup.proof of := AcceptsJailWitnessRecordIff]
theorem accepts_jail_witness_record_iff_ok : AcceptsJailWitnessRecordIff := by
  intro version resource_id_matches vm_uid vm_gid parent_matches jail_matches owner_matches mode
  unfold accepts_jail_witness_record
  have hmode_iff : (mode &&& 63#u32 = 0#u32) ↔ (mode.val &&& 0o077 = 0) := by
    constructor
    · intro heq
      rw [← u32_and_63_val mode, heq]
      rfl
    · intro heq
      apply UScalar.eq_of_val_eq
      rw [u32_and_63_val mode]
      exact heq
  by_cases hv : version = 1#u32
  · cases resource_id_matches
    · simp [hv]
    · by_cases hu : vm_uid = 0#u32
      · simp [hv, hu]
      · have huv : vm_uid.val ≠ 0 := by scalar_tac
        have hu_bne : (vm_uid != 0#u32) = true := by simp [hu]
        by_cases hg : vm_gid = 0#u32
        · simp [hv, hu, hg]
        · have hgv : vm_gid.val ≠ 0 := by scalar_tac
          have hg_bne : (vm_gid != 0#u32) = true := by simp [hg]
          cases parent_matches
          · simp [hv, hu, hg]
          · cases jail_matches
            · simp [hv, hu, hg]
            · cases owner_matches
              · simp [hv, hu, hg]
              · simp only [hv, hu_bne, hg_bne, ↓reduceIte, true_and, lift, bind_tc_ok,
                  ok.injEq, decide_eq_true_eq]
                exact ⟨fun h => ⟨rfl, huv, hgv, hmode_iff.mp h⟩,
                  fun h => hmode_iff.mpr h.2.2.2⟩
  · have hvv : version.val ≠ 1 := by scalar_tac
    simp [hv, hvv]

end Proofs.Units.SandboxRuntime.JailerPolicy
