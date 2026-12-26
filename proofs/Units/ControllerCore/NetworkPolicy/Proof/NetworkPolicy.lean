import Qedup
import Aeneas
import Proofs.Units.ControllerCore.NetworkPolicy.Contract

namespace Proofs.Units.ControllerCore.NetworkPolicy

open Aeneas Aeneas.Std Result
open Extracted.SandboxControllerCore
open Extracted.SandboxControllerCore.model
open Extracted.SandboxControllerCore.network

private theorem ipv4_mask_u32 (p : Std.U8) (hp : p.val ≤ 32) :
    ∃ (mask : Std.U32),
      (if p = 0#u8 then ok 0#u32
       else do
         let i ← 32#u8 - p
         core.num.U32.MAX <<< i) = ok mask ∧
      mask.val = ipv4Mask p.val := by
  by_cases hp0 : p = 0#u8
  · subst hp0
    exact ⟨0#u32, by simp, by simp [ipv4Mask]⟩
  · have hp0_val : p.val ≠ 0 := by
      intro h
      apply hp0
      scalar_tac
    simp only [hp0, ↓reduceIte]
    have hsub_ok : ∃ i : Std.U8, 32#u8 - p = ok i ∧ i.val = 32 - p.val := by
      obtain ⟨i, hi, hiv⟩ := Aeneas.Std.WP.spec_imp_exists
        (U8.sub_spec (x := 32#u8) (y := p) (by scalar_tac))
      exact ⟨i, hi, by scalar_tac⟩
    obtain ⟨i, hi_eq, hi_val⟩ := hsub_ok
    rw [hi_eq, bind_tc_ok]
    have hi_lt : i.val < 32 := by omega
    let m : Std.U32 := ⟨core.num.U32.MAX.bv.shiftLeft i.val⟩
    refine ⟨m, ?_, ?_⟩
    · change UScalar.shiftLeft core.num.U32.MAX i.val = ok m
      unfold UScalar.shiftLeft
      simp only [UScalarTy.numBits, hi_lt, ↓reduceIte]
      rfl
    · simp only [ipv4Mask, hp0_val, ↓reduceIte]
      have hmax : core.num.U32.MAX.bv.toNat = 0xffffffff := by decide
      change (core.num.U32.MAX.bv.shiftLeft i.val).toNat = (0xffffffff <<< (32 - p.val)) % 2 ^ 32
      rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, hi_val, hmax]

private theorem u32_and_val (a b : Std.U32) : (a &&& b).val = a.val &&& b.val := by
  exact UScalar.val_and a b

private theorem ipv4_cidr_contains_eq_iff (cidr : Ipv4Cidr) (addr : Std.U32) :
    ∃ b : Bool, cidr.contains addr = ok b ∧
      (b = true ↔
        cidr.prefix_length.val ≤ 32 ∧
        (cidr.network.val &&& ipv4Mask cidr.prefix_length.val) = cidr.network.val ∧
        (addr.val &&& ipv4Mask cidr.prefix_length.val) = cidr.network.val) := by
  unfold model.Ipv4Cidr.contains
  by_cases hp0 : cidr.prefix_length = 0#u8
  · simp only [hp0, ↓reduceIte, lift, bind_tc_ok]
    by_cases hn : cidr.network &&& 0#u32 = cidr.network
    · refine ⟨decide (addr &&& 0#u32 = cidr.network), by simp only [hn, ↓reduceIte], ?_⟩
      have hnv : cidr.network.val = 0 := by
        have h := congrArg UScalar.val hn
        rw [u32_and_val, show (0#u32).val = 0 from rfl, Nat.and_zero] at h
        exact h.symm
      simp only [decide_eq_true_eq, show (0#u8).val = 0 from rfl, hnv]
      constructor
      · intro _
        exact ⟨by scalar_tac, rfl, by rw [show ipv4Mask 0 = 0 from rfl, Nat.and_zero]⟩
      · intro _
        apply UScalar.eq_of_val_eq
        rw [u32_and_val, show (0#u32).val = 0 from rfl, Nat.and_zero, hnv]
    · refine ⟨false, by simp only [hn, ↓reduceIte], ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro _ hnv _
      apply hn
      apply UScalar.eq_of_val_eq
      rw [u32_and_val, show (0#u32).val = 0 from rfl]
      rw [show (0#u8).val = 0 from rfl, show ipv4Mask 0 = 0 from rfl] at hnv
      exact hnv
  · simp only [hp0, ↓reduceIte]
    by_cases hple : cidr.prefix_length <= 32#u8
    · have hple_val : cidr.prefix_length.val ≤ 32 := by scalar_tac
      simp only [hple, ↓reduceIte]
      have ⟨mask, hmask_eq, hmask_val⟩ := ipv4_mask_u32 cidr.prefix_length hple_val
      simp only [hp0, ↓reduceIte] at hmask_eq
      obtain ⟨i, hi_eq, _⟩ := Aeneas.Std.WP.spec_imp_exists
        (U8.sub_spec (x := 32#u8) (y := cidr.prefix_length) (by scalar_tac))
      rw [hi_eq, bind_tc_ok] at hmask_eq ⊢
      rw [hmask_eq, bind_tc_ok]
      simp only [lift, bind_tc_ok]
      by_cases hn : cidr.network &&& mask = cidr.network
      · refine ⟨decide (addr &&& mask = cidr.network), by simp only [hn, ↓reduceIte], ?_⟩
        have hnv : cidr.network.val &&& ipv4Mask cidr.prefix_length.val = cidr.network.val := by
          simpa [u32_and_val, hmask_val] using congrArg UScalar.val hn
        simp only [decide_eq_true_eq, hple_val, hnv, true_and]
        constructor
        · intro heq
          simpa [u32_and_val, hmask_val] using congrArg UScalar.val heq
        · intro hav
          exact UScalar.eq_of_val_eq (by simpa [u32_and_val, hmask_val] using hav)
      · refine ⟨false, by simp only [hn, ↓reduceIte], ?_⟩
        simp only [Bool.false_eq_true, false_iff, not_and]
        intro _ hnv _
        apply hn
        exact UScalar.eq_of_val_eq (by simpa [u32_and_val, hmask_val] using hnv)
    · simp only [hple, ↓reduceIte]
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro hle
      exact absurd (show cidr.prefix_length <= 32#u8 by scalar_tac) hple

@[qedup.proof of := Ipv4CidrContainsInvalidPrefixFalse]
theorem ipv4_cidr_contains_invalid_prefix_false_ok :
    Ipv4CidrContainsInvalidPrefixFalse := by
  intro cidr addr hgt
  obtain ⟨b, hb, hiff⟩ := ipv4_cidr_contains_eq_iff cidr addr
  rw [hb]
  cases b
  · rfl
  · have ⟨hle, _, _⟩ := hiff.mp rfl
    omega

@[qedup.proof of := Ipv4CidrContainsUncanonicalNetworkFalse]
theorem ipv4_cidr_contains_uncanonical_network_false_ok :
    Ipv4CidrContainsUncanonicalNetworkFalse := by
  intro cidr addr _ hne
  obtain ⟨b, hb, hiff⟩ := ipv4_cidr_contains_eq_iff cidr addr
  rw [hb]
  cases b
  · rfl
  · have ⟨_, hcanon, _⟩ := hiff.mp rfl
    exact absurd hcanon hne

@[qedup.proof of := Ipv4CidrZeroPrefixMatchesAll]
theorem ipv4_cidr_zero_prefix_matches_all_ok :
    Ipv4CidrZeroPrefixMatchesAll := by
  intro addr
  obtain ⟨b, hb, hiff⟩ :=
    ipv4_cidr_contains_eq_iff { network := 0#u32, prefix_length := 0#u8 } addr
  rw [hb]
  have ht : b = true := hiff.mpr (by simp [ipv4Mask])
  rw [ht]

@[qedup.proof of := CanonicalizeIpv4CidrSound]
theorem canonicalize_ipv4_cidr_sound_ok :
    CanonicalizeIpv4CidrSound := by
  intro addr p c
  unfold canonicalize_ipv4_cidr
  by_cases hgt : p > 32#u8
  · simp only [hgt, ↓reduceIte]
    constructor
    · intro h; simp at h
    · intro ⟨hle, _, _, _⟩
      have : p.val > 32 := by scalar_tac
      omega
  · have hple : p.val ≤ 32 := by scalar_tac
    simp only [hgt, ↓reduceIte]
    obtain ⟨mask, hmask_eq, hmask_val⟩ := ipv4_mask_u32 p hple
    rw [hmask_eq, bind_tc_ok]
    simp only [lift, bind_tc_ok]
    constructor
    · intro h
      have hc : { network := addr &&& mask, prefix_length := p } = c := by
        simpa using h
      subst hc
      have hnet : (addr &&& mask).val = addr.val &&& ipv4Mask p.val := by
        rw [u32_and_val, hmask_val]
      refine ⟨hple, rfl, hnet, ?_⟩
      obtain ⟨b, hb, hiff⟩ :=
        ipv4_cidr_contains_eq_iff { network := addr &&& mask, prefix_length := p } addr
      rw [hb]
      have ht : b = true := hiff.mpr ⟨hple, by
        rw [hnet, Nat.and_assoc, Nat.and_self], hnet.symm⟩
      rw [ht]
    · intro ⟨_, hcp, hcn, _⟩
      have hnet_eq : addr &&& mask = c.network := by
        apply UScalar.eq_of_val_eq
        rw [u32_and_val, hmask_val, hcn]
      have hc_eq : ({ network := addr &&& mask, prefix_length := p } : Ipv4Cidr) = c := by
        cases c
        simp_all
      simp [hc_eq]

private theorem ipv4_list_contains_loop_spec (ranges : Slice Ipv4Cidr) (addr : Std.U32)
    (cursor : Std.Usize) (hcur : cursor.val ≤ ranges.val.length) :
    Aeneas.Std.WP.spec
      (ipv4_list_contains_loop ranges addr cursor)
      (fun b => b = true ↔ ∃ (i : Nat) (hi : i < ranges.val.length),
        cursor.val ≤ i ∧ ranges.val[i].contains addr = ok true) := by
  unfold ipv4_list_contains_loop
  apply Aeneas.Std.loop.spec_decr_nat
    (measure := fun idx => ranges.val.length - idx.val)
    (inv := fun idx =>
      cursor.val ≤ idx.val ∧
      idx.val ≤ ranges.val.length ∧
      ∀ (j : Nat) (hj : j < ranges.val.length),
        cursor.val ≤ j → j < idx.val → ranges.val[j].contains addr ≠ ok true)
    (post := fun b => b = true ↔ ∃ (i : Nat) (hi : i < ranges.val.length),
      cursor.val ≤ i ∧ ranges.val[i].contains addr = ok true)
  · intro idx ⟨hlo, hhi, hinv⟩
    unfold ipv4_list_contains_loop.body
    by_cases hlt : idx < Slice.len ranges
    · have hidx_lt : idx.val < ranges.val.length := by
        have := congrArg UScalar.val (rfl : Slice.len ranges = Slice.len ranges)
        scalar_tac
      have hbound : idx.val < ranges.length := by simpa [Slice.length] using hidx_lt
      simp only [hlt, ↓reduceIte]
      obtain ⟨ic, hic_eq, hic_val⟩ :=
        Aeneas.Std.WP.spec_imp_exists (Slice.index_usize_spec ranges idx hbound)
      rw [hic_eq, bind_tc_ok]
      subst hic_val
      obtain ⟨res, hres, _⟩ := ipv4_cidr_contains_eq_iff ranges.val[idx.val] addr
      rw [hres, bind_tc_ok]
      cases res
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨next, hnext, hnext_val⟩ :=
          Aeneas.Std.WP.spec_imp_exists
            (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
        rw [hnext, bind_tc_ok]
        simp only [Aeneas.Std.WP.spec_ok]
        refine ⟨⟨by scalar_tac, by scalar_tac, ?_⟩, by scalar_tac⟩
        intro j hj hcj hjlt
        by_cases hjeq : j = idx.val
        · subst hjeq
          rw [hres]
          simp
        · exact hinv j hj hcj (by scalar_tac)
      · simp only [↓reduceIte, Aeneas.Std.WP.spec_ok, true_iff]
        exact ⟨idx.val, hidx_lt, hlo, hres⟩
    · simp only [hlt, ↓reduceIte, Aeneas.Std.WP.spec_ok]
      constructor
      · intro h; cases h
      · rintro ⟨i, hi, hci, htrue⟩
        have hidx_eq : idx.val = ranges.val.length := by scalar_tac
        exact False.elim (hinv i hi hci (by omega) htrue)
  · exact ⟨le_refl _, hcur, fun j _ hcj hjlt => by omega⟩

private theorem ipv4_list_contains_spec (ranges : Slice Ipv4Cidr) (addr : Std.U32) :
    ∃ b : Bool, ipv4_list_contains ranges addr = ok b ∧
      (b = true ↔ cidrListMatches ranges.val addr) := by
  have hspec := ipv4_list_contains_loop_spec ranges addr 0#usize (by scalar_tac)
  obtain ⟨b, hb, hiff⟩ := Aeneas.Std.WP.spec_imp_exists hspec
  refine ⟨b, hb, ?_⟩
  rw [hiff]
  constructor
  · rintro ⟨i, hi, _, hmatch⟩
    exact ⟨ranges.val[i], List.getElem_mem hi, hmatch⟩
  · rintro ⟨c, hmem, hmatch⟩
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨i, hi, by scalar_tac, by simpa [hget] using hmatch⟩

private theorem ipv4_list_contains_of_mem (ranges : Slice Ipv4Cidr) (addr : Std.U32)
    (c : Ipv4Cidr) (hmem : c ∈ ranges.val) (hmatch : c.contains addr = ok true) :
    ipv4_list_contains ranges addr = ok true := by
  obtain ⟨b, hb, hiff⟩ := ipv4_list_contains_spec ranges addr
  rw [hb]
  have ht : b = true := hiff.mpr ⟨c, hmem, hmatch⟩
  rw [ht]

private theorem testBit_ipv4Mask (p i : Nat) (hp0 : p ≠ 0) :
    (ipv4Mask p).testBit i = decide (32 - p ≤ i ∧ i < 32) := by
  simp only [ipv4Mask, hp0, ↓reduceIte]
  rw [Nat.testBit_mod_two_pow]
  rw [Nat.testBit_shiftLeft]
  by_cases hi32 : i < 32
  · simp only [hi32, decide_true, Bool.true_and, and_true]
    by_cases hge : 32 - p ≤ i
    · have hsub_lt : i - (32 - p) < 32 := by omega
      simp only [hge, decide_true, Bool.true_and]
      have hff : (0xffffffff : Nat) = 2 ^ 32 - 1 := by decide
      rw [hff, Nat.testBit_two_pow_sub_one]
      simp [hsub_lt]
    · simp [hge]
  · simp [hi32]

private theorem cidr_contains_of_range (net : Std.U32) (p : Std.U8) (addr : Std.U32)
    (hp0 : p.val ≠ 0)
    (hp32 : p.val ≤ 32)
    (hcanon : (net.val &&& ipv4Mask p.val) = net.val)
    (hlo : net.val ≤ addr.val)
    (hhi : addr.val < net.val + 2 ^ (32 - p.val)) :
    Ipv4Cidr.contains { network := net, prefix_length := p } addr = ok true := by
  obtain ⟨b, hb, hiff⟩ :=
    ipv4_cidr_contains_eq_iff { network := net, prefix_length := p } addr
  rw [hb]
  have ht : b = true := hiff.mpr ⟨hp32, hcanon, ?_⟩
  · rw [ht]
  · set k := 32 - p.val
    have hnet_div : net.val / 2 ^ k * 2 ^ k = net.val := by
      have hmod : net.val % 2 ^ k = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
        by_cases hik : i < k
        · simp only [hik, decide_true, Bool.true_and]
          have hbit := congrArg (fun x => Nat.testBit x i) hcanon
          rw [Nat.testBit_and, testBit_ipv4Mask p.val i hp0] at hbit
          have hnot : ¬(32 - p.val ≤ i ∧ i < 32) := by omega
          rw [decide_eq_false hnot, Bool.and_false] at hbit
          exact hbit.symm
        · simp [hik]
      have hdm := Nat.div_add_mod net.val (2 ^ k)
      rw [Nat.mul_comm, hmod, Nat.add_zero] at hdm
      exact hdm
    have haddr_div : addr.val / 2 ^ k = net.val / 2 ^ k := by
      have hle' : net.val / 2 ^ k * 2 ^ k ≤ addr.val := by
        rw [hnet_div]; exact hlo
      have hlt' : addr.val < (net.val / 2 ^ k + 1) * 2 ^ k := by
        rw [Nat.add_mul, Nat.one_mul, hnet_div]; exact hhi
      exact Nat.div_eq_of_lt_le hle' hlt'
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, testBit_ipv4Mask p.val i hp0]
    by_cases hmid : 32 - p.val ≤ i ∧ i < 32
    · rw [decide_eq_true hmid, Bool.and_true]
      have h1 : addr.val.testBit i = (addr.val / 2 ^ k).testBit (i - k) := by
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
          show k + (i - k) = i by omega]
      have h2 : net.val.testBit i = (net.val / 2 ^ k).testBit (i - k) := by
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
          show k + (i - k) = i by omega]
      rw [h1, h2, haddr_div]
    · rw [decide_eq_false hmid, Bool.and_false]
      have hbit := congrArg (fun x => Nat.testBit x i) hcanon
      rw [Nat.testBit_and, testBit_ipv4Mask p.val i hp0,
        decide_eq_false hmid, Bool.and_false] at hbit
      exact hbit

private theorem platform_deny_mem_of_range (addr : Std.U32)
    (net : Std.U32) (p : Std.U8) (hi : Nat)
    (hmem : ({ network := net, prefix_length := p } : Ipv4Cidr) ∈ PLATFORM_DENY_IPV4.val)
    (hp0 : p.val ≠ 0) (hp32 : p.val ≤ 32)
    (hcanon : (net.val &&& ipv4Mask p.val) = net.val)
    (hhi_eq : net.val + 2 ^ (32 - p.val) = hi)
    (hlo : net.val ≤ addr.val)
    (hhi : addr.val < hi) :
    platform_protected_ipv4 addr = ok true := by
  unfold platform_protected_ipv4
  exact ipv4_list_contains_of_mem PLATFORM_DENY_IPV4 addr
    { network := net, prefix_length := p } hmem
    (cidr_contains_of_range net p addr hp0 hp32 hcanon hlo (hhi_eq ▸ hhi))

@[qedup.proof of := PlatformProtectedBlocksPrivateAndSiblingRanges]
theorem platform_protected_blocks_private_and_sibling_ranges_ok :
    PlatformProtectedBlocksPrivateAndSiblingRanges := by
  intro addr hrange
  rcases hrange with h | h | h | h | h | h | h | h | h | h
  · exact platform_deny_mem_of_range addr 0#u32 8#u8 0x01000000
      (by rw [PLATFORM_DENY_IPV4]; simp)
      (by decide) (by decide) (by decide) (by decide) (by scalar_tac) (by scalar_tac)
  · exact platform_deny_mem_of_range addr 167772160#u32 8#u8 0x0b000000
      (by rw [PLATFORM_DENY_IPV4]; simp)
      (by decide) (by decide) (by decide) (by decide) (by scalar_tac) (by scalar_tac)
  · exact platform_deny_mem_of_range addr 1681915904#u32 10#u8 0x64800000
      (by rw [PLATFORM_DENY_IPV4]; simp)
      (by decide) (by decide) (by decide) (by decide) (by scalar_tac) (by scalar_tac)
  · exact platform_deny_mem_of_range addr 2130706432#u32 8#u8 0x80000000
      (by rw [PLATFORM_DENY_IPV4]; simp)
      (by decide) (by decide) (by decide) (by decide) (by scalar_tac) (by scalar_tac)
  · exact platform_deny_mem_of_range addr 2851995648#u32 16#u8 0xa9ff0000
      (by rw [PLATFORM_DENY_IPV4]; simp)
      (by decide) (by decide) (by decide) (by decide) (by scalar_tac) (by scalar_tac)
  · exact platform_deny_mem_of_range addr 2886729728#u32 12#u8 0xac200000
      (by rw [PLATFORM_DENY_IPV4]; simp)
      (by decide) (by decide) (by decide) (by decide) (by scalar_tac) (by scalar_tac)
  · exact platform_deny_mem_of_range addr 3227017984#u32 24#u8 0xc0586400
      (by rw [PLATFORM_DENY_IPV4]; simp)
      (by decide) (by decide) (by decide) (by decide) (by scalar_tac) (by scalar_tac)
  · exact platform_deny_mem_of_range addr 3232235520#u32 16#u8 0xc0a90000
      (by rw [PLATFORM_DENY_IPV4]; simp)
      (by decide) (by decide) (by decide) (by decide) (by scalar_tac) (by scalar_tac)
  · exact platform_deny_mem_of_range addr 3758096384#u32 4#u8 0xf0000000
      (by rw [PLATFORM_DENY_IPV4]; simp)
      (by decide) (by decide) (by decide) (by decide) (by scalar_tac) (by scalar_tac)
  · exact platform_deny_mem_of_range addr 4026531840#u32 4#u8 0x100000000
      (by rw [PLATFORM_DENY_IPV4]; simp)
      (by decide) (by decide) (by decide) (by decide) (by scalar_tac) (by scalar_tac)

@[qedup.proof of := PlatformProtectedBlocksCloudImds]
theorem platform_protected_blocks_cloud_imds_ok :
    PlatformProtectedBlocksCloudImds := by
  intro addr hlo hhi
  exact platform_protected_blocks_private_and_sibling_ranges_ok addr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hlo, hhi⟩)))))

@[qedup.proof of := DecideIpv4EgressPlatformUnbypassable]
theorem decide_ipv4_egress_platform_unbypassable_ok :
    DecideIpv4EgressPlatformUnbypassable := by
  intro internet_access allow_out deny_out addr hplat
  unfold decide_ipv4_egress
  rw [hplat, bind_tc_ok]
  simp

@[qedup.proof of := DecideIpv4EgressExactPrecedence]
theorem decide_ipv4_egress_exact_precedence_ok :
    DecideIpv4EgressExactPrecedence := by
  intro internet_access allow_out deny_out addr
  unfold decide_ipv4_egress
  obtain ⟨bp, hbp, _⟩ := ipv4_list_contains_spec PLATFORM_DENY_IPV4 addr
  obtain ⟨ba, hba, hba_iff⟩ := ipv4_list_contains_spec allow_out addr
  obtain ⟨bd, hbd, hbd_iff⟩ := ipv4_list_contains_spec deny_out addr
  have hplat : platform_protected_ipv4 addr = ok bp := hbp
  rw [hplat, bind_tc_ok]
  cases bp
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hba, bind_tc_ok]
    cases ba
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hbd, bind_tc_ok]
      cases bd
      · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, true_and]
        have hna : ¬ cidrListMatches allow_out.val addr := by
          intro h; exact absurd (hba_iff.mpr h) (by decide)
        have hnd : ¬ cidrListMatches deny_out.val addr := by
          intro h; exact absurd (hbd_iff.mpr h) (by decide)
        simp [hna, hnd]
      · simp only [↓reduceIte, ok.injEq, Bool.false_eq_true, false_iff, not_and, not_or]
        intro _
        refine ⟨?_, ?_⟩
        · intro h; exact absurd (hba_iff.mpr h) (by decide)
        · intro hnd; exact absurd (hbd_iff.mp rfl) hnd
    · simp only [↓reduceIte, true_iff, true_and]
      exact Or.inl (hba_iff.mp rfl)
  · simp only [↓reduceIte, ok.injEq, Bool.false_eq_true, false_iff, not_and]
    intro h
    simp at h

@[qedup.proof of := DecideIpv4EgressDenyAllEmpty]
theorem decide_ipv4_egress_deny_all_empty_ok :
    DecideIpv4EgressDenyAllEmpty := by
  intro deny_out addr
  unfold decide_ipv4_egress
  obtain ⟨bp, hbp, _⟩ := ipv4_list_contains_spec PLATFORM_DENY_IPV4 addr
  obtain ⟨bd, hbd, _⟩ := ipv4_list_contains_spec deny_out addr
  have hplat : platform_protected_ipv4 addr = ok bp := hbp
  have hempty : ipv4_list_contains (Slice.new Ipv4Cidr) addr = ok false := by
    obtain ⟨ba, hba, hba_iff⟩ := ipv4_list_contains_spec (Slice.new Ipv4Cidr) addr
    rw [hba]
    cases ba
    · rfl
    · have ⟨c, hmem, _⟩ := hba_iff.mp rfl
      cases hmem
  rw [hplat, bind_tc_ok]
  cases bp
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hempty, bind_tc_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hbd, bind_tc_ok]
    cases bd <;> simp
  · simp

@[qedup.proof of := NetworkPolicyDenyAllAlwaysFalse]
theorem network_policy_deny_all_always_false_ok :
    NetworkPolicyDenyAllAlwaysFalse := by
  intro dest parsed
  unfold NetworkPolicy.destination_allowed_with_parsed_ipv4
  rfl

end Proofs.Units.ControllerCore.NetworkPolicy
