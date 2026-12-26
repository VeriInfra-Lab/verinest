import Qedup
import Aeneas
import Extracted.SandboxRuntime.Types
import Extracted.SandboxRuntime.Funs

/-!
# SandboxRuntime JailerPolicy Contract (`M4 / #1351 S4`)

Non-root `jailer` launch limits, private-netns MMDS SHA-512 token hash pairing, and
jail directory witness validation invariants.
-/

namespace Proofs.Units.SandboxRuntime.JailerPolicy

open Aeneas Aeneas.Std Result
open Extracted.SandboxRuntime
open Extracted.SandboxRuntime.linux
open Extracted.SandboxRuntime.linux.jail

/-- ASCII hexadecimal byte predicate matching `is_ascii_hex_byte` (`[0-9a-fA-F]`). -/
def isAsciiHexByteSpec (b : Std.U8) : Prop :=
  (48 ≤ b.val ∧ b.val ≤ 57) ∨
  (97 ≤ b.val ∧ b.val ≤ 102) ∨
  (65 ≤ b.val ∧ b.val ≤ 70)

/-- Non-root invariant: `decide_jailer_launch_limits` never admits UID 0 or GID 0. -/
@[qedup.spec id := "decide_jailer_launch_forbids_root_uid_or_gid", root := "sandbox_runtime::linux::decide_jailer_launch_limits"]
def DecideJailerLaunchForbidsRootUidOrGid : Prop :=
  ∀ (vm_uid vm_gid : Std.U32) (vcpu_count : Std.U8) (memory_mib : Std.U32)
    (has_host_slot : Bool) (slot_position slot_uplink_index : Std.U64)
    (has_wc wc_legacy : Bool),
    (vm_uid = 0#u32 ∨ vm_gid = 0#u32) →
    decide_jailer_launch_limits vm_uid vm_gid vcpu_count memory_mib
      has_host_slot slot_position slot_uplink_index has_wc wc_legacy ≠
      ok JailerLaunchDecision.Admit

/-- Exhaustive bidirectional characterization of all 4 `JailerLaunchDecision` arms. -/
@[qedup.spec id := "decide_jailer_launch_limits_exhaustive", root := "sandbox_runtime::linux::decide_jailer_launch_limits"]
def DecideJailerLaunchLimitsExhaustive : Prop :=
  ∀ (vm_uid vm_gid : Std.U32) (vcpu_count : Std.U8) (memory_mib : Std.U32)
    (has_host_slot : Bool) (slot_position slot_uplink_index : Std.U64)
    (has_wc wc_legacy : Bool),
    let wcBad := has_wc = true ∧ wc_legacy = false
    let slotBad := has_host_slot = true ∧
      (1048575 < slot_position.val ∨ 1048575 < slot_uplink_index.val)
    let machineBad := vm_uid.val = 0 ∨ vm_gid.val = 0 ∨ vcpu_count.val = 0 ∨ memory_mib.val < 128
    (decide_jailer_launch_limits vm_uid vm_gid vcpu_count memory_mib
        has_host_slot slot_position slot_uplink_index has_wc wc_legacy =
        ok JailerLaunchDecision.RejectWorkcheckpointLegacyMmio ↔ wcBad) ∧
    (decide_jailer_launch_limits vm_uid vm_gid vcpu_count memory_mib
        has_host_slot slot_position slot_uplink_index has_wc wc_legacy =
        ok JailerLaunchDecision.RejectSlotOutOfRange ↔ (¬wcBad ∧ slotBad)) ∧
    (decide_jailer_launch_limits vm_uid vm_gid vcpu_count memory_mib
        has_host_slot slot_position slot_uplink_index has_wc wc_legacy =
        ok JailerLaunchDecision.RejectRootOrInvalidMachine ↔ (¬wcBad ∧ ¬slotBad ∧ machineBad)) ∧
    (decide_jailer_launch_limits vm_uid vm_gid vcpu_count memory_mib
        has_host_slot slot_position slot_uplink_index has_wc wc_legacy =
        ok JailerLaunchDecision.Admit ↔ (¬wcBad ∧ ¬slotBad ∧ ¬machineBad))

/-- Networked sandboxes admit iff the netns resides under `/run/netns` and a valid 128-byte
ASCII-hex SHA-512 MMDS access token hash is configured. -/
@[qedup.spec id := "decide_mmds_auth_config_networked_requires_sha512", root := "sandbox_runtime::linux::decide_mmds_auth_config"]
def DecideMmdsAuthConfigNetworkedRequiresSha512 : Prop :=
  ∀ (netns_under_run_netns has_token_hash : Bool) (token_hash_bytes : Slice Std.U8),
    (decide_mmds_auth_config true netns_under_run_netns has_token_hash token_hash_bytes =
        ok MmdsAuthConfigDecision.Admit ↔
      (netns_under_run_netns = true ∧
       has_token_hash = true ∧
       token_hash_bytes.length = 128 ∧
       ∀ (i : Nat), i < 128 → isAsciiHexByteSpec token_hash_bytes[i]!)) ∧
    (decide_mmds_auth_config true netns_under_run_netns has_token_hash token_hash_bytes =
        ok MmdsAuthConfigDecision.RejectInvalidNetnsParent ↔
      netns_under_run_netns = false) ∧
    (decide_mmds_auth_config true netns_under_run_netns has_token_hash token_hash_bytes =
        ok MmdsAuthConfigDecision.RejectMissingOrInvalidTokenHash ↔
      (netns_under_run_netns = true ∧
       ¬(has_token_hash = true ∧
         token_hash_bytes.length = 128 ∧
         ∀ (i : Nat), i < 128 → isAsciiHexByteSpec token_hash_bytes[i]!)))

/-- Unnetworked sandboxes forbid orphan MMDS token hashes and admit iff `has_token_hash = false`. -/
@[qedup.spec id := "decide_mmds_auth_config_unnetworked_forbids_orphan_hash", root := "sandbox_runtime::linux::decide_mmds_auth_config"]
def DecideMmdsAuthConfigUnnetworkedForbidsOrphanHash : Prop :=
  ∀ (netns_under_run_netns has_token_hash : Bool) (token_hash_bytes : Slice Std.U8),
    (decide_mmds_auth_config false netns_under_run_netns has_token_hash token_hash_bytes =
        ok MmdsAuthConfigDecision.Admit ↔
      has_token_hash = false) ∧
    (decide_mmds_auth_config false netns_under_run_netns has_token_hash token_hash_bytes =
        ok MmdsAuthConfigDecision.RejectOrphanTokenHash ↔
      has_token_hash = true)

/-- Jail witness validation strictly forbids root UID/GID and any group/world permission bits. -/
@[qedup.spec id := "accepts_jail_witness_forbids_root_or_group_world_bits", root := "sandbox_runtime::linux::jail::accepts_jail_witness_record"]
def AcceptsJailWitnessForbidsRootOrGroupWorldBits : Prop :=
  ∀ (version : Std.U32) (resource_id_matches : Bool) (vm_uid vm_gid : Std.U32)
    (parent_matches jail_matches owner_matches : Bool) (mode : Std.U32),
    (vm_uid = 0#u32 ∨ vm_gid = 0#u32 ∨ (mode.val &&& 0o077) ≠ 0) →
    accepts_jail_witness_record version resource_id_matches vm_uid vm_gid
      parent_matches jail_matches owner_matches mode = ok false

/-- Exact bidirectional characterization of `accepts_jail_witness_record`. -/
@[qedup.spec id := "accepts_jail_witness_record_iff", root := "sandbox_runtime::linux::jail::accepts_jail_witness_record"]
def AcceptsJailWitnessRecordIff : Prop :=
  ∀ (version : Std.U32) (resource_id_matches : Bool) (vm_uid vm_gid : Std.U32)
    (parent_matches jail_matches owner_matches : Bool) (mode : Std.U32),
    accepts_jail_witness_record version resource_id_matches vm_uid vm_gid
      parent_matches jail_matches owner_matches mode = ok true ↔
      (version.val = 1 ∧
       resource_id_matches = true ∧
       vm_uid.val ≠ 0 ∧
       vm_gid.val ≠ 0 ∧
       parent_matches = true ∧
       jail_matches = true ∧
       owner_matches = true ∧
       (mode.val &&& 0o077) = 0)

end Proofs.Units.SandboxRuntime.JailerPolicy
