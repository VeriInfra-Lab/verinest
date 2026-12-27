import Qedup
import Aeneas
import Extracted.SandboxControllerCore.Types
import Extracted.SandboxControllerCore.Funs

/-!
# ControllerCore NetworkPolicy Contract (`M4 / #1351 S2`)

Anti-SSRF and unbypassable `PLATFORM_DENY_IPV4` floor theorems over the pure IPv4 policy
decisions shared by `sandbox-controller-core` and `sandbox-runtime::egress`.
-/

namespace Proofs.Units.ControllerCore.NetworkPolicy

open Aeneas Aeneas.Std Result
open Extracted.SandboxControllerCore
open Extracted.SandboxControllerCore.model
open Extracted.SandboxControllerCore.network

/-- Bitmask corresponding to an IPv4 CIDR prefix length `p` (`0 ≤ p ≤ 32`). -/
def ipv4Mask (p : Nat) : Nat :=
  if p = 0 then 0
  else (0xffffffff <<< (32 - p)) % (2 ^ 32)

/-- Pure membership helper over a list of IPv4 CIDRs (mirroring `ipv4_list_contains`). -/
def cidrListMatches (ranges : List Ipv4Cidr) (addr : Std.U32) : Prop :=
  ∃ c ∈ ranges, c.contains addr = ok true

/-- Invalid CIDR prefix lengths (`> 32`) never match any IPv4 address. -/
@[qedup.spec id := "ipv4_cidr_contains_invalid_prefix_false", root := "sandbox_controller_core::network::canonicalize_ipv4_cidr"]
def Ipv4CidrContainsInvalidPrefixFalse : Prop :=
  ∀ (cidr : Ipv4Cidr) (addr : Std.U32),
    32 < cidr.prefix_length.val →
    cidr.contains addr = ok false

/-- Non-canonical CIDRs (non-zero host bits under the prefix mask) never match any address. -/
@[qedup.spec id := "ipv4_cidr_contains_uncanonical_network_false", root := "sandbox_controller_core::network::canonicalize_ipv4_cidr"]
def Ipv4CidrContainsUncanonicalNetworkFalse : Prop :=
  ∀ (cidr : Ipv4Cidr) (addr : Std.U32),
    cidr.prefix_length.val ≤ 32 →
    (cidr.network.val &&& ipv4Mask cidr.prefix_length.val) ≠ cidr.network.val →
    cidr.contains addr = ok false

/-- The canonical `/0` wildcard CIDR `0.0.0.0/0` matches every IPv4 address. -/
@[qedup.spec id := "ipv4_cidr_zero_prefix_matches_all", root := "sandbox_controller_core::network::canonicalize_ipv4_cidr"]
def Ipv4CidrZeroPrefixMatchesAll : Prop :=
  ∀ (addr : Std.U32),
    Ipv4Cidr.contains { network := 0#u32, prefix_length := 0#u8 } addr = ok true

/-- Exact bidirectional soundness of `canonicalize_ipv4_cidr`: produces `some c` iff `p ≤ 32`,
`c` has masked canonical network bits and prefix `p`, and `c.contains addr = ok true`. -/
@[qedup.spec id := "canonicalize_ipv4_cidr_sound", root := "sandbox_controller_core::network::canonicalize_ipv4_cidr"]
def CanonicalizeIpv4CidrSound : Prop :=
  ∀ (addr : Std.U32) (p : Std.U8) (c : Ipv4Cidr),
    canonicalize_ipv4_cidr addr p = ok (some c) ↔
      (p.val ≤ 32 ∧
       c.prefix_length = p ∧
       c.network.val = addr.val &&& ipv4Mask p.val ∧
       c.contains addr = ok true)

/-- The static platform floor blocks the entire link-local `169.254.0.0/16` block, including
cloud IMDS `169.254.169.254`. -/
@[qedup.spec id := "platform_protected_blocks_cloud_imds", root := "sandbox_controller_core::network::platform_protected_ipv4"]
def PlatformProtectedBlocksCloudImds : Prop :=
  ∀ (addr : Std.U32),
    0xa9fe0000 ≤ addr.val →
    addr.val ≤ 0xa9feffff →
    platform_protected_ipv4 addr = ok true

/-- The static platform floor blocks all critical private, loopback, CGNAT sibling-VM `/30`,
link-local, 6to4-relay, multicast, and reserved ranges. -/
@[qedup.spec id := "platform_protected_blocks_private_and_sibling_ranges", root := "sandbox_controller_core::network::platform_protected_ipv4"]
def PlatformProtectedBlocksPrivateAndSiblingRanges : Prop :=
  ∀ (addr : Std.U32),
    (addr.val ≤ 0x00ffffff ∨                               -- 0.0.0.0/8
     (0x0a000000 ≤ addr.val ∧ addr.val ≤ 0x0affffff) ∨     -- 10.0.0.0/8
     (0x64400000 ≤ addr.val ∧ addr.val ≤ 0x647fffff) ∨     -- 100.64.0.0/10 (sibling /30 pool)
     (0x7f000000 ≤ addr.val ∧ addr.val ≤ 0x7fffffff) ∨     -- 127.0.0.0/8
     (0xa9fe0000 ≤ addr.val ∧ addr.val ≤ 0xa9feffff) ∨     -- 169.254.0.0/16
     (0xac100000 ≤ addr.val ∧ addr.val ≤ 0xac1fffff) ∨     -- 172.16.0.0/12
     (0xc0586300 ≤ addr.val ∧ addr.val ≤ 0xc05863ff) ∨     -- 192.88.99.0/24 (6to4 relay)
     (0xc0a80000 ≤ addr.val ∧ addr.val ≤ 0xc0a8ffff) ∨     -- 192.168.0.0/16
     (0xe0000000 ≤ addr.val ∧ addr.val ≤ 0xefffffff) ∨     -- 224.0.0.0/4
     (0xf0000000 ≤ addr.val)) →                            -- 240.0.0.0/4
    platform_protected_ipv4 addr = ok true

/-- Headline Anti-SSRF Theorem: `PLATFORM_DENY_IPV4` is unbypassable for ALL `internet_access`,
`allow_out` (even containing `0.0.0.0/0`), and `deny_out`. -/
@[qedup.spec id := "decide_ipv4_egress_platform_unbypassable", root := "sandbox_controller_core::network::decide_ipv4_egress"]
def DecideIpv4EgressPlatformUnbypassable : Prop :=
  ∀ (internet_access : Bool) (allow_out deny_out : Slice Ipv4Cidr) (addr : Std.U32),
    platform_protected_ipv4 addr = ok true →
    decide_ipv4_egress internet_access allow_out deny_out addr = ok false

/-- Exact bidirectional precedence theorem:
`PLATFORM_DENY_IPV4` (unbypassable) > `allow_out` > `deny_out` > `internet_access`. -/
@[qedup.spec id := "decide_ipv4_egress_exact_precedence", root := "sandbox_controller_core::network::decide_ipv4_egress"]
def DecideIpv4EgressExactPrecedence : Prop :=
  ∀ (internet_access : Bool) (allow_out deny_out : Slice Ipv4Cidr) (addr : Std.U32),
    decide_ipv4_egress internet_access allow_out deny_out addr = ok true ↔
      (platform_protected_ipv4 addr = ok false ∧
       (cidrListMatches allow_out.val addr ∨
        (¬cidrListMatches deny_out.val addr ∧ internet_access = true)))

/-- With `internet_access = false` and an empty `allow_out`, every IPv4 destination is denied. -/
@[qedup.spec id := "decide_ipv4_egress_deny_all_empty", root := "sandbox_controller_core::network::decide_ipv4_egress"]
def DecideIpv4EgressDenyAllEmpty : Prop :=
  ∀ (deny_out : Slice Ipv4Cidr) (addr : Std.U32),
    decide_ipv4_egress false (Slice.new Ipv4Cidr) deny_out addr = ok false

/-- `NetworkPolicy::DenyAll` always rejects every endpoint regardless of parsed IPv4 value. -/
@[qedup.spec id := "network_policy_deny_all_always_false", root := "sandbox_controller_core::auxiliary::handle_egress_with_parsed_ipv4"]
def NetworkPolicyDenyAllAlwaysFalse : Prop :=
  ∀ (dest : Endpoint) (parsed : Option Std.U32),
    network.NetworkPolicy.destination_allowed_with_parsed_ipv4 NetworkPolicy.DenyAll dest parsed = ok false

end Proofs.Units.ControllerCore.NetworkPolicy
