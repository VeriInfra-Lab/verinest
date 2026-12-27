import Qedup
import Aeneas
import Extracted.SandboxRuntime.Types
import Extracted.SandboxRuntime.Funs
import Extracted.SandboxControllerCore.Types
import Extracted.SandboxControllerCore.Funs

/-!
# SandboxRuntime EgressFirewall Contract (`M4 / #1351 S3`)

Dual-layer firewall IR compiler soundness, unbypassable IPv6/non-IPv4/platform/host-local drops,
root-namespace FORWARD anti-spoofing, and disjoint CGNAT `/30` uplink pool proofs.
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

/-- Field-preserving map between the `SandboxRuntime` mirror and `SandboxControllerCore` `Ipv4Cidr`. -/
def toCoreCidr (c : SrIpv4Cidr) : CoreIpv4Cidr :=
  { network := c.network, prefix_length := c.prefix_length }

/-- Length- and order-preserving slice map into `SandboxControllerCore.model.Ipv4Cidr`. -/
def toCoreCidrSlice (s : Slice SrIpv4Cidr) : Slice CoreIpv4Cidr :=
  Slice.from (s.val.map toCoreCidr) (by simp [s.property])

/-- Exact slice view of an Aeneas `alloc.vec.Vec`. -/
def rulesToSlice (v : alloc.vec.Vec GuestFirewallRule) : Slice GuestFirewallRule :=
  Slice.from v.val v.len_ineq

/-- Fail-closed host boundary guard: permissive IPv4 compilation rejects an empty
`host_addresses` snapshot with `PolicyError::MissingHostBoundary`. -/
@[qedup.spec id := "compile_guest_rejects_empty_host_boundary", root := "sandbox_runtime::egress::compile_guest_firewall_rules"]
def CompileGuestRejectsEmptyHostBoundary : Prop :=
  ∀ (internet_access : Bool)
    (allow_out deny_out : Slice SrIpv4Cidr),
    compile_guest_firewall_rules true internet_access allow_out deny_out (Slice.new Std.U32) =
      ok (core.result.Result.Err PolicyError.MissingHostBoundary)

/-- Headline Anti-IPv6-Bypass Theorem: ANY compiled guest rule list unconditionally drops
IPv6 and all non-IPv4 L3 packets regardless of `is_ipv4_mode`, `internet_access`, or `allow_out`. -/
@[qedup.spec id := "compiled_guest_rules_always_drop_ipv6_and_other", root := "sandbox_runtime::egress::eval_guest_firewall_rules"]
def CompiledGuestRulesAlwaysDropIpv6AndOther : Prop :=
  ∀ (is_ipv4_mode internet_access : Bool)
    (allow_out deny_out : Slice SrIpv4Cidr)
    (host_addresses : Slice Std.U32)
    (rules : alloc.vec.Vec GuestFirewallRule),
    compile_guest_firewall_rules is_ipv4_mode internet_access allow_out deny_out host_addresses =
      ok (core.result.Result.Ok rules) →
    eval_guest_firewall_rules (rulesToSlice rules) GuestPacket.Ipv6 = ok FirewallVerdict.Drop ∧
    eval_guest_firewall_rules (rulesToSlice rules) GuestPacket.OtherL3 = ok FirewallVerdict.Drop

/-- Any compiled guest rule list unconditionally drops every `PLATFORM_DENY_IPV4` destination
(including IMDS `169.254.169.254` and sibling VM `/30` subnets inside `100.64.0.0/10`). -/
@[qedup.spec id := "compiled_guest_rules_always_drop_platform_protected", root := "sandbox_runtime::egress::eval_guest_firewall_rules"]
def CompiledGuestRulesAlwaysDropPlatformProtected : Prop :=
  ∀ (is_ipv4_mode internet_access : Bool)
    (allow_out deny_out : Slice SrIpv4Cidr)
    (host_addresses : Slice Std.U32)
    (rules : alloc.vec.Vec GuestFirewallRule)
    (addr : Std.U32),
    compile_guest_firewall_rules is_ipv4_mode internet_access allow_out deny_out host_addresses =
      ok (core.result.Result.Ok rules) →
    Extracted.SandboxControllerCore.network.platform_protected_ipv4 addr = ok true →
    eval_guest_firewall_rules (rulesToSlice rules) (GuestPacket.Ipv4 addr) = ok FirewallVerdict.Drop

/-- Any compiled guest rule list unconditionally drops every address in `host_addresses`. -/
@[qedup.spec id := "compiled_guest_rules_always_drop_host_local", root := "sandbox_runtime::egress::eval_guest_firewall_rules"]
def CompiledGuestRulesAlwaysDropHostLocal : Prop :=
  ∀ (is_ipv4_mode internet_access : Bool)
    (allow_out deny_out : Slice SrIpv4Cidr)
    (host_addresses : Slice Std.U32)
    (rules : alloc.vec.Vec GuestFirewallRule)
    (addr : Std.U32),
    compile_guest_firewall_rules is_ipv4_mode internet_access allow_out deny_out host_addresses =
      ok (core.result.Result.Ok rules) →
    addr ∈ host_addresses.val →
    eval_guest_firewall_rules (rulesToSlice rules) (GuestPacket.Ipv4 addr) = ok FirewallVerdict.Drop

/-- Compiler Soundness Theorem: for any non-host-local IPv4 destination, the compiled first-match
nftables IR accepts iff `is_ipv4_mode = true` and `decide_ipv4_egress` returns `true`. -/
@[qedup.spec id := "compiled_guest_rules_refines_network_policy", root := "sandbox_runtime::egress::eval_guest_firewall_rules"]
def CompiledGuestRulesRefinesNetworkPolicy : Prop :=
  ∀ (is_ipv4_mode internet_access : Bool)
    (allow_out deny_out : Slice SrIpv4Cidr)
    (host_addresses : Slice Std.U32)
    (rules : alloc.vec.Vec GuestFirewallRule)
    (addr : Std.U32),
    compile_guest_firewall_rules is_ipv4_mode internet_access allow_out deny_out host_addresses =
      ok (core.result.Result.Ok rules) →
    addr ∉ host_addresses.val →
    (eval_guest_firewall_rules (rulesToSlice rules) (GuestPacket.Ipv4 addr) =
        ok FirewallVerdict.Accept ↔
      (is_ipv4_mode = true ∧
       Extracted.SandboxControllerCore.network.decide_ipv4_egress
         internet_access (toCoreCidrSlice allow_out) (toCoreCidrSlice deny_out) addr = ok true))

/-- Closed mode (`is_ipv4_mode = false`) compiles to a rule list that drops every packet. -/
@[qedup.spec id := "compiled_guest_rules_deny_all_drops_all", root := "sandbox_runtime::egress::eval_guest_firewall_rules"]
def CompiledGuestRulesDenyAllDropsAll : Prop :=
  ∀ (internet_access : Bool)
    (allow_out deny_out : Slice SrIpv4Cidr)
    (host_addresses : Slice Std.U32)
    (rules : alloc.vec.Vec GuestFirewallRule)
    (pkt : GuestPacket),
    compile_guest_firewall_rules false internet_access allow_out deny_out host_addresses =
      ok (core.result.Result.Ok rules) →
    eval_guest_firewall_rules (rulesToSlice rules) pkt = ok FirewallVerdict.Drop

/-- Exact slice view of an Aeneas `alloc.vec.Vec RootForwardRule`. -/
def rootRulesToSlice (v : alloc.vec.Vec RootForwardRule) : Slice RootForwardRule :=
  Slice.from v.val v.len_ineq

/-- Empty compiled root-namespace rule slice fails closed (`Drop`). -/
@[qedup.spec id := "eval_root_forward_rules_empty_drops", root := "sandbox_runtime::uplink::eval_root_forward_rules"]
def EvalRootForwardRulesEmptyDrops : Prop :=
  ∀ (is_ipv6 : Bool) (saddr : Std.U32) (is_fib_local : Bool) (daddr : Std.U32),
    eval_root_forward_rules (Slice.new RootForwardRule) is_ipv6 saddr is_fib_local daddr =
      ok FirewallVerdict.Drop

/-- Any rule list compiled by `compile_root_forward_rules` unconditionally drops IPv6,
source-address spoofing, fib-local destinations, and every `PLATFORM_DENY_IPV4` destination. -/
@[qedup.spec id := "compiled_root_rules_always_drop_ipv6_spoof_local_and_platform", root := "sandbox_runtime::uplink::eval_root_forward_rules"]
def CompiledRootRulesAlwaysDropIpv6SpoofLocalAndPlatform : Prop :=
  ∀ (expected_ns_addr : Std.U32) (rules : alloc.vec.Vec RootForwardRule)
    (is_ipv6 : Bool) (saddr : Std.U32) (is_fib_local : Bool) (daddr : Std.U32),
    compile_root_forward_rules expected_ns_addr = ok rules →
    (is_ipv6 = true ∨ saddr ≠ expected_ns_addr ∨ is_fib_local = true ∨
      Extracted.SandboxControllerCore.network.platform_protected_ipv4 daddr = ok true) →
    eval_root_forward_rules (rootRulesToSlice rules) is_ipv6 saddr is_fib_local daddr =
      ok FirewallVerdict.Drop

/-- Exact first-match refinement: compiled root FORWARD rules accept iff IPv4, exact matching
namespace source, non-fib-local, and destination is not in `PLATFORM_DENY_IPV4`. -/
@[qedup.spec id := "compiled_root_rules_refines_guard", root := "sandbox_runtime::uplink::eval_root_forward_rules"]
def CompiledRootRulesRefinesGuard : Prop :=
  ∀ (expected_ns_addr : Std.U32) (rules : alloc.vec.Vec RootForwardRule)
    (is_ipv6 : Bool) (saddr : Std.U32) (is_fib_local : Bool) (daddr : Std.U32),
    compile_root_forward_rules expected_ns_addr = ok rules →
    (eval_root_forward_rules (rootRulesToSlice rules) is_ipv6 saddr is_fib_local daddr =
        ok FirewallVerdict.Accept ↔
      (is_ipv6 = false ∧ saddr = expected_ns_addr ∧ is_fib_local = false ∧
       Extracted.SandboxControllerCore.network.platform_protected_ipv4 daddr = ok false))

/-- Exact root-namespace FORWARD hook characterization: drops IPv6, spoofed source IPv4,
fib-local destinations, and all `PLATFORM_DENY_IPV4` destinations; accepts iff none hold. -/
@[qedup.spec id := "eval_root_forward_guard_blocks_ipv6_spoof_local_and_platform", root := "sandbox_runtime::uplink::eval_root_forward_guard"]
def EvalRootForwardGuardBlocksIpv6SpoofLocalAndPlatform : Prop :=
  ∀ (is_ipv6 : Bool) (saddr expected_ns_addr : Std.U32) (is_fib_local : Bool) (daddr : Std.U32),
    ((is_ipv6 = true ∨ saddr ≠ expected_ns_addr ∨ is_fib_local = true ∨
      Extracted.SandboxControllerCore.network.platform_protected_ipv4 daddr = ok true) →
      eval_root_forward_guard is_ipv6 saddr expected_ns_addr is_fib_local daddr =
        ok FirewallVerdict.Drop) ∧
    (eval_root_forward_guard is_ipv6 saddr expected_ns_addr is_fib_local daddr =
        ok FirewallVerdict.Accept ↔
      (is_ipv6 = false ∧ saddr = expected_ns_addr ∧ is_fib_local = false ∧
       Extracted.SandboxControllerCore.network.platform_protected_ipv4 daddr = ok false))

/-- Every valid VM number `n ≤ 1_048_575` maps to a `/30` subnet wholly inside `100.64.0.0/10`
(`0x64400000..=0x647fffff`), and distinct valid numbers map to strictly disjoint `/30` subnets. -/
@[qedup.spec id := "uplink_subnet_disjoint_and_in_cgnat_pool", root := "sandbox_runtime::uplink::uplink_subnet_base"]
def UplinkSubnetDisjointAndInCgnatPool : Prop :=
  (∀ (n : Std.U64),
    (n.val > 1048575 → uplink_subnet_base n = ok none) ∧
    (n.val ≤ 1048575 →
      ∃ b : Std.U32,
        uplink_subnet_base n = ok (some b) ∧
        0x64400000 ≤ b.val ∧
        b.val + 3 ≤ 0x647fffff)) ∧
  (∀ (n1 n2 : Std.U64) (b1 b2 : Std.U32),
    n1.val ≤ 1048575 →
    n2.val ≤ 1048575 →
    n1 ≠ n2 →
    uplink_subnet_base n1 = ok (some b1) →
    uplink_subnet_base n2 = ok (some b2) →
    (b1.val + 4 ≤ b2.val ∨ b2.val + 4 ≤ b1.val))

end Proofs.Units.SandboxRuntime.EgressFirewall
