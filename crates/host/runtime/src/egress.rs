//! Compile guest-side IPv4 egress rules. Permissive modes additionally require
//! an identity-bound host uplink, host INPUT/FORWARD isolation, observation and
//! crash-safe cleanup.

use std::collections::BTreeSet;
use std::fmt::Write;
use std::net::Ipv4Addr;

use sandbox_controller_core::{
    Ipv4Cidr, NetworkPolicy, PLATFORM_DENY_IPV4, SdkIpv4Error, decide_ipv4_egress,
};

const CHAIN_PREFIX: &str = "add table inet sandproof_guard\n\
add chain inet sandproof_guard guest_out { type filter hook prerouting priority -10; policy accept; }\n\
add rule inet sandproof_guard guest_out iifname \"tap0\" ct state established,related accept\n";
#[cfg(test)]
const CHAIN_SUFFIX: &str = "add rule inet sandproof_guard guest_out iifname \"tap0\" drop\n";

// Platform exclusions are shared with the core. Actual host IPv4 addresses
// must also be supplied; static ranges cannot discover them.

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ipv4EgressRules {
    internet_access: bool,
    allow_out: Vec<Ipv4Cidr>,
    deny_out: Vec<Ipv4Cidr>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EgressPolicy {
    /// The default closed policy.
    DenyAll,
    /// Normalized fixed-SDK IPv4 address rules, installed only with a host uplink.
    Ipv4(Ipv4EgressRules),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolicyError {
    TooManyRules,
    InvalidIpv4Address,
    UnsupportedAddressKind,
    MissingHostBoundary,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FirewallVerdict {
    Accept,
    Drop,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuestPacket {
    Ipv4(u32),
    Ipv6,
    OtherL3,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuestFirewallRule {
    DropIpv4Cidr(Ipv4Cidr),
    DropHostIpv4(u32),
    AcceptIpv4Cidr(Ipv4Cidr),
    AcceptAllIpv4,
    DropAllTap0,
}

fn push_drop_cidrs(compiled: &mut Vec<GuestFirewallRule>, cidrs: &[Ipv4Cidr]) {
    let mut i = 0;
    while i < cidrs.len() {
        compiled.push(GuestFirewallRule::DropIpv4Cidr(cidrs[i]));
        i += 1;
    }
}

fn push_drop_hosts(compiled: &mut Vec<GuestFirewallRule>, host_addresses: &[u32]) {
    let mut i = 0;
    while i < host_addresses.len() {
        compiled.push(GuestFirewallRule::DropHostIpv4(host_addresses[i]));
        i += 1;
    }
}

fn push_accept_cidrs(compiled: &mut Vec<GuestFirewallRule>, cidrs: &[Ipv4Cidr]) {
    let mut i = 0;
    while i < cidrs.len() {
        compiled.push(GuestFirewallRule::AcceptIpv4Cidr(cidrs[i]));
        i += 1;
    }
}

/// Pure compiler from normalized egress policy to ordered nftables rule IR.
/// Rejects permissive IPv4 mode when `host_addresses` is empty (fail-closed).
/// # Errors
/// Returns `PolicyError::MissingHostBoundary` if `is_ipv4_mode` is true and `host_addresses` is empty.
pub fn compile_guest_firewall_rules(
    is_ipv4_mode: bool,
    internet_access: bool,
    allow_out: &[Ipv4Cidr],
    deny_out: &[Ipv4Cidr],
    host_addresses: &[u32],
) -> Result<Vec<GuestFirewallRule>, PolicyError> {
    let mut compiled = Vec::new();
    if !is_ipv4_mode {
        compiled.push(GuestFirewallRule::DropAllTap0);
        return Ok(compiled);
    }
    if host_addresses.is_empty() {
        return Err(PolicyError::MissingHostBoundary);
    }
    let platform_deny = PLATFORM_DENY_IPV4;
    push_drop_cidrs(&mut compiled, platform_deny);
    push_drop_hosts(&mut compiled, host_addresses);
    push_accept_cidrs(&mut compiled, allow_out);
    push_drop_cidrs(&mut compiled, deny_out);
    if internet_access {
        compiled.push(GuestFirewallRule::AcceptAllIpv4);
    }
    compiled.push(GuestFirewallRule::DropAllTap0);
    Ok(compiled)
}

/// First-match semantics of compiled rules for any NEW guest-initiated packet on `tap0`.
#[must_use]
pub fn eval_guest_firewall_rules(
    rules: &[GuestFirewallRule],
    packet: GuestPacket,
) -> FirewallVerdict {
    if rules.is_empty() {
        return FirewallVerdict::Drop;
    }
    let mut i = 0;
    while i < rules.len() {
        match (rules[i], packet) {
            (GuestFirewallRule::DropIpv4Cidr(cidr), GuestPacket::Ipv4(addr)) => {
                if cidr.contains(addr) {
                    return FirewallVerdict::Drop;
                }
            }
            (GuestFirewallRule::DropHostIpv4(host), GuestPacket::Ipv4(addr)) => {
                if addr == host {
                    return FirewallVerdict::Drop;
                }
            }
            (GuestFirewallRule::AcceptIpv4Cidr(cidr), GuestPacket::Ipv4(addr)) => {
                if cidr.contains(addr) {
                    return FirewallVerdict::Accept;
                }
            }
            (GuestFirewallRule::AcceptAllIpv4, GuestPacket::Ipv4(_)) => {
                return FirewallVerdict::Accept;
            }
            (GuestFirewallRule::DropAllTap0, _) => return FirewallVerdict::Drop,
            _ => {}
        }
        i += 1;
    }
    FirewallVerdict::Drop
}

/// Pure IPv4 destination evaluation combining policy mode, host-address snapshot, and `decide_ipv4_egress`.
/// # Errors
/// Permissive policies require a nonempty host-boundary snapshot.
pub fn allows_ipv4_u32(
    is_ipv4_mode: bool,
    internet_access: bool,
    allow_out: &[Ipv4Cidr],
    deny_out: &[Ipv4Cidr],
    host_addresses: &[u32],
    destination: u32,
) -> Result<bool, PolicyError> {
    if !is_ipv4_mode {
        return Ok(false);
    }
    if host_addresses.is_empty() {
        return Err(PolicyError::MissingHostBoundary);
    }
    let mut i = 0;
    while i < host_addresses.len() {
        if host_addresses[i] == destination {
            return Ok(false);
        }
        i += 1;
    }
    Ok(decide_ipv4_egress(
        internet_access,
        allow_out,
        deny_out,
        destination,
    ))
}

fn sorted_host_addresses(host_addresses: &[Ipv4Addr]) -> Vec<u32> {
    host_addresses
        .iter()
        .copied()
        .map(u32::from)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}

fn format_guest_firewall_rules(script: &mut String, chain: &str, rules: &[GuestFirewallRule]) {
    for rule in rules {
        match rule {
            GuestFirewallRule::DropIpv4Cidr(range) => {
                let _ = writeln!(
                    script,
                    "add rule inet sandproof_guard {chain} iifname \"tap0\" ip daddr {range} drop"
                );
            }
            GuestFirewallRule::DropHostIpv4(addr) => {
                let addr = Ipv4Addr::from(*addr);
                let _ = writeln!(
                    script,
                    "add rule inet sandproof_guard {chain} iifname \"tap0\" ip daddr {addr}/32 drop"
                );
            }
            GuestFirewallRule::AcceptIpv4Cidr(range) => {
                let _ = writeln!(
                    script,
                    "add rule inet sandproof_guard {chain} iifname \"tap0\" ip daddr {range} accept"
                );
            }
            GuestFirewallRule::AcceptAllIpv4 => {
                let _ = writeln!(
                    script,
                    "add rule inet sandproof_guard {chain} iifname \"tap0\" meta nfproto ipv4 accept"
                );
            }
            GuestFirewallRule::DropAllTap0 => {
                let _ = writeln!(
                    script,
                    "add rule inet sandproof_guard {chain} iifname \"tap0\" drop"
                );
            }
        }
    }
}

impl From<SdkIpv4Error> for PolicyError {
    fn from(value: SdkIpv4Error) -> Self {
        match value {
            SdkIpv4Error::TooManyRules => Self::TooManyRules,
            SdkIpv4Error::InvalidAddress => Self::InvalidIpv4Address,
            SdkIpv4Error::UnsupportedAddressKind => Self::UnsupportedAddressKind,
        }
    }
}

impl EgressPolicy {
    /// Normalize the fixed SDK's selected IPv4 address subset. Omitted
    /// `allow_internet_access` means public-by-default; false adds a final
    /// all-deny while preserving explicit `allow_out` exceptions. Rules apply
    /// to all IPv4 protocols and ports, including DNS, without implicit DNS.
    ///
    /// # Errors
    /// Rejects unsupported domains/IPv6, invalid IPv4 and excessive lists.
    pub fn from_sdk_addresses(
        allow_internet_access: Option<bool>,
        allow_out: &[String],
        deny_out: &[String],
    ) -> Result<Self, PolicyError> {
        Self::from_core_policy(&NetworkPolicy::from_sdk_ipv4(
            allow_internet_access,
            allow_out,
            deny_out,
        )?)
    }

    /// One canonical core policy becomes the same host firewall policy.
    /// # Errors
    /// Rejects the older endpoint/port allowlist, which is not a V1 SDK mode.
    pub fn from_core_policy(policy: &NetworkPolicy) -> Result<Self, PolicyError> {
        match policy {
            NetworkPolicy::DenyAll => Ok(Self::DenyAll),
            NetworkPolicy::Ipv4 {
                internet_access,
                allow_out,
                deny_out,
            } => Ok(Self::Ipv4(Ipv4EgressRules {
                internet_access: *internet_access,
                allow_out: allow_out.clone(),
                deny_out: deny_out.clone(),
            })),
            NetworkPolicy::StaticAllowlist(_) => Err(PolicyError::UnsupportedAddressKind),
        }
    }

    /// Evaluate the intended policy for a new guest-initiated IPv4 connection.
    /// The host address snapshot is not a substitute for host-side guards.
    ///
    /// # Errors
    /// Permissive policies require a nonempty host-boundary snapshot.
    pub fn allows_ipv4(
        &self,
        destination: Ipv4Addr,
        host_addresses: &[Ipv4Addr],
    ) -> Result<bool, PolicyError> {
        let hosts: Vec<u32> = host_addresses.iter().copied().map(u32::from).collect();
        match self {
            Self::DenyAll => {
                allows_ipv4_u32(false, false, &[], &[], &hosts, u32::from(destination))
            }
            Self::Ipv4(rules) => allows_ipv4_u32(
                true,
                rules.internet_access,
                &rules.allow_out,
                &rules.deny_out,
                &hosts,
                u32::from(destination),
            ),
        }
    }

    /// Evaluate the compiled guest firewall rules for a packet leaving `tap0`.
    ///
    /// # Errors
    /// Permissive policies require a nonempty host-boundary snapshot.
    pub fn evaluate_guest_packet(
        &self,
        packet: GuestPacket,
        host_addresses: &[Ipv4Addr],
    ) -> Result<FirewallVerdict, PolicyError> {
        let hosts = sorted_host_addresses(host_addresses);
        let rules = match self {
            Self::DenyAll => compile_guest_firewall_rules(false, false, &[], &[], &hosts)?,
            Self::Ipv4(rules) => compile_guest_firewall_rules(
                true,
                rules.internet_access,
                &rules.allow_out,
                &rules.deny_out,
                &hosts,
            )?,
        };
        Ok(eval_guest_firewall_rules(&rules, packet))
    }

    /// Render one nft transaction for the VM's TAP ingress: platform deny,
    /// user allow, user deny, then default. IPv6 always reaches the final
    /// drop. Installation of permissive policy also requires a host uplink.
    ///
    /// # Errors
    /// Permissive policies require a nonempty host-boundary snapshot.
    pub fn guest_guard_script(&self, host_addresses: &[Ipv4Addr]) -> Result<String, PolicyError> {
        let hosts = sorted_host_addresses(host_addresses);
        let rules = match self {
            Self::DenyAll => compile_guest_firewall_rules(false, false, &[], &[], &hosts)?,
            Self::Ipv4(rules) => compile_guest_firewall_rules(
                true,
                rules.internet_access,
                &rules.allow_out,
                &rules.deny_out,
                &hosts,
            )?,
        };
        if eval_guest_firewall_rules(&rules, GuestPacket::Ipv6) != FirewallVerdict::Drop
            || eval_guest_firewall_rules(&rules, GuestPacket::OtherL3) != FirewallVerdict::Drop
        {
            return Err(PolicyError::UnsupportedAddressKind);
        }
        let mut script = String::from(CHAIN_PREFIX);
        format_guest_firewall_rules(&mut script, "guest_out", &rules);
        Ok(script)
    }

    /// Stage a non-hooked chain while the original `guest_out` gate still drops
    /// every new guest packet. The caller can inspect and durably record the
    /// chain before making one atomic gate change.
    /// # Errors
    /// Requires a supported IPv4 policy and a host-address snapshot.
    pub fn staged_policy_script(&self, host_addresses: &[Ipv4Addr]) -> Result<String, PolicyError> {
        let Self::Ipv4(rules) = self else {
            return Err(PolicyError::UnsupportedAddressKind);
        };
        let hosts = sorted_host_addresses(host_addresses);
        let compiled = compile_guest_firewall_rules(
            true,
            rules.internet_access,
            &rules.allow_out,
            &rules.deny_out,
            &hosts,
        )?;
        let mut script = String::from("add chain inet sandproof_guard guest_policy\n");
        format_guest_firewall_rules(&mut script, "guest_policy", &compiled);
        Ok(script)
    }

    /// Switch only the hooked gate in one nft transaction. A crash leaves
    /// either the previous deny gate or this exact jump, never an empty gate.
    #[must_use]
    pub fn activate_policy_script() -> &'static str {
        "flush chain inet sandproof_guard guest_out\n\
         add rule inet sandproof_guard guest_out iifname \"tap0\" ct state established,related accept\n\
         add rule inet sandproof_guard guest_out iifname \"tap0\" jump guest_policy\n\
         add rule inet sandproof_guard guest_out iifname \"tap0\" drop\n"
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn values(entries: &[&str]) -> Vec<String> {
        entries.iter().map(|entry| (*entry).to_owned()).collect()
    }

    fn policy(internet: Option<bool>, allow: &[&str], deny: &[&str]) -> EgressPolicy {
        EgressPolicy::from_sdk_addresses(internet, &values(allow), &values(deny)).unwrap()
    }

    fn host() -> [Ipv4Addr; 1] {
        [Ipv4Addr::new(8, 8, 4, 4)]
    }

    fn permitted(policy: &EgressPolicy, address: [u8; 4]) -> bool {
        policy
            .allows_ipv4(Ipv4Addr::from(address), &host())
            .unwrap()
    }

    #[test]
    fn deny_keeps_the_existing_exact_default_drop() {
        let script = EgressPolicy::DenyAll.guest_guard_script(&[]).unwrap();
        assert_eq!(script, format!("{CHAIN_PREFIX}{CHAIN_SUFFIX}"));
        assert!(!permitted(&EgressPolicy::DenyAll, [1, 1, 1, 1]));
    }

    #[test]
    fn staged_policy_does_not_remove_deny_gate_before_activation() {
        let staged = policy(Some(false), &["1.1.1.1"], &[])
            .staged_policy_script(&host())
            .unwrap();
        assert!(staged.starts_with("add chain inet sandproof_guard guest_policy\n"));
        assert!(staged.contains("guest_policy iifname \"tap0\" ip daddr 1.1.1.1/32 accept"));
        assert!(!staged.contains("flush chain"));
        assert!(EgressPolicy::activate_policy_script().contains("jump guest_policy"));
    }

    #[test]
    fn sdk_default_is_public_but_false_retains_explicit_exceptions() {
        let public = policy(None, &[], &[]);
        assert!(permitted(&public, [1, 1, 1, 1]));
        assert!(!permitted(&public, [10, 0, 0, 1]));
        assert!(!permitted(&public, [8, 8, 4, 4]));
        let restricted = policy(Some(false), &["1.1.1.1"], &[]);
        assert!(permitted(&restricted, [1, 1, 1, 1]));
        assert!(!permitted(&restricted, [1, 0, 0, 1]));
        assert!(!permitted(&policy(Some(false), &[], &[]), [1, 1, 1, 1]));
    }

    #[test]
    fn allow_precedes_user_deny_but_never_platform_deny() {
        let rules = policy(
            Some(false),
            &["1.1.1.1", "0.0.0.0/0"],
            &["1.1.1.0/24", "0.0.0.0/0"],
        );
        assert!(permitted(&rules, [1, 1, 1, 1]));
        assert!(permitted(&rules, [9, 9, 9, 9]));
        assert!(!permitted(&rules, [10, 0, 0, 1]));
        assert!(!permitted(&rules, [8, 8, 4, 4]));
        let script = rules.guest_guard_script(&host()).unwrap();
        let platform = script.find("ip daddr 10.0.0.0/8 drop").unwrap();
        let host_rule = script.find("ip daddr 8.8.4.4/32 drop").unwrap();
        let allow = script.find("ip daddr 0.0.0.0/0 accept").unwrap();
        let deny = script.rfind("ip daddr 0.0.0.0/0 drop").unwrap();
        assert!(platform < host_rule && host_rule < allow && allow < deny);
        assert!(script.ends_with(CHAIN_SUFFIX));
    }

    #[test]
    fn allow_list_alone_does_not_restrict_public_default() {
        let rules = policy(Some(true), &["1.1.1.1"], &["1.1.1.0/24"]);
        assert!(permitted(&rules, [1, 1, 1, 1]));
        assert!(!permitted(&rules, [1, 1, 1, 2]));
        assert!(permitted(&rules, [9, 9, 9, 9]));
    }

    #[test]
    fn duplicate_and_host_bit_rules_normalize_without_ports() {
        let rules = policy(
            Some(false),
            &["1.1.1.1/24", "1.1.1.0/24", "1.1.1.0/24"],
            &["0.0.0.0/0", "0.0.0.0/0"],
        );
        assert!(permitted(&rules, [1, 1, 1, 200]));
        assert!(!permitted(&rules, [1, 1, 2, 1]));
        let script = rules.guest_guard_script(&host()).unwrap();
        assert_eq!(script.matches("ip daddr 1.1.1.0/24 accept").count(), 1);
        assert_eq!(script.matches("ip daddr 0.0.0.0/0 drop").count(), 1);
        assert!(!script.contains(" dport "));
    }

    #[test]
    fn unsupported_inputs_fail_before_render_or_install() {
        for input in ["example.com", "::1", "0.0.0.0", "bad address"] {
            assert!(EgressPolicy::from_sdk_addresses(None, &values(&[input]), &[]).is_err());
        }
        for input in ["1.1.1.1/33", "1.1.1.1/-1", "1.1.1.1/24/1"] {
            assert_eq!(
                EgressPolicy::from_sdk_addresses(None, &values(&[input]), &[]),
                Err(PolicyError::InvalidIpv4Address)
            );
        }
        assert_eq!(
            EgressPolicy::from_sdk_addresses(None, &values(&vec!["1.1.1.1"; 129]), &[]),
            Err(PolicyError::TooManyRules)
        );
        assert_eq!(
            policy(None, &[], &[]).guest_guard_script(&[]),
            Err(PolicyError::MissingHostBoundary)
        );
    }

    #[test]
    fn compiled_rules_drop_non_ipv4_and_protected() {
        let host_u32 = [u32::from(Ipv4Addr::new(8, 8, 4, 4))];
        let all = Ipv4Cidr::from_sdk("0.0.0.0/0").unwrap();
        let deny_one = Ipv4Cidr::from_sdk("9.9.9.9").unwrap();

        // Missing host boundary fails closed in IPv4 mode.
        assert_eq!(
            compile_guest_firewall_rules(true, true, &[all], &[], &[]),
            Err(PolicyError::MissingHostBoundary)
        );
        assert_eq!(
            allows_ipv4_u32(
                true,
                true,
                &[all],
                &[],
                &[],
                u32::from(Ipv4Addr::new(1, 1, 1, 1))
            ),
            Err(PolicyError::MissingHostBoundary)
        );

        // DenyAll compiles to a single DropAllTap0 and drops every packet kind.
        let deny_rules = compile_guest_firewall_rules(false, true, &[all], &[], &[]).unwrap();
        assert_eq!(deny_rules, vec![GuestFirewallRule::DropAllTap0]);
        for packet in [
            GuestPacket::Ipv4(u32::from(Ipv4Addr::new(1, 1, 1, 1))),
            GuestPacket::Ipv6,
            GuestPacket::OtherL3,
        ] {
            assert_eq!(
                eval_guest_firewall_rules(&deny_rules, packet),
                FirewallVerdict::Drop
            );
        }

        // Permissive policy with allow_out 0.0.0.0/0 still drops IPv6, OtherL3, metadata, and host IP.
        let allow_all_rules =
            compile_guest_firewall_rules(true, true, &[all], &[deny_one], &host_u32).unwrap();
        assert_eq!(
            eval_guest_firewall_rules(&allow_all_rules, GuestPacket::Ipv6),
            FirewallVerdict::Drop
        );
        assert_eq!(
            eval_guest_firewall_rules(&allow_all_rules, GuestPacket::OtherL3),
            FirewallVerdict::Drop
        );
        assert_eq!(
            eval_guest_firewall_rules(
                &allow_all_rules,
                GuestPacket::Ipv4(u32::from(Ipv4Addr::new(169, 254, 169, 254))),
            ),
            FirewallVerdict::Drop
        );
        assert_eq!(
            eval_guest_firewall_rules(&allow_all_rules, GuestPacket::Ipv4(host_u32[0])),
            FirewallVerdict::Drop
        );
        assert_eq!(
            eval_guest_firewall_rules(
                &allow_all_rules,
                GuestPacket::Ipv4(u32::from(Ipv4Addr::new(1, 1, 1, 1))),
            ),
            FirewallVerdict::Accept
        );
    }

    #[test]
    fn compiled_rules_eval_and_render_match_policy() {
        let host_u32 = [u32::from(Ipv4Addr::new(8, 8, 4, 4))];
        // Eval matches allows_ipv4 across representative destinations and policy scripts.
        let egress = policy(Some(false), &["1.1.1.1", "0.0.0.0/0"], &["9.9.9.9"]);
        let EgressPolicy::Ipv4(ref inner) = egress else {
            panic!("expected IPv4 policy");
        };
        let compiled = compile_guest_firewall_rules(
            true,
            inner.internet_access,
            &inner.allow_out,
            &inner.deny_out,
            &host_u32,
        )
        .unwrap();
        for addr in [
            [1, 1, 1, 1],
            [9, 9, 9, 9],
            [10, 0, 0, 1],
            [100, 64, 0, 2],
            [169, 254, 169, 254],
            [8, 8, 4, 4],
            [8, 8, 8, 8],
        ] {
            let ip = Ipv4Addr::from(addr);
            let allowed = egress.allows_ipv4(ip, &host()).unwrap();
            let verdict = eval_guest_firewall_rules(&compiled, GuestPacket::Ipv4(u32::from(ip)));
            assert_eq!(verdict == FirewallVerdict::Accept, allowed, "{ip}");
            assert_eq!(
                egress
                    .evaluate_guest_packet(GuestPacket::Ipv4(u32::from(ip)), &host())
                    .unwrap(),
                verdict,
                "{ip}"
            );
        }
        assert_eq!(
            egress
                .evaluate_guest_packet(GuestPacket::Ipv6, &host())
                .unwrap(),
            FirewallVerdict::Drop
        );
        assert_eq!(
            EgressPolicy::DenyAll
                .evaluate_guest_packet(GuestPacket::Ipv4(u32::from(Ipv4Addr::new(1, 1, 1, 1))), &[])
                .unwrap(),
            FirewallVerdict::Drop
        );

        // Script rendering matches compiled rules verbatim for both guest_out and guest_policy.
        let mut expected_guard = String::from(CHAIN_PREFIX);
        format_guest_firewall_rules(&mut expected_guard, "guest_out", &compiled);
        assert_eq!(egress.guest_guard_script(&host()).unwrap(), expected_guard);

        let mut expected_staged = String::from("add chain inet sandproof_guard guest_policy\n");
        format_guest_firewall_rules(&mut expected_staged, "guest_policy", &compiled);
        assert_eq!(
            egress.staged_policy_script(&host()).unwrap(),
            expected_staged
        );
    }

    #[cfg(target_os = "linux")]
    #[test]
    #[ignore = "requires an isolated Linux test host with nft and CAP_NET_ADMIN"]
    fn generated_transactions_pass_nft_parser() {
        use std::io::Write as _;
        use std::process::{Command, Stdio};

        for policy in [
            EgressPolicy::DenyAll,
            policy(None, &[], &[]),
            policy(Some(false), &["1.1.1.1", "0.0.0.0/0"], &["0.0.0.0/0"]),
        ] {
            let script = policy.guest_guard_script(&host()).unwrap();
            let mut nft = Command::new("nft")
                .args(["-c", "-f", "-"])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            nft.stdin
                .take()
                .unwrap()
                .write_all(script.as_bytes())
                .unwrap();
            let output = nft.wait_with_output().unwrap();
            assert!(
                output.status.success(),
                "{policy:?}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }
}
