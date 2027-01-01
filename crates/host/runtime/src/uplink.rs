//! One VM's root/namespace uplink plan. The 100.64.0.0/10 pool yields a
//! distinct /30 for each never-reused VM number; no address is shared across
//! live links. A conflicting route or interface must fail installation.

use std::{
    collections::BTreeSet,
    fmt::Write,
    fs,
    net::Ipv4Addr,
    os::unix::fs::MetadataExt,
    thread,
    time::{Duration, Instant},
};

use sandbox_controller_core::{Ipv4Cidr, NetworkPolicy, PLATFORM_DENY_IPV4};
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::{
    RuntimeError, RuntimeHostSlot,
    egress::EgressPolicy,
    linux::{Runtime, read_trusted_record},
};

pub const UPLINK_POOL_START: u32 = 0x6440_0000;
pub const MAX_UPLINK_VM_NUMBER: u64 = 1_048_575;

/// Compute the base IPv4 address for a VM's dedicated `/30` inside `100.64.0.0/10`.
#[must_use]
pub fn uplink_subnet_base(number: u64) -> Option<u32> {
    if number > MAX_UPLINK_VM_NUMBER {
        return None;
    }
    #[allow(clippy::cast_possible_truncation)]
    let offset = (number as u32) * 4;
    Some(UPLINK_POOL_START + offset)
}

/// Ordered root-namespace FORWARD firewall IR rule for one VM uplink.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RootForwardRule {
    DropIpv6,
    DropSourceMismatch(u32),
    DropFibLocal,
    DropIpv4Cidr(Ipv4Cidr),
    AcceptAll,
}

fn push_root_drop_cidrs(compiled: &mut Vec<RootForwardRule>, cidrs: &[Ipv4Cidr]) {
    let mut i = 0;
    while i < cidrs.len() {
        compiled.push(RootForwardRule::DropIpv4Cidr(cidrs[i]));
        i += 1;
    }
}

/// Pure compiler for the root-namespace FORWARD hook guarding one VM's uplink.
#[must_use]
pub fn compile_root_forward_rules(expected_ns_addr: u32) -> Vec<RootForwardRule> {
    let mut compiled = Vec::new();
    compiled.push(RootForwardRule::DropIpv6);
    compiled.push(RootForwardRule::DropSourceMismatch(expected_ns_addr));
    compiled.push(RootForwardRule::DropFibLocal);
    let platform_deny = PLATFORM_DENY_IPV4;
    push_root_drop_cidrs(&mut compiled, platform_deny);
    compiled.push(RootForwardRule::AcceptAll);
    compiled
}

/// First-match semantics of compiled root-namespace FORWARD rules.
#[must_use]
pub fn eval_root_forward_rules(
    rules: &[RootForwardRule],
    is_ipv6: bool,
    saddr: u32,
    is_fib_local: bool,
    daddr: u32,
) -> crate::egress::FirewallVerdict {
    if rules.is_empty() {
        return crate::egress::FirewallVerdict::Drop;
    }
    let mut i = 0;
    while i < rules.len() {
        let rule = rules[i];
        match rule {
            RootForwardRule::DropIpv6 => {
                if is_ipv6 {
                    return crate::egress::FirewallVerdict::Drop;
                }
            }
            RootForwardRule::DropSourceMismatch(expected_ns_addr) => {
                if saddr != expected_ns_addr {
                    return crate::egress::FirewallVerdict::Drop;
                }
            }
            RootForwardRule::DropFibLocal => {
                if is_fib_local {
                    return crate::egress::FirewallVerdict::Drop;
                }
            }
            RootForwardRule::DropIpv4Cidr(cidr) => {
                if cidr.contains(daddr) {
                    return crate::egress::FirewallVerdict::Drop;
                }
            }
            RootForwardRule::AcceptAll => {
                return crate::egress::FirewallVerdict::Accept;
            }
        }
        i += 1;
    }
    crate::egress::FirewallVerdict::Drop
}

/// Pure decision for the root-namespace FORWARD hook guarding one VM's uplink.
#[must_use]
pub fn eval_root_forward_guard(
    is_ipv6: bool,
    saddr: u32,
    expected_ns_addr: u32,
    is_fib_local: bool,
    daddr: u32,
) -> crate::egress::FirewallVerdict {
    let rules = compile_root_forward_rules(expected_ns_addr);
    eval_root_forward_rules(&rules, is_ipv6, saddr, is_fib_local, daddr)
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct UplinkPlan {
    pub root_interface: String,
    pub filter_table: String,
    pub nat_table: String,
    pub root_address: Ipv4Addr,
    pub namespace_address: Ipv4Addr,
    pub network: Ipv4Addr,
}

impl UplinkPlan {
    /// Derive bounded names and addresses from one deployment-scoped VM ID.
    /// # Errors
    /// Rejects malformed or exhausted IDs before any host effect.
    #[cfg(test)]
    pub fn new(id: &str) -> Result<Self, RuntimeError> {
        Self::for_slot(id, None)
    }

    pub(crate) fn for_slot(id: &str, slot: Option<&RuntimeHostSlot>) -> Result<Self, RuntimeError> {
        let mut parts = id.split('-');
        let (Some("vm"), Some(namespace), Some(number), None) =
            (parts.next(), parts.next(), parts.next(), parts.next())
        else {
            return Err(RuntimeError::InvalidId);
        };
        if namespace.len() != 16 || !namespace.bytes().all(|byte| byte.is_ascii_hexdigit()) {
            return Err(RuntimeError::InvalidId);
        }
        let parsed = number.parse::<u64>().map_err(|_| RuntimeError::InvalidId)?;
        if parsed.to_string() != number {
            return Err(RuntimeError::InvalidId);
        }
        let number = if let Some(slot) = slot {
            if slot.vm != parsed {
                return Err(RuntimeError::IdentityMismatch(
                    "physical slot permanent VM identity",
                ));
            }
            if slot.position > MAX_UPLINK_VM_NUMBER {
                return Err(RuntimeError::InvalidId);
            }
            slot.uplink_index
        } else {
            parsed
        };
        let network = uplink_subnet_base(number).ok_or(RuntimeError::InvalidId)?;
        let tag = format!("{}{:06x}", &namespace[..6], number);
        Ok(Self {
            root_interface: format!("sp{tag}"),
            filter_table: format!("spf{namespace}{number:06x}"),
            nat_table: format!("spn{namespace}{number:06x}"),
            root_address: Ipv4Addr::from(network + 1),
            namespace_address: Ipv4Addr::from(network + 2),
            network: Ipv4Addr::from(network),
        })
    }

    /// Evaluate the root-namespace FORWARD guard for a packet leaving this VM.
    #[must_use]
    pub(crate) fn permits_forward(
        &self,
        is_ipv6: bool,
        saddr: Ipv4Addr,
        is_fib_local: bool,
        daddr: Ipv4Addr,
    ) -> bool {
        eval_root_forward_guard(
            is_ipv6,
            u32::from(saddr),
            u32::from(self.namespace_address),
            is_fib_local,
            u32::from(daddr),
        ) == crate::egress::FirewallVerdict::Accept
    }

    /// Root namespace receives only the matching VM link. The INPUT hook
    /// protects all current and future host-local addresses, while the
    /// FORWARD hook protects other sandboxes and reserved destinations.
    #[must_use]
    pub fn root_firewall_script(&self) -> String {
        let mut script = format!(
            "add table inet {filter}\n\
             add chain inet {filter} prerouting {{ type filter hook prerouting priority -150; policy accept; }}\n\
             add rule inet {filter} prerouting iifname \"{iface}\" fib daddr type local drop\n\
             add chain inet {filter} input {{ type filter hook input priority -10; policy accept; }}\n\
             add chain inet {filter} forward {{ type filter hook forward priority -10; policy accept; }}\n\
             add rule inet {filter} input iifname \"{iface}\" drop\n",
            filter = self.filter_table,
            iface = self.root_interface,
        );
        let rules = compile_root_forward_rules(u32::from(self.namespace_address));
        for rule in &rules {
            match rule {
                RootForwardRule::DropIpv6 => {
                    let _ = writeln!(
                        script,
                        "add rule inet {} forward iifname \"{}\" meta nfproto ipv6 drop",
                        self.filter_table, self.root_interface,
                    );
                }
                RootForwardRule::DropSourceMismatch(expected) => {
                    let ns = Ipv4Addr::from(*expected);
                    let _ = writeln!(
                        script,
                        "add rule inet {} forward iifname \"{}\" ip saddr != {ns}/32 drop",
                        self.filter_table, self.root_interface,
                    );
                }
                RootForwardRule::DropFibLocal => {
                    let _ = writeln!(
                        script,
                        "add rule inet {} forward iifname \"{}\" fib daddr type local drop",
                        self.filter_table, self.root_interface,
                    );
                }
                RootForwardRule::DropIpv4Cidr(range) => {
                    let _ = writeln!(
                        script,
                        "add rule inet {} forward iifname \"{}\" ip daddr {range} drop",
                        self.filter_table, self.root_interface,
                    );
                }
                RootForwardRule::AcceptAll => {
                    let _ = writeln!(
                        script,
                        "add rule inet {} forward iifname \"{}\" accept",
                        self.filter_table, self.root_interface,
                    );
                }
            }
        }
        let _ = writeln!(
            script,
            "add rule inet {filter} forward oifname \"{iface}\" ct state established,related accept\n\
             add rule inet {filter} forward oifname \"{iface}\" drop\n\
             add table ip {nat}\n\
             add chain ip {nat} postrouting {{ type nat hook postrouting priority srcnat; policy accept; }}\n\
             add rule ip {nat} postrouting iifname \"{iface}\" ip saddr {ns}/32 masquerade",
            filter = self.filter_table,
            iface = self.root_interface,
            nat = self.nat_table,
            ns = self.namespace_address,
        );
        script
    }

    #[must_use]
    pub fn namespace_nat_script() -> &'static str {
        "add table ip sandproof_uplink\n\
         add chain ip sandproof_uplink postrouting { type nat hook postrouting priority srcnat; policy accept; }\n\
         add rule ip sandproof_uplink postrouting iifname \"tap0\" oifname \"uplink0\" masquerade\n"
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct UplinkIntent {
    resource_id: String,
    #[serde(default)]
    host_slot: Option<RuntimeHostSlot>,
    plan: UplinkPlan,
    policy: NetworkPolicy,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct UplinkPrepared {
    intent: UplinkIntent,
    namespace_inode: u64,
    root_ifindex: u64,
    host_addresses: Vec<Ipv4Addr>,
    root_filter: Value,
    root_nat: Value,
    namespace_nat: Value,
    staged_policy: Value,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct UplinkAborted {
    resource_id: String,
    #[serde(default)]
    host_slot: Option<RuntimeHostSlot>,
    policy: NetworkPolicy,
    namespace_inode: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UplinkState {
    Active(u64),
    Staged,
}

fn output(operation: &'static str, program: &str, args: &[&str]) -> Result<Vec<u8>, RuntimeError> {
    crate::linux::helper_gate::helper_output(None, None, operation, program, args, None)
}

#[cfg(test)]
fn root_nft_script(operation: &'static str, script: &str) -> Result<(), RuntimeError> {
    crate::linux::helper_gate::helper_output(
        None,
        None,
        operation,
        "/usr/sbin/nft",
        &["-f", "-"],
        Some(script),
    )
    .map(|_| ())
}

fn nft_table(
    runtime: &Runtime,
    namespace: Option<&str>,
    family: &str,
    table: &str,
) -> Result<Value, RuntimeError> {
    let bytes = match namespace {
        Some(id) => runtime.run_nft_in_namespace(
            id,
            "observe namespace nft table",
            &["-j", "list", "table", family, table],
            None,
        )?,
        None => output(
            "observe root nft table",
            "/usr/sbin/nft",
            &["-j", "list", "table", family, table],
        )?,
    };
    let mut value: Value = serde_json::from_slice(&bytes)?;
    let entries = value
        .get_mut("nftables")
        .and_then(Value::as_array_mut)
        .ok_or(RuntimeError::Protocol("nft table JSON"))?;
    if entries
        .first()
        .is_some_and(|entry| entry.get("metainfo").is_some())
    {
        entries.remove(0);
    }
    if entries.is_empty() {
        return Err(RuntimeError::Protocol("empty nft table"));
    }
    Ok(value)
}

fn nft_chain(runtime: &Runtime, namespace: &str, chain: &str) -> Result<Value, RuntimeError> {
    let bytes = runtime.run_nft_in_namespace(
        namespace,
        "observe guest gate",
        &["-j", "list", "chain", "inet", "sandproof_guard", chain],
        None,
    )?;
    let mut value: Value = serde_json::from_slice(&bytes)?;
    let entries = value
        .get_mut("nftables")
        .and_then(Value::as_array_mut)
        .ok_or(RuntimeError::Protocol("nft chain JSON"))?;
    if entries
        .first()
        .is_some_and(|entry| entry.get("metainfo").is_some())
    {
        entries.remove(0);
    }
    Ok(value)
}

fn root_ifindex(name: &str) -> Result<u64, RuntimeError> {
    let bytes = output(
        "observe root uplink",
        "/usr/bin/ip",
        &["-j", "link", "show", "dev", name],
    )?;
    let value: Value = serde_json::from_slice(&bytes)?;
    value[0]["ifindex"]
        .as_u64()
        .filter(|index| *index != 0)
        .ok_or(RuntimeError::Protocol("uplink ifindex"))
}

fn exact_interface_address(
    runtime: &Runtime,
    namespace: Option<&str>,
    interface: &str,
    address: Ipv4Addr,
) -> Result<bool, RuntimeError> {
    let bytes = match namespace {
        Some(id) => runtime.read_host_helper(
            "observe namespace uplink address",
            "/usr/bin/ip",
            &[
                "netns",
                "exec",
                id,
                "/usr/bin/ip",
                "-j",
                "-4",
                "addr",
                "show",
                "dev",
                interface,
            ],
        )?,
        None => runtime.read_host_helper(
            "observe root uplink address",
            "/usr/bin/ip",
            &["-j", "-4", "addr", "show", "dev", interface],
        )?,
    };
    let value: Value = serde_json::from_slice(&bytes)?;
    let entries = value
        .as_array()
        .ok_or(RuntimeError::Protocol("uplink address JSON"))?;
    let Some(link) = entries.first() else {
        return Ok(false);
    };
    let Some(addresses) = link["addr_info"].as_array() else {
        return Ok(false);
    };
    Ok(entries.len() == 1
        && link["ifname"] == interface
        && link["flags"]
            .as_array()
            .is_some_and(|flags| flags.iter().any(|flag| flag == "UP"))
        && addresses.len() == 1
        && addresses[0]["local"] == address.to_string()
        && addresses[0]["prefixlen"] == 30)
}

fn exact_namespace_default(
    runtime: &Runtime,
    id: &str,
    gateway: Ipv4Addr,
) -> Result<bool, RuntimeError> {
    let bytes = runtime.read_host_helper(
        "observe namespace default route",
        "/usr/bin/ip",
        &[
            "netns",
            "exec",
            id,
            "/usr/bin/ip",
            "-j",
            "-4",
            "route",
            "show",
            "default",
        ],
    )?;
    let value: Value = serde_json::from_slice(&bytes)?;
    let routes = value
        .as_array()
        .ok_or(RuntimeError::Protocol("uplink route JSON"))?;
    Ok(routes.len() == 1
        && routes[0]["dst"] == "default"
        && routes[0]["gateway"] == gateway.to_string()
        && routes[0]["dev"] == "uplink0")
}

const NLMSG_HDRLEN: usize = 16;
const NLA_HDRLEN: usize = 4;
const NFGENMSG_LEN: usize = 4;

const NLMSG_NOOP: u16 = 1;
const NLMSG_ERROR: u16 = 2;
const NLMSG_DONE: u16 = 3;

const NLM_F_REQUEST: u16 = 0x0001;
const NLM_F_DUMP_INTR: u16 = 0x0010;
const NLM_F_DUMP: u16 = 0x0300;

const NLA_TYPE_MASK: u16 = 0x3fff;

const NFT_MSG_NEWTABLE: u16 = 10 << 8;
const NFT_MSG_GETTABLE: u16 = (10 << 8) | 1;
const NFTA_TABLE_NAME: u16 = 1;

const IPCTNL_MSG_CT_NEW: u16 = 1 << 8;
const IPCTNL_MSG_CT_GET: u16 = (1 << 8) | 1;
const CTA_TUPLE_ORIG: u16 = 1;
const CTA_TUPLE_REPLY: u16 = 2;
const CTA_TUPLE_IP: u16 = 1;
const CTA_IP_V4_SRC: u16 = 1;
const CTA_IP_V4_DST: u16 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NetlinkControl {
    Continue,
    Done,
}

fn align4(len: usize) -> Result<usize, RuntimeError> {
    len.checked_add(3)
        .map(|aligned| aligned & !3)
        .ok_or(RuntimeError::Protocol("netlink length overflow"))
}

fn build_nfnetlink_dump_request(msg_type: u16, family: u8, seq: u32) -> [u8; 20] {
    let mut buf = [0u8; 20];
    buf[0..4].copy_from_slice(&20u32.to_ne_bytes());
    buf[4..6].copy_from_slice(&msg_type.to_ne_bytes());
    buf[6..8].copy_from_slice(&(NLM_F_REQUEST | NLM_F_DUMP).to_ne_bytes());
    buf[8..12].copy_from_slice(&seq.to_ne_bytes());
    buf[12..16].copy_from_slice(&0u32.to_ne_bytes());
    buf[16] = family;
    buf[17] = 0;
    buf[18..20].copy_from_slice(&0u16.to_ne_bytes());
    buf
}

fn parse_nlmsg_batch(
    frame: &[u8],
    expected_msg_type: u16,
    mut on_message: impl FnMut(&[u8]) -> Result<bool, RuntimeError>,
) -> Result<(NetlinkControl, bool), RuntimeError> {
    if frame.is_empty() {
        return Err(RuntimeError::Protocol("empty netlink frame"));
    }
    let mut offset = 0usize;
    while offset < frame.len() {
        let rest = &frame[offset..];
        if rest.len() < NLMSG_HDRLEN {
            return Err(RuntimeError::Protocol("truncated netlink header"));
        }
        let nlmsg_len = usize::try_from(u32::from_ne_bytes([rest[0], rest[1], rest[2], rest[3]]))
            .map_err(|_| RuntimeError::Protocol("netlink message length"))?;
        let nlmsg_type = u16::from_ne_bytes([rest[4], rest[5]]);
        let nlmsg_flags = u16::from_ne_bytes([rest[6], rest[7]]);
        if nlmsg_flags & NLM_F_DUMP_INTR != 0 {
            return Err(RuntimeError::Protocol("netlink dump interrupted"));
        }
        if nlmsg_len < NLMSG_HDRLEN || nlmsg_len > rest.len() {
            return Err(RuntimeError::Protocol("malformed netlink message length"));
        }
        let payload = &rest[NLMSG_HDRLEN..nlmsg_len];
        match nlmsg_type {
            NLMSG_NOOP => {}
            NLMSG_ERROR => {
                if payload.len() < 4 {
                    return Err(RuntimeError::Protocol("truncated netlink error"));
                }
                let err = i32::from_ne_bytes([payload[0], payload[1], payload[2], payload[3]]);
                if err != 0 {
                    return Err(RuntimeError::Protocol("netlink error response"));
                }
            }
            NLMSG_DONE => {
                if !payload.is_empty() {
                    if payload.len() < 4 {
                        return Err(RuntimeError::Protocol("truncated netlink done"));
                    }
                    let err = i32::from_ne_bytes([payload[0], payload[1], payload[2], payload[3]]);
                    if err != 0 {
                        return Err(RuntimeError::Protocol("netlink dump error"));
                    }
                }
                return Ok((NetlinkControl::Done, false));
            }
            msg_type if msg_type == expected_msg_type && on_message(payload)? => {
                return Ok((NetlinkControl::Done, true));
            }
            _ => {}
        }
        let step = align4(nlmsg_len)?;
        offset = offset.saturating_add(step);
    }
    Ok((NetlinkControl::Continue, false))
}

fn walk_nlattrs<'a>(
    attrs: &'a [u8],
    mut visitor: impl FnMut(u16, &'a [u8]) -> Result<bool, RuntimeError>,
) -> Result<bool, RuntimeError> {
    let mut offset = 0usize;
    while offset < attrs.len() {
        let rest = &attrs[offset..];
        if rest.len() < NLA_HDRLEN {
            return Err(RuntimeError::Protocol("truncated netlink attribute header"));
        }
        let nla_len = usize::from(u16::from_ne_bytes([rest[0], rest[1]]));
        let nla_type = u16::from_ne_bytes([rest[2], rest[3]]) & NLA_TYPE_MASK;
        if nla_len < NLA_HDRLEN || nla_len > rest.len() {
            return Err(RuntimeError::Protocol("malformed netlink attribute length"));
        }
        let value = &rest[NLA_HDRLEN..nla_len];
        if visitor(nla_type, value)? {
            return Ok(true);
        }
        let step = align4(nla_len)?;
        offset = offset.saturating_add(step);
    }
    Ok(false)
}

fn nfproto_name(family: u8) -> Option<&'static str> {
    match family {
        1 => Some("inet"),
        2 => Some("ip"),
        3 => Some("arp"),
        7 => Some("bridge"),
        10 => Some("ip6"),
        _ => None,
    }
}

fn parse_nft_tables_frame(
    frame: &[u8],
    targets: &[(&str, &str)],
    matched: &mut [bool],
) -> Result<NetlinkControl, RuntimeError> {
    let (control, _) = parse_nlmsg_batch(frame, NFT_MSG_NEWTABLE, |payload| {
        if payload.len() < NFGENMSG_LEN {
            return Err(RuntimeError::Protocol("truncated nft nfgenmsg"));
        }
        let family = nfproto_name(payload[0]);
        let mut table_name: Option<&str> = None;
        walk_nlattrs(&payload[NFGENMSG_LEN..], |attr_type, value| {
            if attr_type == NFTA_TABLE_NAME {
                let raw = std::str::from_utf8(value)
                    .map_err(|_| RuntimeError::Protocol("non-utf8 nft table name"))?
                    .trim_end_matches('\0');
                if raw.is_empty() || raw.contains('\0') {
                    return Err(RuntimeError::Protocol("invalid nft table name"));
                }
                table_name = Some(raw);
            }
            Ok(false)
        })?;
        let table_name =
            table_name.ok_or(RuntimeError::Protocol("missing nft table name attribute"))?;
        if let Some(family_name) = family {
            for (idx, &(target_family, target_table)) in targets.iter().enumerate() {
                if target_family == family_name && target_table == table_name {
                    matched[idx] = true;
                }
            }
        }
        Ok(false)
    })?;
    Ok(control)
}

fn parse_conntrack_frame(
    frame: &[u8],
    targets: &[Ipv4Addr],
) -> Result<(NetlinkControl, bool), RuntimeError> {
    parse_nlmsg_batch(frame, IPCTNL_MSG_CT_NEW, |payload| {
        if payload.len() < NFGENMSG_LEN {
            return Err(RuntimeError::Protocol("truncated conntrack nfgenmsg"));
        }
        let mut found = false;
        walk_nlattrs(&payload[NFGENMSG_LEN..], |top_type, top_value| {
            if top_type == CTA_TUPLE_ORIG || top_type == CTA_TUPLE_REPLY {
                let hit = walk_nlattrs(top_value, |tuple_type, tuple_value| {
                    if tuple_type == CTA_TUPLE_IP {
                        return walk_nlattrs(tuple_value, |ip_type, ip_value| {
                            if ip_type == CTA_IP_V4_SRC || ip_type == CTA_IP_V4_DST {
                                let octets: [u8; 4] = ip_value.try_into().map_err(|_| {
                                    RuntimeError::Protocol("invalid conntrack ipv4 attr")
                                })?;
                                let addr = Ipv4Addr::from(octets);
                                if targets.contains(&addr) {
                                    return Ok(true);
                                }
                            }
                            Ok(false)
                        });
                    }
                    Ok(false)
                })?;
                if hit {
                    found = true;
                    return Ok(true);
                }
            }
            Ok(false)
        })?;
        Ok(found)
    })
}

fn disable_netns_interface_ipv6(netns_id: &str, iface: &str) -> Result<(), RuntimeError> {
    let netns_path = format!("/run/netns/{netns_id}");
    let sysctl_path = format!("/proc/sys/net/ipv6/conf/{iface}/disable_ipv6");
    let netns_file = std::fs::File::open(&netns_path)?;
    let handle = std::thread::Builder::new()
        .name("netns-ipv6-disable".to_owned())
        .spawn(move || -> Result<(), RuntimeError> {
            use rustix::fd::AsFd as _;
            rustix::thread::move_into_link_name_space(
                netns_file.as_fd(),
                Some(rustix::thread::LinkNameSpaceType::Network),
            )
            .map_err(std::io::Error::from)?;
            match std::fs::write(&sysctl_path, b"1\n") {
                Ok(()) => {}
                Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(()),
                Err(err) => return Err(RuntimeError::Io(err)),
            }
            let readback = std::fs::read_to_string(&sysctl_path)?;
            if readback.trim() != "1" {
                return Err(RuntimeError::Protocol(
                    "failed to verify disable_ipv6=1 inside network namespace",
                ));
            }
            Ok(())
        })?;
    handle
        .join()
        .map_err(|_| RuntimeError::Protocol("netns disable_ipv6 worker panicked"))?
}

fn netlink_netfilter_dump(
    request: &[u8; 20],
    recv_buf_size: Option<usize>,
    mut on_frame: impl FnMut(&[u8]) -> Result<NetlinkControl, RuntimeError>,
) -> Result<(), RuntimeError> {
    let sock = rustix::net::socket_with(
        rustix::net::AddressFamily::NETLINK,
        rustix::net::SocketType::RAW,
        rustix::net::SocketFlags::CLOEXEC,
        Some(rustix::net::netlink::NETFILTER),
    )
    .map_err(std::io::Error::from)?;
    if let Some(size) = recv_buf_size {
        let _ = rustix::net::sockopt::set_socket_recv_buffer_size(&sock, size);
    }
    rustix::net::sockopt::set_socket_timeout(
        &sock,
        rustix::net::sockopt::Timeout::Recv,
        Some(Duration::from_secs(5)),
    )
    .map_err(std::io::Error::from)?;
    rustix::net::bind(&sock, &rustix::net::netlink::SocketAddrNetlink::new(0, 0))
        .map_err(std::io::Error::from)?;
    let sent = loop {
        match rustix::net::send(&sock, request, rustix::net::SendFlags::empty()) {
            Ok(sent) => break sent,
            Err(rustix::io::Errno::INTR) => {}
            Err(err) => return Err(std::io::Error::from(err).into()),
        }
    };
    if sent != request.len() {
        return Err(RuntimeError::Protocol("short netlink request send"));
    }
    let mut buf = vec![0u8; 32 * 1024];
    loop {
        let (read_len, wire_len) =
            match rustix::net::recv(&sock, &mut buf, rustix::net::RecvFlags::TRUNC) {
                Ok(lengths) => lengths,
                Err(rustix::io::Errno::INTR) => continue,
                Err(err) => return Err(std::io::Error::from(err).into()),
            };
        if read_len == 0 || wire_len > buf.len() {
            return Err(RuntimeError::Protocol("netlink recv truncated or empty"));
        }
        match on_frame(&buf[..read_len])? {
            NetlinkControl::Continue => {}
            NetlinkControl::Done => return Ok(()),
        }
    }
}

fn present_root_tables_netlink<'a>(
    targets: &[(&'a str, &'a str)],
) -> Result<Vec<(&'a str, &'a str)>, RuntimeError> {
    let request = build_nfnetlink_dump_request(NFT_MSG_GETTABLE, 0, 1);
    let mut matched = vec![false; targets.len()];
    netlink_netfilter_dump(&request, None, |frame| {
        parse_nft_tables_frame(frame, targets, &mut matched)
    })?;
    Ok(targets
        .iter()
        .copied()
        .zip(matched)
        .filter_map(|(target, hit)| hit.then_some(target))
        .collect())
}

fn netlink_conntrack_contains_any(targets: &[Ipv4Addr]) -> Result<bool, RuntimeError> {
    let request = build_nfnetlink_dump_request(IPCTNL_MSG_CT_GET, 2, 1);
    let mut found = false;
    netlink_netfilter_dump(&request, Some(1 << 20), |frame| {
        let (control, hit) = parse_conntrack_frame(frame, targets)?;
        if hit {
            found = true;
        }
        Ok(control)
    })?;
    Ok(found)
}

fn is_safe_sysfs_net_name(name: &str) -> bool {
    !name.is_empty()
        && name.is_ascii()
        && !name.contains('/')
        && !name.contains('.')
        && !name.contains('\0')
}

fn root_link_exists(name: &str) -> Result<bool, RuntimeError> {
    if is_safe_sysfs_net_name(name) && std::path::Path::new("/sys/class/net").is_dir() {
        match fs::symlink_metadata(std::path::Path::new("/sys/class/net").join(name)) {
            Ok(_) => return Ok(true),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(false),
            Err(_) => {}
        }
    }
    let bytes = output("list root links", "/usr/bin/ip", &["-j", "link", "show"])?;
    let links: Value = serde_json::from_slice(&bytes)?;
    Ok(links
        .as_array()
        .ok_or(RuntimeError::Protocol("root link JSON"))?
        .iter()
        .any(|link| link["ifname"] == name))
}

fn present_root_tables<'a>(
    targets: &[(&'a str, &'a str)],
) -> Result<Vec<(&'a str, &'a str)>, RuntimeError> {
    if let Ok(found) = present_root_tables_netlink(targets) {
        return Ok(found);
    }
    let bytes = output(
        "list root nft tables",
        "/usr/sbin/nft",
        &["-j", "list", "tables"],
    )?;
    let value: Value = serde_json::from_slice(&bytes)?;
    let entries = value["nftables"]
        .as_array()
        .ok_or(RuntimeError::Protocol("root table JSON"))?;
    Ok(targets
        .iter()
        .copied()
        .filter(|(family, table)| {
            entries.iter().any(|entry| {
                entry["table"]["family"] == *family && entry["table"]["name"] == *table
            })
        })
        .collect())
}

#[cfg(test)]
fn root_table_exists(family: &str, table: &str) -> Result<bool, RuntimeError> {
    Ok(!present_root_tables(&[(family, table)])?.is_empty())
}

fn namespace_link_exists(runtime: &Runtime, id: &str, name: &str) -> Result<bool, RuntimeError> {
    let bytes = runtime.read_host_helper(
        "list namespace links",
        "/usr/bin/ip",
        &["netns", "exec", id, "/usr/bin/ip", "-j", "link", "show"],
    )?;
    let value: Value = serde_json::from_slice(&bytes)?;
    Ok(value
        .as_array()
        .ok_or(RuntimeError::Protocol("namespace link JSON"))?
        .iter()
        .any(|link| link["ifname"] == name))
}

fn namespace_nft_object_exists(
    runtime: &Runtime,
    id: &str,
    object: &str,
    family: &str,
    table: &str,
    name: Option<&str>,
) -> Result<bool, RuntimeError> {
    let bytes = runtime.run_nft_in_namespace(
        id,
        "list namespace nft objects",
        &["-j", "list", object],
        None,
    )?;
    let value: Value = serde_json::from_slice(&bytes)?;
    Ok(value["nftables"]
        .as_array()
        .ok_or(RuntimeError::Protocol("namespace nft JSON"))?
        .iter()
        .any(|entry| {
            let item = &entry[if object == "tables" { "table" } else { "chain" }];
            item["family"] == family
                && item["table"].as_str().is_none_or(|value| value == table)
                && (object == "tables" && item["name"] == table
                    || object == "chains"
                        && item["table"] == table
                        && item["name"] == name.unwrap_or(""))
        }))
}

fn record_exists(path: &std::path::Path) -> Result<bool, RuntimeError> {
    match fs::symlink_metadata(path) {
        Ok(metadata) if metadata.is_file() && metadata.uid() == 0 => Ok(true),
        Ok(_) => Err(RuntimeError::IdentityMismatch("uplink record type")),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(error) => Err(error.into()),
    }
}

fn host_ipv4_addresses() -> Result<Vec<Ipv4Addr>, RuntimeError> {
    let bytes = output(
        "enumerate host IPv4",
        "/usr/bin/ip",
        &["-j", "-4", "addr", "show"],
    )?;
    let value: Value = serde_json::from_slice(&bytes)?;
    let interfaces = value
        .as_array()
        .ok_or(RuntimeError::Protocol("host address JSON"))?;
    let mut addresses = BTreeSet::new();
    for interface in interfaces {
        if let Some(entries) = interface["addr_info"].as_array() {
            for address in entries {
                let address = address["local"]
                    .as_str()
                    .ok_or(RuntimeError::Protocol("host IPv4 address"))?
                    .parse()
                    .map_err(|_| RuntimeError::Protocol("invalid host IPv4 address"))?;
                addresses.insert(address);
            }
        }
    }
    if addresses.is_empty() {
        return Err(RuntimeError::InvalidConfiguration("no host IPv4 addresses"));
    }
    Ok(addresses.into_iter().collect())
}

fn root_forwarding_enabled() -> Result<bool, RuntimeError> {
    Ok(fs::read_to_string("/proc/sys/net/ipv4/ip_forward")?.trim() == "1")
}

fn namespace_forwarding_enabled(runtime: &Runtime, id: &str) -> Result<bool, RuntimeError> {
    Ok(String::from_utf8(runtime.read_host_helper(
        "observe namespace forwarding",
        "/usr/bin/ip",
        &[
            "netns",
            "exec",
            id,
            "/usr/sbin/sysctl",
            "-n",
            "net.ipv4.ip_forward",
        ],
    )?)
    .map_err(|_| RuntimeError::Protocol("namespace forwarding output"))?
    .trim()
        == "1")
}

fn gate_is_active(runtime: &Runtime, id: &str) -> Result<bool, RuntimeError> {
    let value = nft_chain(runtime, id, "guest_out")?;
    let entries = value["nftables"]
        .as_array()
        .ok_or(RuntimeError::Protocol("guest gate JSON"))?;
    if entries.len() == 3 {
        // The old exact deny guard remains. The existing strict observer
        // checks its complete contents before a staged failure is returned.
        return Ok(false);
    }
    if entries.len() != 4 {
        return Err(RuntimeError::IdentityMismatch(
            "unexpected guest gate length",
        ));
    }
    let first = &entries[1]["rule"]["expr"];
    let middle = &entries[2]["rule"]["expr"];
    let last = &entries[3]["rule"]["expr"];
    let tap_match =
        serde_json::json!({"match":{"op":"==","left":{"meta":{"key":"iifname"}},"right":"tap0"}});
    if first
        != &serde_json::json!([tap_match.clone(), {"match":{"op":"in","left":{"ct":{"key":"state"}},"right":["established","related"]}}, {"accept":null}])
        || middle != &serde_json::json!([tap_match.clone(), {"jump":{"target":"guest_policy"}}])
        || last != &serde_json::json!([tap_match, {"drop":null}])
    {
        return Err(RuntimeError::IdentityMismatch("guest policy gate"));
    }
    Ok(true)
}

fn conntrack_filters(plan: &UplinkPlan) -> Vec<(&'static str, String)> {
    [plan.root_address, plan.namespace_address]
        .into_iter()
        .flat_map(|address| {
            ["--orig-src", "--orig-dst", "--reply-src", "--reply-dst"]
                .into_iter()
                .map(move |field| (field, address.to_string()))
        })
        .collect()
}

fn conntrack_dump_args<'a>(filter: Option<(&'a str, &'a str)>) -> Vec<&'a str> {
    // conntrack-tools calls its listing command --dump (-L), not --list.
    // Initial inventory and exact retirement reads share this argument builder.
    let mut arguments = vec!["--dump", "--family", "ipv4"];
    if let Some((field, address)) = filter {
        arguments.extend([field, address]);
    }
    arguments
}

fn conntrack_matching(field: &str, address: &str) -> Result<Vec<u8>, RuntimeError> {
    crate::linux::check_trusted_path(std::path::Path::new("/usr/sbin/conntrack"))?;
    output(
        "observe exact retired conntrack",
        "/usr/sbin/conntrack",
        &conntrack_dump_args(Some((field, address))),
    )
}

fn require_empty_bounded_inventory(
    namespace: &str,
    links: &Value,
    tables: &Value,
) -> Result<(), RuntimeError> {
    let prefix = format!("sp{}", &namespace[..6]);
    for link in links
        .as_array()
        .ok_or(RuntimeError::Protocol("bounded root link inventory"))?
    {
        let name = link["ifname"]
            .as_str()
            .ok_or(RuntimeError::Protocol("bounded root interface name"))?;
        if name.starts_with(&prefix) {
            return Err(RuntimeError::IdentityMismatch(
                "bounded deployment root link residue",
            ));
        }
    }
    let prefixes = [format!("spf{namespace}"), format!("spn{namespace}")];
    for entry in tables["nftables"]
        .as_array()
        .ok_or(RuntimeError::Protocol("bounded root nft inventory"))?
    {
        if entry.get("metainfo").is_some() {
            continue;
        }
        let name = entry["table"]["name"]
            .as_str()
            .ok_or(RuntimeError::Protocol("bounded root nft table name"))?;
        if prefixes.iter().any(|prefix| name.starts_with(prefix)) {
            return Err(RuntimeError::IdentityMismatch(
                "bounded deployment root table residue",
            ));
        }
    }
    Ok(())
}

fn require_empty_address_pool(
    addresses: &Value,
    uplink_base: u64,
    max_positions: u64,
) -> Result<(), RuntimeError> {
    let start = u64::from(UPLINK_POOL_START) + uplink_base * 4;
    let end = start + max_positions * 4;
    for interface in addresses
        .as_array()
        .ok_or(RuntimeError::Protocol("bounded root address inventory"))?
    {
        for address in interface["addr_info"]
            .as_array()
            .ok_or(RuntimeError::Protocol("bounded root addresses"))?
        {
            if address["family"] != "inet" {
                return Err(RuntimeError::Protocol("unexpected root address family"));
            }
            let local = address["local"]
                .as_str()
                .ok_or(RuntimeError::Protocol("missing root IPv4 address"))?;
            let local = local
                .parse::<Ipv4Addr>()
                .map_err(|_| RuntimeError::Protocol("invalid root IPv4 address"))?;
            let prefix = address["prefixlen"]
                .as_u64()
                .filter(|prefix| *prefix <= 32)
                .ok_or(RuntimeError::Protocol("invalid root IPv4 prefix"))?;
            let mask = if prefix == 0 {
                0
            } else {
                u32::MAX << (32 - prefix)
            };
            let network_start = u64::from(u32::from(local) & mask);
            let network_end = network_start + (1_u64 << (32 - prefix));
            if network_start < end && network_end > start {
                return Err(RuntimeError::IdentityMismatch(
                    "bounded address pool overlaps an existing root subnet",
                ));
            }
        }
    }
    Ok(())
}

fn require_empty_conntrack_pool(
    flows: &[u8],
    uplink_base: u64,
    max_positions: u64,
) -> Result<(), RuntimeError> {
    let text = std::str::from_utf8(flows)
        .map_err(|_| RuntimeError::Protocol("conntrack inventory encoding"))?;
    let start = u64::from(UPLINK_POOL_START) + uplink_base * 4;
    let end = start + max_positions * 4;
    for line in text.lines().filter(|line| !line.trim().is_empty()) {
        let mut addresses = 0;
        for token in line.split_whitespace() {
            if let Some(address) = token
                .strip_prefix("src=")
                .or_else(|| token.strip_prefix("dst="))
            {
                let address = address
                    .parse::<Ipv4Addr>()
                    .map_err(|_| RuntimeError::Protocol("conntrack IPv4 tuple"))?;
                let number = u64::from(u32::from(address));
                if number >= start && number < end {
                    return Err(RuntimeError::IdentityMismatch(
                        "bounded address pool has conntrack residue",
                    ));
                }
                addresses += 1;
            }
        }
        if addresses != 4 {
            return Err(RuntimeError::Protocol(
                "conntrack original/reply tuple missing",
            ));
        }
    }
    Ok(())
}

fn conntrack_text_contains_any(flows: &[u8], targets: &[Ipv4Addr]) -> Result<bool, RuntimeError> {
    let text = std::str::from_utf8(flows)
        .map_err(|_| RuntimeError::Protocol("conntrack inventory encoding"))?;
    let mut found = false;
    for line in text.lines().filter(|line| !line.trim().is_empty()) {
        let mut addresses = 0;
        for token in line.split_whitespace() {
            if let Some(address) = token
                .strip_prefix("src=")
                .or_else(|| token.strip_prefix("dst="))
            {
                let address = address
                    .parse::<Ipv4Addr>()
                    .map_err(|_| RuntimeError::Protocol("conntrack IPv4 tuple"))?;
                if targets.contains(&address) {
                    found = true;
                }
                addresses += 1;
            }
        }
        if addresses != 4 {
            return Err(RuntimeError::Protocol(
                "conntrack original/reply tuple missing",
            ));
        }
    }
    Ok(found)
}

impl Runtime {
    /// Validate an explicitly enabled deployment before accepting any reusable
    /// position. Inventories are read-only and unknown output fails closed.
    /// # Errors
    /// Refuses deployment uplink names or flows using its configured pool.
    pub fn verify_bounded_host_empty(
        namespace: &str,
        uplink_base: u64,
        max_positions: u64,
    ) -> Result<(), RuntimeError> {
        if namespace.len() != 16
            || !namespace
                .bytes()
                .all(|byte| byte.is_ascii_hexdigit() && !byte.is_ascii_uppercase())
            || max_positions == 0
            || uplink_base
                .checked_add(max_positions)
                .is_none_or(|end| end > MAX_UPLINK_VM_NUMBER + 1)
        {
            return Err(RuntimeError::InvalidConfiguration(
                "bounded uplink namespace or position count",
            ));
        }
        for binary in ["/usr/bin/ip", "/usr/sbin/nft", "/usr/sbin/conntrack"] {
            crate::linux::check_trusted_path(std::path::Path::new(binary))?;
        }
        let links: Value = serde_json::from_slice(&output(
            "bounded root link inventory",
            "/usr/bin/ip",
            &["-j", "link", "show"],
        )?)?;
        let tables: Value = serde_json::from_slice(&output(
            "bounded root nft inventory",
            "/usr/sbin/nft",
            &["-j", "list", "tables"],
        )?)?;
        require_empty_bounded_inventory(namespace, &links, &tables)?;
        let addresses: Value = serde_json::from_slice(&output(
            "bounded root address inventory",
            "/usr/bin/ip",
            &["-j", "-4", "addr", "show"],
        )?)?;
        require_empty_address_pool(&addresses, uplink_base, max_positions)?;
        let flows = output(
            "bounded conntrack inventory",
            "/usr/sbin/conntrack",
            &conntrack_dump_args(None),
        )?;
        require_empty_conntrack_pool(&flows, uplink_base, max_positions)
    }

    pub(crate) fn validate_retirement_uplink_intent(&self, id: &str) -> Result<bool, RuntimeError> {
        if !self.uplink_intent_exists(id)? {
            return Ok(false);
        }
        let intent: UplinkIntent =
            read_trusted_record(&self.uplink_claim(id).join("uplink-intent.json"))?;
        if intent.resource_id != id
            || intent.host_slot != self.config.host_slot
            || intent.plan != self.uplink_plan(id)?
        {
            return Err(RuntimeError::IdentityMismatch("retirement uplink intent"));
        }
        Ok(true)
    }

    pub(crate) fn require_retired_conntrack_absent(&self, id: &str) -> Result<(), RuntimeError> {
        let plan = self.uplink_plan(id)?;
        let targets = [plan.root_address, plan.namespace_address];
        match netlink_conntrack_contains_any(&targets) {
            Ok(true) => {
                return Err(RuntimeError::IdentityMismatch(
                    "retired physical address still has conntrack state",
                ));
            }
            Ok(false) => return Ok(()),
            Err(_) => {}
        }
        crate::linux::check_trusted_path(std::path::Path::new("/usr/sbin/conntrack"))?;
        let flows = output(
            "observe retired conntrack",
            "/usr/sbin/conntrack",
            &conntrack_dump_args(None),
        )?;
        if conntrack_text_contains_any(&flows, &targets)? {
            return Err(RuntimeError::IdentityMismatch(
                "retired physical address still has conntrack state",
            ));
        }
        Ok(())
    }

    pub(crate) fn purge_retired_conntrack(
        &self,
        id: &str,
        gate: Option<&crate::RuntimeHelperGuard>,
    ) -> Result<(), RuntimeError> {
        let plan = self.uplink_plan(id)?;
        // Caller has already checked the exact stopped process, absent jail,
        // namespace, cgroup, root link/tables, manifest and physical binding.
        // Never flush the shared table or delete unrelated addresses.
        for (field, address) in conntrack_filters(&plan) {
            if !conntrack_matching(field, &address)?.is_empty() {
                crate::linux::helper_gate::helper_output(
                    gate,
                    self.config.host_slot.as_ref(),
                    "delete exact retired conntrack",
                    "/usr/sbin/conntrack",
                    &["-D", "--family", "ipv4", field, &address],
                    None,
                )?;
            }
        }
        self.require_retired_conntrack_absent(id)
    }

    pub(crate) fn uplink_plan(&self, id: &str) -> Result<UplinkPlan, RuntimeError> {
        UplinkPlan::for_slot(id, self.config.host_slot.as_ref())
    }

    fn uplink_claim(&self, id: &str) -> std::path::PathBuf {
        self.config.chroot_base.join(".claims").join(id)
    }

    pub(crate) fn uplink_intent_exists(&self, id: &str) -> Result<bool, RuntimeError> {
        self.validate_network_id(id)?;
        record_exists(&self.uplink_claim(id).join("uplink-intent.json"))
    }

    /// Observe the recorded public policy or the still-closed private gate.
    /// # Errors
    /// Rejects a missing, changed or foreign network record.
    pub fn observe_recorded_network(&self, id: &str) -> Result<u64, RuntimeError> {
        if self.uplink_intent_exists(id)? {
            let intent: UplinkIntent =
                read_trusted_record(&self.uplink_claim(id).join("uplink-intent.json"))?;
            if intent.resource_id != id
                || intent.host_slot != self.config.host_slot
                || intent.plan != self.uplink_plan(id)?
            {
                return Err(RuntimeError::IdentityMismatch("recorded uplink intent"));
            }
            if record_exists(&self.uplink_claim(id).join("uplink-prepared.json"))? {
                return match self.observe_ipv4_uplink(id, &intent.policy)? {
                    UplinkState::Active(inode) => Ok(inode),
                    UplinkState::Staged => self.observe_private_network(id),
                };
            }
        }
        // An interrupted installation has never opened the hooked guest
        // gate. This inventory observation does not claim the policy worked.
        self.observe_private_network(id)
    }

    /// Check deterministic host uplink names before accepting cleanup.
    /// # Errors
    /// A failed host inventory cannot be treated as absence.
    pub fn uplink_resources_absent(&self, id: &str) -> Result<bool, RuntimeError> {
        let plan = match self.uplink_plan(id) {
            Ok(plan) => plan,
            // A private-only resource may use an ID beyond the finite IPv4
            // /30 pool, but could never have acquired an uplink plan.
            Err(RuntimeError::InvalidId) if self.config.host_slot.is_none() => return Ok(true),
            Err(error) => return Err(error),
        };
        Ok(!root_link_exists(&plan.root_interface)?
            && present_root_tables(&[("inet", &plan.filter_table), ("ip", &plan.nat_table)])?
                .is_empty())
    }

    /// Called only after the exact VMM is stopped and its namespace is gone.
    /// A persisted intent binds deterministic host names even if installation
    /// failed between effects; absence checks keep repeated cleanup idempotent.
    pub(crate) fn cleanup_uplink_after_namespace(&self, id: &str) -> Result<(), RuntimeError> {
        self.cleanup_uplink_after_namespace_with_gate(id, None)
    }

    pub(crate) fn cleanup_uplink_after_namespace_with_gate(
        &self,
        id: &str,
        gate: Option<&crate::RuntimeHelperGuard>,
    ) -> Result<(), RuntimeError> {
        if !self.uplink_intent_exists(id)? {
            return if self.uplink_resources_absent(id)? {
                Ok(())
            } else {
                Err(RuntimeError::IdentityMismatch("unclaimed uplink resources"))
            };
        }
        let intent: UplinkIntent =
            read_trusted_record(&self.uplink_claim(id).join("uplink-intent.json"))?;
        let plan = self.uplink_plan(id)?;
        if intent.resource_id != id
            || intent.host_slot != self.config.host_slot
            || intent.plan != plan
        {
            return Err(RuntimeError::IdentityMismatch("uplink intent identity"));
        }
        let deadline = Instant::now() + Duration::from_secs(2);
        while root_link_exists(&plan.root_interface)? {
            if Instant::now() >= deadline {
                return Err(RuntimeError::IdentityMismatch(
                    "uplink link survived namespace removal",
                ));
            }
            thread::sleep(Duration::from_millis(20));
        }
        self.delete_root_uplink_tables(&plan, gate)?;
        if !self.uplink_resources_absent(id)? {
            return Err(RuntimeError::IdentityMismatch("uplink cleanup incomplete"));
        }
        Ok(())
    }

    fn delete_root_uplink_tables(
        &self,
        plan: &UplinkPlan,
        gate: Option<&crate::RuntimeHelperGuard>,
    ) -> Result<(), RuntimeError> {
        let tables = present_root_tables(&[("inet", &plan.filter_table), ("ip", &plan.nat_table)])?;
        if tables.is_empty() {
            return Ok(());
        }
        let mut script = String::new();
        for (family, table) in tables {
            let _ = writeln!(script, "delete table {family} {table}");
        }
        if let Some(held) = gate {
            crate::linux::helper_gate::helper_output(
                Some(held),
                self.config.host_slot.as_ref(),
                "delete stopped uplink table",
                "/usr/sbin/nft",
                &["-f", "-"],
                Some(&script),
            )?;
        } else {
            self.root_nft_script("delete stopped uplink table", &script)?;
        }
        Ok(())
    }

    /// Complete only the exact dispatched installation. A prepared record may
    /// be activated after re-observation; an unprepared installation remains
    /// behind the original deny gate and is dismantled before final failure.
    /// # Errors
    /// Refuses to reconcile unbound, changed or live foreign resources.
    #[expect(
        clippy::too_many_lines,
        reason = "each partial uplink effect is checked in installation order before a durable abort marker is accepted"
    )]
    pub fn reconcile_incomplete_ipv4_uplink(
        &self,
        id: &str,
        policy: &NetworkPolicy,
    ) -> Result<(), RuntimeError> {
        self.validate_network_id(id)?;
        let claim = self.uplink_claim(id);
        if record_exists(&claim.join("uplink-prepared.json"))? {
            self.configure_ipv4_uplink(id, policy)?;
            return Ok(());
        }
        let inode = self.observe_private_network(id)?;
        let plan = self.uplink_plan(id)?;
        if self.uplink_intent_exists(id)? {
            let intent: UplinkIntent = read_trusted_record(&claim.join("uplink-intent.json"))?;
            if intent.resource_id != id
                || intent.host_slot != self.config.host_slot
                || intent.plan != plan
                || &intent.policy != policy
            {
                return Err(RuntimeError::IdentityMismatch("incomplete uplink intent"));
            }
        } else if !self.uplink_resources_absent(id)?
            || namespace_link_exists(self, id, "uplink0")?
            || namespace_nft_object_exists(self, id, "tables", "ip", "sandproof_uplink", None)?
            || namespace_nft_object_exists(
                self,
                id,
                "chains",
                "inet",
                "sandproof_guard",
                Some("guest_policy"),
            )?
        {
            return Err(RuntimeError::IdentityMismatch(
                "uplink exists without intent",
            ));
        }
        if namespace_link_exists(self, id, "uplink0")? {
            self.run_ip(
                "reclaim incomplete namespace uplink",
                &[
                    "netns",
                    "exec",
                    id,
                    "/usr/bin/ip",
                    "link",
                    "delete",
                    "uplink0",
                ],
            )?;
        }
        let deadline = Instant::now() + Duration::from_secs(2);
        while root_link_exists(&plan.root_interface)? {
            if Instant::now() >= deadline {
                return Err(RuntimeError::IdentityMismatch(
                    "incomplete root uplink still exists",
                ));
            }
            thread::sleep(Duration::from_millis(20));
        }
        if namespace_nft_object_exists(self, id, "tables", "ip", "sandproof_uplink", None)? {
            self.run_nft_in_namespace(
                id,
                "reclaim namespace NAT",
                &["-f", "-"],
                Some("delete table ip sandproof_uplink\n"),
            )?;
        }
        if namespace_nft_object_exists(
            self,
            id,
            "chains",
            "inet",
            "sandproof_guard",
            Some("guest_policy"),
        )? {
            self.run_nft_in_namespace(
                id,
                "reclaim staged policy",
                &["-f", "-"],
                Some(
                    "flush chain inet sandproof_guard guest_policy\ndelete chain inet sandproof_guard guest_policy\n",
                ),
            )?;
        }
        self.delete_root_uplink_tables(&plan, None)?;
        if !self.uplink_resources_absent(id)?
            || namespace_link_exists(self, id, "uplink0")?
            || namespace_nft_object_exists(self, id, "tables", "ip", "sandproof_uplink", None)?
            || namespace_nft_object_exists(
                self,
                id,
                "chains",
                "inet",
                "sandproof_guard",
                Some("guest_policy"),
            )?
            || self.observe_private_network(id)? != inode
        {
            return Err(RuntimeError::IdentityMismatch(
                "incomplete uplink reclamation",
            ));
        }
        let aborted = UplinkAborted {
            resource_id: id.to_owned(),
            host_slot: self.config.host_slot.clone(),
            policy: policy.clone(),
            namespace_inode: inode,
        };
        if record_exists(&claim.join("uplink-aborted.json"))? {
            let stored: UplinkAborted = read_trusted_record(&claim.join("uplink-aborted.json"))?;
            if stored.resource_id != aborted.resource_id
                || stored.host_slot != aborted.host_slot
                || stored.policy != aborted.policy
                || stored.namespace_inode != aborted.namespace_inode
            {
                return Err(RuntimeError::IdentityMismatch("uplink abort marker"));
            }
        } else {
            self.write_new_record(&claim.join("uplink-aborted.json"), &aborted)?;
        }
        Ok(())
    }

    /// Observe the exact failed installation after its cleanup marker.
    /// # Errors
    /// Host observation or recorded identities may be unavailable or invalid.
    pub fn was_reclaimed_ipv4_uplink(
        &self,
        id: &str,
        policy: &NetworkPolicy,
    ) -> Result<bool, RuntimeError> {
        let path = self.uplink_claim(id).join("uplink-aborted.json");
        if !record_exists(&path)? {
            return Ok(false);
        }
        let record: UplinkAborted = read_trusted_record(&path)?;
        Ok(record.resource_id == id
            && record.host_slot == self.config.host_slot
            && &record.policy == policy
            && record.namespace_inode != 0
            && self.observe_private_network(id)? == record.namespace_inode
            && self.uplink_resources_absent(id)?
            && !namespace_link_exists(self, id, "uplink0")?
            && !namespace_nft_object_exists(self, id, "tables", "ip", "sandproof_uplink", None)?
            && !namespace_nft_object_exists(
                self,
                id,
                "chains",
                "inet",
                "sandproof_guard",
                Some("guest_policy"),
            )?)
    }

    /// Install a non-reusable per-VM uplink. The guest deny gate is the last
    /// change, after every host rule and its observation is durably recorded.
    /// # Errors
    /// Leaves an intent for exact reconciliation if any partial step fails.
    #[expect(
        clippy::too_many_lines,
        reason = "host effects are deliberately ordered behind one durable intent and before one final guest-gate activation"
    )]
    pub fn configure_ipv4_uplink(
        &self,
        id: &str,
        policy: &NetworkPolicy,
    ) -> Result<u64, RuntimeError> {
        self.validate_network_id(id)?;
        let egress = EgressPolicy::from_core_policy(policy)
            .map_err(|_| RuntimeError::InvalidConfiguration("unsupported network policy"))?;
        if matches!(egress, EgressPolicy::DenyAll) {
            return self.observe_private_network(id);
        }
        if self.uplink_intent_exists(id)? {
            return match self.observe_ipv4_uplink(id, policy)? {
                UplinkState::Active(inode) => Ok(inode),
                UplinkState::Staged => {
                    self.run_nft_in_namespace(
                        id,
                        "activate prepared guest IPv4 policy",
                        &["-f", "-"],
                        Some(EgressPolicy::activate_policy_script()),
                    )?;
                    match self.observe_ipv4_uplink(id, policy)? {
                        UplinkState::Active(inode) => Ok(inode),
                        UplinkState::Staged => {
                            Err(RuntimeError::Protocol("guest policy gate did not open"))
                        }
                    }
                }
            };
        }
        let namespace_inode = self.observe_private_network(id)?;
        if !root_forwarding_enabled()? {
            return Err(RuntimeError::InvalidConfiguration(
                "host IPv4 forwarding is disabled",
            ));
        }
        let plan = self.uplink_plan(id)?;
        if !self.uplink_resources_absent(id)? {
            return Err(RuntimeError::AlreadyClaimed);
        }
        if namespace_link_exists(self, id, "uplink0")?
            || namespace_nft_object_exists(self, id, "tables", "ip", "sandproof_uplink", None)?
            || namespace_nft_object_exists(
                self,
                id,
                "chains",
                "inet",
                "sandproof_guard",
                Some("guest_policy"),
            )?
        {
            return Err(RuntimeError::AlreadyClaimed);
        }
        let claim = self.uplink_claim(id);
        let intent = UplinkIntent {
            resource_id: id.to_owned(),
            host_slot: self.config.host_slot.clone(),
            plan: plan.clone(),
            policy: policy.clone(),
        };
        if plan.permits_forward(false, plan.namespace_address, false, plan.root_address)
            || plan.permits_forward(true, plan.namespace_address, false, plan.root_address)
            || plan.permits_forward(false, plan.root_address, false, Ipv4Addr::new(1, 1, 1, 1))
            || plan.permits_forward(
                false,
                plan.namespace_address,
                true,
                Ipv4Addr::new(1, 1, 1, 1),
            )
        {
            return Err(RuntimeError::Protocol(
                "root forward guard invariant violated",
            ));
        }
        self.write_new_record(&claim.join("uplink-intent.json"), &intent)?;
        self.root_nft_script("install root egress guard", &plan.root_firewall_script())?;
        self.run_ip(
            "create VM uplink",
            &[
                "link",
                "add",
                &plan.root_interface,
                "type",
                "veth",
                "peer",
                "name",
                "uplink0",
                "netns",
                id,
            ],
        )?;
        self.run_ip(
            "assign root uplink address",
            &[
                "addr",
                "add",
                &format!("{}/30", plan.root_address),
                "dev",
                &plan.root_interface,
            ],
        )?;
        self.run_ip(
            "raise root uplink",
            &["link", "set", &plan.root_interface, "up"],
        )?;
        let disable_ipv6_path = format!(
            "/proc/sys/net/ipv6/conf/{}/disable_ipv6",
            plan.root_interface
        );
        if let Err(err) = std::fs::write(&disable_ipv6_path, b"1\n")
            && err.kind() != std::io::ErrorKind::NotFound
        {
            return Err(RuntimeError::Io(err));
        }
        self.run_ip(
            "assign namespace uplink address",
            &[
                "netns",
                "exec",
                id,
                "/usr/bin/ip",
                "addr",
                "add",
                &format!("{}/30", plan.namespace_address),
                "dev",
                "uplink0",
            ],
        )?;
        self.run_ip(
            "raise namespace uplink",
            &[
                "netns",
                "exec",
                id,
                "/usr/bin/ip",
                "link",
                "set",
                "uplink0",
                "up",
            ],
        )?;
        disable_netns_interface_ipv6(id, "uplink0")?;
        self.run_ip(
            "route namespace egress",
            &[
                "netns",
                "exec",
                id,
                "/usr/bin/ip",
                "route",
                "add",
                "default",
                "via",
                &plan.root_address.to_string(),
                "dev",
                "uplink0",
            ],
        )?;
        self.run_ip(
            "enable namespace forwarding",
            &[
                "netns",
                "exec",
                id,
                "/usr/sbin/sysctl",
                "-w",
                "net.ipv4.ip_forward=1",
            ],
        )?;
        self.run_nft_in_namespace(
            id,
            "install namespace NAT",
            &["-f", "-"],
            Some(UplinkPlan::namespace_nat_script()),
        )?;
        let host_addresses = host_ipv4_addresses()?;
        if egress
            .evaluate_guest_packet(crate::egress::GuestPacket::Ipv6, &host_addresses)
            .map_err(|_| RuntimeError::Protocol("evaluate guest policy"))?
            != crate::egress::FirewallVerdict::Drop
            || egress
                .evaluate_guest_packet(crate::egress::GuestPacket::OtherL3, &host_addresses)
                .map_err(|_| RuntimeError::Protocol("evaluate guest policy"))?
                != crate::egress::FirewallVerdict::Drop
        {
            return Err(RuntimeError::Protocol(
                "guest firewall guard invariant violated",
            ));
        }
        self.run_nft_in_namespace(
            id,
            "stage guest IPv4 policy",
            &["-f", "-"],
            Some(
                &egress
                    .staged_policy_script(&host_addresses)
                    .map_err(|_| RuntimeError::Protocol("render guest policy"))?,
            ),
        )?;
        let prepared = UplinkPrepared {
            intent,
            namespace_inode,
            root_ifindex: root_ifindex(&plan.root_interface)?,
            host_addresses,
            root_filter: nft_table(self, None, "inet", &plan.filter_table)?,
            root_nat: nft_table(self, None, "ip", &plan.nat_table)?,
            namespace_nat: nft_table(self, Some(id), "ip", "sandproof_uplink")?,
            staged_policy: nft_chain(self, id, "guest_policy")?,
        };
        self.write_new_record(&claim.join("uplink-prepared.json"), &prepared)?;
        self.run_nft_in_namespace(
            id,
            "activate guest IPv4 policy",
            &["-f", "-"],
            Some(EgressPolicy::activate_policy_script()),
        )?;
        match self.observe_ipv4_uplink(id, policy)? {
            UplinkState::Active(inode) => Ok(inode),
            UplinkState::Staged => Err(RuntimeError::Protocol("guest policy gate did not open")),
        }
    }

    /// Read-only inspection; staged but unopened policy is a definitive
    /// failed configuration, not an observed success.
    /// # Errors
    /// Rejects missing, foreign or altered host/namespace resources.
    pub fn observe_ipv4_uplink(
        &self,
        id: &str,
        policy: &NetworkPolicy,
    ) -> Result<UplinkState, RuntimeError> {
        self.validate_network_id(id)?;
        let plan = self.uplink_plan(id)?;
        let claim = self.uplink_claim(id);
        let prepared: UplinkPrepared = read_trusted_record(&claim.join("uplink-prepared.json"))?;
        if prepared.intent.resource_id != id
            || prepared.intent.host_slot != self.config.host_slot
            || prepared.intent.plan != plan
            || &prepared.intent.policy != policy
            || prepared.namespace_inode == 0
            || prepared.root_ifindex == 0
            || prepared.host_addresses.is_empty()
        {
            return Err(RuntimeError::IdentityMismatch("uplink prepared record"));
        }
        let namespace =
            self.config
                .private_netns
                .as_ref()
                .ok_or(RuntimeError::InvalidConfiguration(
                    "private network required",
                ))?;
        if fs::symlink_metadata(namespace)?.ino() != prepared.namespace_inode
            || root_ifindex(&plan.root_interface)? != prepared.root_ifindex
            || !root_forwarding_enabled()?
            || !namespace_forwarding_enabled(self, id)?
            || !exact_interface_address(self, None, &plan.root_interface, plan.root_address)?
            || !exact_interface_address(self, Some(id), "uplink0", plan.namespace_address)?
            || !exact_namespace_default(self, id, plan.root_address)?
            || nft_table(self, None, "inet", &plan.filter_table)? != prepared.root_filter
            || nft_table(self, None, "ip", &plan.nat_table)? != prepared.root_nat
            || nft_table(self, Some(id), "ip", "sandproof_uplink")? != prepared.namespace_nat
            || nft_chain(self, id, "guest_policy")? != prepared.staged_policy
        {
            return Err(RuntimeError::IdentityMismatch("uplink state or rules"));
        }
        if !gate_is_active(self, id)? {
            self.observe_private_network(id)?;
            return Ok(UplinkState::Staged);
        }
        Ok(UplinkState::Active(prepared.namespace_inode))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::linux::{run_ip, run_nft_in_namespace, write_new_record};
    use std::{
        fmt::Write as _,
        io::Write,
        os::unix::fs::{DirBuilderExt, MetadataExt},
        path::PathBuf,
        process::{Command, Stdio},
    };

    struct Cleanup<'a> {
        runtime: &'a Runtime,
        id: &'a str,
        guest: Option<&'a str>,
        outside: Option<&'a str>,
        outside_root: Option<&'a str>,
    }

    impl Drop for Cleanup<'_> {
        fn drop(&mut self) {
            for name in [self.guest, self.outside].into_iter().flatten() {
                if PathBuf::from(format!("/run/netns/{name}")).exists() {
                    let _ = run_ip("test cleanup peer namespace", &["netns", "delete", name]);
                }
            }
            if let Some(link) = self.outside_root
                && root_link_exists(link).unwrap_or(false)
            {
                let _ = run_ip("test cleanup outside link", &["link", "delete", link]);
            }
            if PathBuf::from(format!("/run/netns/{}", self.id)).exists() {
                let _ = run_ip("test cleanup namespace", &["netns", "delete", self.id]);
            }
            let _ = self.runtime.cleanup_uplink_after_namespace(self.id);
        }
    }

    #[test]
    fn bounded_position_reuses_addresses_but_never_permanent_identity() {
        let slot = RuntimeHostSlot {
            position: 0,
            helper_gate: crate::RuntimeHelperGate {
                path: "/unused-gate".into(),
                device: 1,
                inode: 1,
                max_data_routes_per_slot: 2,
            },
            uplink_index: 100,
            vm: u64::MAX,
        };
        let id = format!("vm-0123456789abcdef-{}", u64::MAX);
        let plan = UplinkPlan::for_slot(&id, Some(&slot)).unwrap();
        let next = RuntimeHostSlot {
            vm: 4,
            ..slot.clone()
        };
        assert_eq!(
            plan,
            UplinkPlan::for_slot("vm-0123456789abcdef-4", Some(&next)).unwrap()
        );
        assert_eq!(plan.root_address, Ipv4Addr::from(UPLINK_POOL_START + 401));
        assert!(UplinkPlan::for_slot("vm-0123456789abcdef-4", Some(&slot)).is_err());
        assert!(
            UplinkPlan::for_slot(
                &id,
                Some(&RuntimeHostSlot {
                    uplink_index: MAX_UPLINK_VM_NUMBER + 1,
                    ..slot.clone()
                })
            )
            .is_err()
        );
        assert!(
            UplinkPlan::for_slot(
                &id,
                Some(&RuntimeHostSlot {
                    position: MAX_UPLINK_VM_NUMBER + 1,
                    ..slot
                })
            )
            .is_err()
        );
    }

    #[test]
    fn uplink_subnet_base_is_bounded_disjoint_and_inside_cgnat() {
        let pool_end = u64::from(UPLINK_POOL_START) + (1_u64 << 22);
        let b0 = uplink_subnet_base(0).unwrap();
        let b1 = uplink_subnet_base(1).unwrap();
        let bmax = uplink_subnet_base(MAX_UPLINK_VM_NUMBER).unwrap();
        assert_eq!(b0, UPLINK_POOL_START);
        assert_eq!(b1, UPLINK_POOL_START + 4);
        assert_eq!(b0 + 4, b1);
        assert_eq!(u64::from(bmax) + 4, pool_end);
        assert!(uplink_subnet_base(MAX_UPLINK_VM_NUMBER + 1).is_none());
        assert!(u64::from(b0) >= u64::from(UPLINK_POOL_START) && u64::from(b0) + 4 <= pool_end);
        assert!(u64::from(b1) >= u64::from(UPLINK_POOL_START) && u64::from(b1) + 4 <= pool_end);
    }

    #[test]
    fn root_forward_guard_drops_spoofed_ipv6_local_sibling_and_platform_ranges() {
        use crate::egress::FirewallVerdict;

        let ns = u32::from(Ipv4Addr::new(100, 64, 0, 2));
        let spoofed = u32::from(Ipv4Addr::new(100, 64, 0, 6));
        let public_dst = u32::from(Ipv4Addr::new(1, 1, 1, 1));
        assert_eq!(
            eval_root_forward_guard(false, ns, ns, false, public_dst),
            FirewallVerdict::Accept
        );
        assert_eq!(
            eval_root_forward_guard(true, ns, ns, false, public_dst),
            FirewallVerdict::Drop
        );
        assert_eq!(
            eval_root_forward_guard(false, spoofed, ns, false, public_dst),
            FirewallVerdict::Drop
        );
        assert_eq!(
            eval_root_forward_guard(false, ns, ns, true, public_dst),
            FirewallVerdict::Drop
        );
        // Sibling /30 destination falls inside 100.64.0.0/10.
        assert_eq!(
            eval_root_forward_guard(false, ns, ns, false, spoofed),
            FirewallVerdict::Drop
        );
        // Every PLATFORM_DENY_IPV4 range is dropped.
        for range in PLATFORM_DENY_IPV4 {
            assert_eq!(
                eval_root_forward_guard(false, ns, ns, false, range.network),
                FirewallVerdict::Drop,
                "{range}"
            );
        }
        // Empty rule list fails closed.
        assert_eq!(
            eval_root_forward_rules(&[], false, ns, false, public_dst),
            FirewallVerdict::Drop
        );
        // Compiled rules match eval_root_forward_guard and render exact nft script.
        let plan = UplinkPlan::new("vm-0123456789abcdef-0").unwrap();
        assert!(!plan.permits_forward(false, plan.namespace_address, false, plan.root_address));
        assert!(!plan.permits_forward(
            true,
            plan.namespace_address,
            false,
            Ipv4Addr::new(1, 1, 1, 1)
        ));
        assert!(!plan.permits_forward(false, plan.root_address, false, Ipv4Addr::new(1, 1, 1, 1)));
        assert!(!plan.permits_forward(
            false,
            plan.namespace_address,
            true,
            Ipv4Addr::new(1, 1, 1, 1)
        ));
        assert!(plan.permits_forward(
            false,
            plan.namespace_address,
            false,
            Ipv4Addr::new(1, 1, 1, 1)
        ));
        let script = plan.root_firewall_script();
        let mut expected = format!(
            "add table inet {filter}\n\
             add chain inet {filter} prerouting {{ type filter hook prerouting priority -150; policy accept; }}\n\
             add rule inet {filter} prerouting iifname \"{iface}\" fib daddr type local drop\n\
             add chain inet {filter} input {{ type filter hook input priority -10; policy accept; }}\n\
             add chain inet {filter} forward {{ type filter hook forward priority -10; policy accept; }}\n\
             add rule inet {filter} input iifname \"{iface}\" drop\n\
             add rule inet {filter} forward iifname \"{iface}\" meta nfproto ipv6 drop\n\
             add rule inet {filter} forward iifname \"{iface}\" ip saddr != {ns}/32 drop\n\
             add rule inet {filter} forward iifname \"{iface}\" fib daddr type local drop\n",
            filter = plan.filter_table,
            iface = plan.root_interface,
            ns = plan.namespace_address,
        );
        for range in PLATFORM_DENY_IPV4 {
            let _ = writeln!(
                expected,
                "add rule inet {} forward iifname \"{}\" ip daddr {range} drop",
                plan.filter_table, plan.root_interface
            );
        }
        let _ = writeln!(
            expected,
            "add rule inet {filter} forward iifname \"{iface}\" accept\n\
             add rule inet {filter} forward oifname \"{iface}\" ct state established,related accept\n\
             add rule inet {filter} forward oifname \"{iface}\" drop\n\
             add table ip {nat}\n\
             add chain ip {nat} postrouting {{ type nat hook postrouting priority srcnat; policy accept; }}\n\
             add rule ip {nat} postrouting iifname \"{iface}\" ip saddr {ns}/32 masquerade",
            filter = plan.filter_table,
            iface = plan.root_interface,
            nat = plan.nat_table,
            ns = plan.namespace_address,
        );
        assert_eq!(script, expected);
    }

    #[test]
    fn initial_and_exact_conntrack_reads_use_supported_dump_without_mutation() {
        assert_eq!(conntrack_dump_args(None), ["--dump", "--family", "ipv4"]);
        for field in ["--orig-src", "--orig-dst", "--reply-src", "--reply-dst"] {
            assert_eq!(
                conntrack_dump_args(Some((field, "100.64.0.5"))),
                ["--dump", "--family", "ipv4", field, "100.64.0.5"]
            );
        }
    }

    #[test]
    fn conntrack_retirement_filters_are_exact_for_both_tuple_directions() {
        let plan = UplinkPlan::new("vm-0123456789abcdef-1").unwrap();
        let filters = conntrack_filters(&plan);
        assert_eq!(filters.len(), 8);
        for field in ["--orig-src", "--orig-dst", "--reply-src", "--reply-dst"] {
            assert!(filters.contains(&(field, "100.64.0.5".into())));
            assert!(filters.contains(&(field, "100.64.0.6".into())));
        }
        assert!(filters.iter().all(|(_, address)| !address.contains('/')));
    }

    #[test]
    fn initial_conntrack_inventory_rejects_old_pool_flows_and_unknown_output() {
        let flow = b"tcp 6 10 ESTABLISHED src=100.64.0.6 dst=8.8.8.8 sport=1000 dport=443 src=8.8.8.8 dst=192.0.2.1 sport=443 dport=1000 [ASSURED] mark=0 use=1\n";
        assert!(require_empty_conntrack_pool(flow, 1, 1).is_err());
        assert!(require_empty_conntrack_pool(flow, 0, 1).is_ok());
        assert!(require_empty_conntrack_pool(flow, 2, 1).is_ok());
        assert!(require_empty_conntrack_pool(b"", 1, 1).is_ok());
        assert!(require_empty_conntrack_pool(b"invalid inventory", 1, 1).is_err());
        assert!(require_empty_conntrack_pool(b"src=bad dst=1.1.1.1", 1, 1).is_err());
    }

    #[test]
    fn initial_address_inventory_rejects_other_deployment_and_wider_subnet() {
        let addresses = serde_json::json!([{"ifname":"unrelated", "addr_info":[{"family":"inet","local":"100.64.0.5","prefixlen":30}]}]);
        assert!(require_empty_address_pool(&addresses, 1, 1).is_err());
        assert!(require_empty_address_pool(&addresses, 2, 1).is_ok());
        let wider = serde_json::json!([{"addr_info":[{"family":"inet","local":"100.64.0.1","prefixlen":24}]}]);
        assert!(require_empty_address_pool(&wider, 2, 1).is_err());
        assert!(require_empty_address_pool(&serde_json::json!([{}]), 1, 1).is_err());
    }

    #[test]
    fn initial_inventory_rejects_deployment_residue_and_malformed_json() {
        let namespace = "0123456789abcdef";
        let empty_links = serde_json::json!([]);
        let empty_tables = serde_json::json!({"nftables":[]});
        assert!(require_empty_bounded_inventory(namespace, &empty_links, &empty_tables).is_ok());
        assert!(
            require_empty_bounded_inventory(
                namespace,
                &serde_json::json!([{"ifname":"sp012345000010"}]),
                &empty_tables
            )
            .is_err()
        );
        assert!(require_empty_bounded_inventory(namespace, &empty_links, &serde_json::json!({"nftables":[{"table":{"family":"ip","name":"spn0123456789abcdef000010"}}]})).is_err());
        assert!(
            require_empty_bounded_inventory(namespace, &serde_json::json!([{}]), &empty_tables)
                .is_err()
        );
        assert!(
            require_empty_bounded_inventory(
                namespace,
                &empty_links,
                &serde_json::json!({"nftables":[{}]})
            )
            .is_err()
        );
    }

    #[test]
    fn one_vm_has_deterministic_bounded_names_and_distinct_addresses() {
        let first = UplinkPlan::new("vm-0123456789abcdef-0").unwrap();
        let next = UplinkPlan::new("vm-0123456789abcdef-1").unwrap();
        assert_eq!(first.root_interface, "sp012345000000");
        assert!(first.root_interface.len() <= 15);
        assert_eq!(first.root_address, Ipv4Addr::new(100, 64, 0, 1));
        assert_eq!(first.namespace_address, Ipv4Addr::new(100, 64, 0, 2));
        assert_eq!(next.root_address, Ipv4Addr::new(100, 64, 0, 5));
        assert_ne!(first.filter_table, next.filter_table);
        assert!(UplinkPlan::new("vm-0123456789abcdef-1048576").is_err());
        assert!(UplinkPlan::new("vm-0123456789abcdef-00").is_err());
        assert!(UplinkPlan::new("vm-evil-1").is_err());
    }

    #[test]
    #[ignore = "requires root with nft on an isolated Linux host"]
    fn nft_transactions_parse_without_installing_rules() {
        for script in [
            UplinkPlan::new("vm-0123456789abcdef-1")
                .unwrap()
                .root_firewall_script(),
            UplinkPlan::namespace_nat_script().into(),
        ] {
            let mut child = Command::new("/usr/sbin/nft")
                .args(["-c", "-f", "-"])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            child
                .stdin
                .take()
                .unwrap()
                .write_all(script.as_bytes())
                .unwrap();
            let output = child.wait_with_output().unwrap();
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }

    #[test]
    #[ignore = "requires root, KVM host namespaces and temporary IPv4 forwarding"]
    #[expect(
        clippy::too_many_lines,
        reason = "one isolated host topology exercises staged activation, real packets, abort and exact cleanup"
    )]
    fn configured_uplink_survives_observation_and_exact_cleanup() {
        assert!(
            root_forwarding_enabled().unwrap(),
            "test host must temporarily enable forwarding"
        );
        let namespace = format!(
            "{:016x}",
            u64::try_from(
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .unwrap()
                    .as_nanos()
            )
            .unwrap()
                ^ u64::from(std::process::id())
        );
        let id = format!("vm-{namespace}-1");
        let guest = format!("spg{}", &namespace[..8]);
        let outside = format!("spo{}", &namespace[..8]);
        let outside_root = format!("spe{}", &namespace[..8]);
        let outside_peer = format!("spp{}", &namespace[..8]);
        let guest_end = format!("spx{}", &namespace[..8]);
        let tap_end = format!("spy{}", &namespace[..8]);
        let base = tempfile::tempdir_in("/var/lib").unwrap();
        let claim = base.path().join(".claims").join(&id);
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&claim)
            .unwrap();
        let runtime = Runtime {
            config: crate::RuntimeConfig {
                workcheckpoint_legacy_mmio: false,
                workcheckpoint_kernel: None,
                guest_instance_id: "guest-instance".into(),
                console_policy: None,
                host_slot: None,
                jailer: PathBuf::from("/usr/bin/true"),
                firecracker: PathBuf::from("/usr/bin/true"),
                chroot_base: base.path().to_path_buf(),
                kernel: PathBuf::new(),
                rootfs: PathBuf::new(),
                vm_uid: 10001,
                vm_gid: 10001,
                vcpu_count: 1,
                memory_mib: 128,
                private_netns: Some(PathBuf::from(format!("/run/netns/{id}"))),
                access_token_hash: None,
                host_resources: None,
            },
        };
        run_ip("test create namespace", &["netns", "add", &id]).unwrap();
        let _cleanup = Cleanup {
            runtime: &runtime,
            id: &id,
            guest: Some(&guest),
            outside: Some(&outside),
            outside_root: Some(&outside_root),
        };
        let inode = fs::symlink_metadata(format!("/run/netns/{id}"))
            .unwrap()
            .ino();
        write_new_record(
            &claim.join("record.json"),
            &serde_json::json!({
                "resource_id": id,
                "pid": i32::MAX as u32,
                "start_time_ticks": 1,
                "boot_id": "01234567-89ab-cdef-0123-456789abcdef",
                "launch_cpu_domain": [0],
                "network": {"resource_id": id, "namespace_inode": inode}
            }),
        )
        .unwrap();
        let guard = EgressPolicy::DenyAll.guest_guard_script(&[]).unwrap();
        run_nft_in_namespace(&id, "test install guest guard", &["-f", "-"], Some(&guard)).unwrap();
        run_ip("test guest namespace", &["netns", "add", &guest]).unwrap();
        run_ip("test outside namespace", &["netns", "add", &outside]).unwrap();
        run_ip(
            "test guest veth",
            &[
                "link", "add", &guest_end, "type", "veth", "peer", "name", &tap_end,
            ],
        )
        .unwrap();
        run_ip(
            "test guest veth move",
            &["link", "set", &guest_end, "netns", &guest],
        )
        .unwrap();
        run_ip(
            "test tap veth move",
            &["link", "set", &tap_end, "netns", &id],
        )
        .unwrap();
        run_ip(
            "test guest rename",
            &[
                "netns",
                "exec",
                &guest,
                "/usr/bin/ip",
                "link",
                "set",
                &guest_end,
                "name",
                "eth0",
            ],
        )
        .unwrap();
        run_ip(
            "test tap rename",
            &[
                "netns",
                "exec",
                &id,
                "/usr/bin/ip",
                "link",
                "set",
                &tap_end,
                "name",
                "tap0",
            ],
        )
        .unwrap();
        for (netns, address, dev) in [
            (&guest, "172.16.0.2/30", "eth0"),
            (&id, "172.16.0.1/30", "tap0"),
        ] {
            run_ip(
                "test guest address",
                &[
                    "netns",
                    "exec",
                    netns,
                    "/usr/bin/ip",
                    "addr",
                    "add",
                    address,
                    "dev",
                    dev,
                ],
            )
            .unwrap();
            run_ip(
                "test guest link up",
                &[
                    "netns",
                    "exec",
                    netns,
                    "/usr/bin/ip",
                    "link",
                    "set",
                    dev,
                    "up",
                ],
            )
            .unwrap();
        }
        run_ip(
            "test guest default route",
            &[
                "netns",
                "exec",
                &guest,
                "/usr/bin/ip",
                "route",
                "add",
                "default",
                "via",
                "172.16.0.1",
            ],
        )
        .unwrap();
        run_ip(
            "test outside veth",
            &[
                "link",
                "add",
                &outside_root,
                "type",
                "veth",
                "peer",
                "name",
                &outside_peer,
            ],
        )
        .unwrap();
        run_ip(
            "test outside veth move",
            &["link", "set", &outside_peer, "netns", &outside],
        )
        .unwrap();
        run_ip(
            "test outside rename",
            &[
                "netns",
                "exec",
                &outside,
                "/usr/bin/ip",
                "link",
                "set",
                &outside_peer,
                "name",
                "outside0",
            ],
        )
        .unwrap();
        run_ip(
            "test outside root address",
            &["addr", "add", "11.22.33.2/30", "dev", &outside_root],
        )
        .unwrap();
        run_ip(
            "test outside root link up",
            &["link", "set", &outside_root, "up"],
        )
        .unwrap();
        run_ip(
            "test outside address",
            &[
                "netns",
                "exec",
                &outside,
                "/usr/bin/ip",
                "addr",
                "add",
                "11.22.33.1/30",
                "dev",
                "outside0",
            ],
        )
        .unwrap();
        run_ip(
            "test outside link up",
            &[
                "netns",
                "exec",
                &outside,
                "/usr/bin/ip",
                "link",
                "set",
                "outside0",
                "up",
            ],
        )
        .unwrap();
        run_ip(
            "test outside loopback",
            &[
                "netns",
                "exec",
                &outside,
                "/usr/bin/ip",
                "link",
                "set",
                "lo",
                "up",
            ],
        )
        .unwrap();
        run_ip(
            "test denied outside address",
            &[
                "netns",
                "exec",
                &outside,
                "/usr/bin/ip",
                "addr",
                "add",
                "11.22.34.1/32",
                "dev",
                "lo",
            ],
        )
        .unwrap();
        run_ip(
            "test denied outside route",
            &[
                "route",
                "add",
                "11.22.34.1/32",
                "via",
                "11.22.33.1",
                "dev",
                &outside_root,
            ],
        )
        .unwrap();
        let ping = |destination: &str| {
            Command::new("/usr/bin/ip")
                .args([
                    "netns",
                    "exec",
                    &guest,
                    "/usr/bin/ping",
                    "-n",
                    "-c",
                    "1",
                    "-W",
                    "1",
                    destination,
                ])
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status()
                .unwrap()
                .success()
        };
        assert!(!ping("11.22.33.1"), "unconfigured guest must remain denied");
        let policy = NetworkPolicy::from_sdk_ipv4(
            Some(false),
            &["11.22.33.1".into()],
            &["0.0.0.0/0".into()],
        )
        .unwrap();
        assert_eq!(runtime.configure_ipv4_uplink(&id, &policy).unwrap(), inode);
        assert_eq!(
            runtime.observe_ipv4_uplink(&id, &policy).unwrap(),
            UplinkState::Active(inode)
        );
        assert_eq!(runtime.configure_ipv4_uplink(&id, &policy).unwrap(), inode);
        run_nft_in_namespace(&id, "test interrupt before gate activation", &["-f", "-"], Some(
            "flush chain inet sandproof_guard guest_out\n\
             add rule inet sandproof_guard guest_out iifname \"tap0\" ct state established,related accept\n\
             add rule inet sandproof_guard guest_out iifname \"tap0\" drop\n"
        )).unwrap();
        assert_eq!(
            runtime.observe_ipv4_uplink(&id, &policy).unwrap(),
            UplinkState::Staged
        );
        assert!(!ping("11.22.33.1"), "prepared but unopened gate must deny");
        runtime
            .reconcile_incomplete_ipv4_uplink(&id, &policy)
            .unwrap();
        assert_eq!(
            runtime.observe_ipv4_uplink(&id, &policy).unwrap(),
            UplinkState::Active(inode)
        );
        assert!(
            ping("11.22.33.1"),
            "explicitly allowed outside packet must return"
        );
        assert!(
            !ping("11.22.34.1"),
            "reachable but unlisted outside address must be denied"
        );
        assert!(!ping("11.22.33.2"), "host-local address must remain denied");
        run_ip("test delete guest namespace", &["netns", "delete", &guest]).unwrap();
        run_ip(
            "test delete outside namespace",
            &["netns", "delete", &outside],
        )
        .unwrap();
        run_ip(
            "test delete outside root link",
            &["link", "delete", &outside_root],
        )
        .unwrap();
        run_ip("test delete namespace", &["netns", "delete", &id]).unwrap();
        // A late cleanup must not mistake a newly created same-name host
        // interface for the old VM's uplink, even when the old intent remains.
        let original_plan = UplinkPlan::new(&id).unwrap();
        let deadline = Instant::now() + Duration::from_secs(2);
        while root_link_exists(&original_plan.root_interface).unwrap() && Instant::now() < deadline
        {
            thread::sleep(Duration::from_millis(20));
        }
        assert!(!root_link_exists(&original_plan.root_interface).unwrap());
        let replacement_peer = format!("spr{}", &namespace[..8]);
        run_ip(
            "test replacement root link",
            &[
                "link",
                "add",
                &original_plan.root_interface,
                "type",
                "veth",
                "peer",
                "name",
                &replacement_peer,
            ],
        )
        .unwrap();
        let refused = runtime.cleanup_uplink_after_namespace(&id).is_err();
        let replacement_survived = root_link_exists(&original_plan.root_interface).unwrap();
        let filter_survived = root_table_exists("inet", &original_plan.filter_table).unwrap();
        let nat_survived = root_table_exists("ip", &original_plan.nat_table).unwrap();
        if replacement_survived {
            run_ip(
                "test delete replacement root link",
                &["link", "delete", &original_plan.root_interface],
            )
            .unwrap();
        }
        runtime.cleanup_uplink_after_namespace(&id).unwrap();
        assert!(runtime.uplink_resources_absent(&id).unwrap());
        assert!(refused, "late cleanup accepted a replacement interface");
        assert!(
            replacement_survived,
            "late cleanup deleted another interface"
        );
        assert!(
            filter_survived && nat_survived,
            "late cleanup changed uplink rules"
        );

        // Crash after the durable intent and atomic root firewall batch, but
        // before the veth or prepared receipt: cleanup must not require a VM.
        let partial_id = format!("vm-{namespace}-2");
        let partial_claim = base.path().join(".claims").join(&partial_id);
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&partial_claim)
            .unwrap();
        let mut partial_config = runtime.config.clone();
        partial_config.private_netns = Some(PathBuf::from(format!("/run/netns/{partial_id}")));
        let partial_runtime = Runtime {
            config: partial_config,
        };
        let _partial_cleanup = Cleanup {
            runtime: &partial_runtime,
            id: &partial_id,
            guest: None,
            outside: None,
            outside_root: None,
        };
        let plan = UplinkPlan::new(&partial_id).unwrap();
        run_ip("test partial namespace", &["netns", "add", &partial_id]).unwrap();
        let partial_inode = fs::symlink_metadata(format!("/run/netns/{partial_id}"))
            .unwrap()
            .ino();
        write_new_record(
            &partial_claim.join("record.json"),
            &serde_json::json!({
                "resource_id": partial_id,
                "pid": i32::MAX as u32,
                "start_time_ticks": 1,
                "boot_id": "01234567-89ab-cdef-0123-456789abcdef",
                "launch_cpu_domain": [0],
                "network": {"resource_id": partial_id, "namespace_inode": partial_inode}
            }),
        )
        .unwrap();
        run_nft_in_namespace(
            &partial_id,
            "test partial deny guard",
            &["-f", "-"],
            Some(&guard),
        )
        .unwrap();
        write_new_record(
            &partial_claim.join("uplink-intent.json"),
            &UplinkIntent {
                host_slot: None,
                resource_id: partial_id.clone(),
                plan: plan.clone(),
                policy: policy.clone(),
            },
        )
        .unwrap();
        root_nft_script("test partial root rules", &plan.root_firewall_script()).unwrap();
        run_ip(
            "test partial uplink",
            &[
                "link",
                "add",
                &plan.root_interface,
                "type",
                "veth",
                "peer",
                "name",
                "uplink0",
                "netns",
                &partial_id,
            ],
        )
        .unwrap();
        assert!(
            !partial_runtime
                .uplink_resources_absent(&partial_id)
                .unwrap()
        );
        assert_eq!(
            partial_runtime
                .observe_recorded_network(&partial_id)
                .unwrap(),
            partial_inode
        );
        partial_runtime
            .reconcile_incomplete_ipv4_uplink(&partial_id, &policy)
            .unwrap();
        assert!(
            partial_runtime
                .was_reclaimed_ipv4_uplink(&partial_id, &policy)
                .unwrap()
        );
        run_ip(
            "test delete partial namespace",
            &["netns", "delete", &partial_id],
        )
        .unwrap();
        partial_runtime
            .cleanup_uplink_after_namespace(&partial_id)
            .unwrap();
        assert!(
            partial_runtime
                .uplink_resources_absent(&partial_id)
                .unwrap()
        );
    }

    fn push_nlmsg(out: &mut Vec<u8>, msg_type: u16, flags: u16, seq: u32, payload: &[u8]) {
        let len = NLMSG_HDRLEN + payload.len();
        let aligned = align4(len).unwrap();
        out.extend_from_slice(&u32::try_from(len).unwrap().to_ne_bytes());
        out.extend_from_slice(&msg_type.to_ne_bytes());
        out.extend_from_slice(&flags.to_ne_bytes());
        out.extend_from_slice(&seq.to_ne_bytes());
        out.extend_from_slice(&0u32.to_ne_bytes());
        out.extend_from_slice(payload);
        out.resize(out.len() + (aligned - len), 0);
    }

    fn push_nlattr(out: &mut Vec<u8>, attr_type: u16, payload: &[u8]) {
        let len = NLA_HDRLEN + payload.len();
        let aligned = align4(len).unwrap();
        out.extend_from_slice(&u16::try_from(len).unwrap().to_ne_bytes());
        out.extend_from_slice(&attr_type.to_ne_bytes());
        out.extend_from_slice(payload);
        out.resize(out.len() + (aligned - len), 0);
    }

    fn build_nft_newtable_msg(family: u8, name: &[u8]) -> Vec<u8> {
        let mut payload = vec![family, 0, 0, 0];
        push_nlattr(&mut payload, NFTA_TABLE_NAME, name);
        let mut msg = Vec::new();
        push_nlmsg(&mut msg, NFT_MSG_NEWTABLE, 0, 1, &payload);
        msg
    }

    fn build_conntrack_new_msg(
        orig: Option<(Ipv4Addr, Ipv4Addr)>,
        reply: Option<(Ipv4Addr, Ipv4Addr)>,
    ) -> Vec<u8> {
        let mut payload = vec![2, 0, 0, 0]; // AF_INET
        for (tuple_attr, pair) in [(CTA_TUPLE_ORIG, orig), (CTA_TUPLE_REPLY, reply)] {
            if let Some((src, dst)) = pair {
                let mut ip_attrs = Vec::new();
                push_nlattr(&mut ip_attrs, CTA_IP_V4_SRC, &src.octets());
                push_nlattr(&mut ip_attrs, CTA_IP_V4_DST, &dst.octets());
                let mut tuple_attrs = Vec::new();
                push_nlattr(&mut tuple_attrs, CTA_TUPLE_IP | 0x8000, &ip_attrs);
                push_nlattr(&mut payload, tuple_attr | 0x8000, &tuple_attrs);
            }
        }
        let mut msg = Vec::new();
        push_nlmsg(&mut msg, IPCTNL_MSG_CT_NEW, 0, 1, &payload);
        msg
    }

    #[test]
    fn sysfs_net_name_validator_rejects_traversal_and_special_names() {
        assert!(is_safe_sysfs_net_name("sp012345000000"));
        assert!(is_safe_sysfs_net_name("lo"));
        assert!(!is_safe_sysfs_net_name(""));
        assert!(!is_safe_sysfs_net_name("."));
        assert!(!is_safe_sysfs_net_name(".."));
        assert!(!is_safe_sysfs_net_name("a/b"));
        assert!(!is_safe_sysfs_net_name("/lo"));
        assert!(!is_safe_sysfs_net_name("eth0.10"));
        assert!(!is_safe_sysfs_net_name("sp\0bad"));
        assert!(!is_safe_sysfs_net_name("sp\u{00e9}"));
    }

    #[test]
    fn netlink_request_builder_encodes_nfnetlink_dump_headers() {
        let nft_req = build_nfnetlink_dump_request(NFT_MSG_GETTABLE, 0, 1);
        assert_eq!(u32::from_ne_bytes(nft_req[0..4].try_into().unwrap()), 20);
        assert_eq!(
            u16::from_ne_bytes(nft_req[4..6].try_into().unwrap()),
            (10 << 8) | 1
        );
        assert_eq!(
            u16::from_ne_bytes(nft_req[6..8].try_into().unwrap()),
            0x0301
        );
        assert_eq!(nft_req[16], 0);
        assert_eq!(nft_req[17], 0);
        assert_eq!(u16::from_ne_bytes(nft_req[18..20].try_into().unwrap()), 0);

        let ct_req = build_nfnetlink_dump_request(IPCTNL_MSG_CT_GET, 2, 1);
        assert_eq!(u32::from_ne_bytes(ct_req[0..4].try_into().unwrap()), 20);
        assert_eq!(
            u16::from_ne_bytes(ct_req[4..6].try_into().unwrap()),
            (1 << 8) | 1
        );
        assert_eq!(u16::from_ne_bytes(ct_req[6..8].try_into().unwrap()), 0x0301);
        assert_eq!(ct_req[16], 2);
        assert_eq!(ct_req[17], 0);
        assert_eq!(u16::from_ne_bytes(ct_req[18..20].try_into().unwrap()), 0);
    }

    #[test]
    fn netlink_nft_gettable_parser_matches_targets_and_rejects_errors() {
        let targets = [
            ("inet", "spf0123456789abcdef000001"),
            ("ip", "spn0123456789abcdef000001"),
        ];
        let mut frame1 = Vec::new();
        // Unrelated table and wrong-family same-name table must not match.
        frame1.extend_from_slice(&build_nft_newtable_msg(1, b"other\0"));
        frame1.extend_from_slice(&build_nft_newtable_msg(2, b"spf0123456789abcdef000001\0"));
        frame1.extend_from_slice(&build_nft_newtable_msg(10, b"ip6_only\0"));
        frame1.extend_from_slice(&build_nft_newtable_msg(5, b"netdev_ignored\0"));
        frame1.extend_from_slice(&build_nft_newtable_msg(1, b"spf0123456789abcdef000001\0"));

        let mut matched = [false; 2];
        assert_eq!(
            parse_nft_tables_frame(&frame1, &targets, &mut matched).unwrap(),
            NetlinkControl::Continue
        );
        assert_eq!(matched, [true, false]);

        let mut frame2 = Vec::new();
        // Zero NLMSG_ERROR ACK should be ignored before matching and NLMSG_DONE.
        push_nlmsg(&mut frame2, NLMSG_ERROR, 0, 1, &0i32.to_ne_bytes());
        frame2.extend_from_slice(&build_nft_newtable_msg(2, b"spn0123456789abcdef000001\0"));
        push_nlmsg(&mut frame2, NLMSG_DONE, 0, 1, &0i32.to_ne_bytes());

        assert_eq!(
            parse_nft_tables_frame(&frame2, &targets, &mut matched).unwrap(),
            NetlinkControl::Done
        );
        assert_eq!(matched, [true, true]);

        // Non-zero NLMSG_ERROR fails closed.
        let mut err_frame = Vec::new();
        push_nlmsg(&mut err_frame, NLMSG_ERROR, 0, 1, &(-1i32).to_ne_bytes());
        assert!(parse_nft_tables_frame(&err_frame, &targets, &mut [false; 2]).is_err());

        // Non-zero NLMSG_DONE error fails closed.
        let mut done_err = Vec::new();
        push_nlmsg(&mut done_err, NLMSG_DONE, 0, 1, &(-12i32).to_ne_bytes());
        assert!(parse_nft_tables_frame(&done_err, &targets, &mut [false; 2]).is_err());

        // Interrupted dump fails closed.
        let mut intr_frame = Vec::new();
        push_nlmsg(&mut intr_frame, NLMSG_DONE, NLM_F_DUMP_INTR, 1, &[]);
        assert!(parse_nft_tables_frame(&intr_frame, &targets, &mut [false; 2]).is_err());

        // Truncated frames and invalid table names fail closed.
        assert!(parse_nft_tables_frame(&[], &targets, &mut [false; 2]).is_err());
        assert!(parse_nft_tables_frame(&frame1[..12], &targets, &mut [false; 2]).is_err());
        let bad_utf8 = build_nft_newtable_msg(1, &[0xff, 0xfe, 0]);
        assert!(parse_nft_tables_frame(&bad_utf8, &targets, &mut [false; 2]).is_err());
        let mut missing_name = Vec::new();
        push_nlmsg(&mut missing_name, NFT_MSG_NEWTABLE, 0, 1, &[1, 0, 0, 0]);
        assert!(parse_nft_tables_frame(&missing_name, &targets, &mut [false; 2]).is_err());
    }

    #[test]
    fn netlink_conntrack_parser_detects_all_four_tuple_positions_and_errors() {
        let root = Ipv4Addr::new(100, 64, 0, 5);
        let ns = Ipv4Addr::new(100, 64, 0, 6);
        let other_a = Ipv4Addr::new(192, 0, 2, 10);
        let other_b = Ipv4Addr::new(198, 51, 100, 20);
        let targets = [root, ns];

        for (orig, reply) in [
            (Some((ns, other_b)), Some((other_b, other_a))),
            (Some((other_a, ns)), Some((other_b, other_a))),
            (Some((other_a, other_b)), Some((root, other_a))),
            (Some((other_a, other_b)), Some((other_b, root))),
        ] {
            let mut frame = build_conntrack_new_msg(orig, reply);
            push_nlmsg(&mut frame, NLMSG_DONE, 0, 1, &[]);
            assert_eq!(
                parse_conntrack_frame(&frame, &targets).unwrap(),
                (NetlinkControl::Done, true)
            );
        }

        // Unrelated entries + NLMSG_DONE return false.
        let mut absent = build_conntrack_new_msg(
            Some((other_a, other_b)),
            Some((other_b, Ipv4Addr::new(203, 0, 113, 1))),
        );
        push_nlmsg(&mut absent, NLMSG_DONE, 0, 1, &0i32.to_ne_bytes());
        assert_eq!(
            parse_conntrack_frame(&absent, &targets).unwrap(),
            (NetlinkControl::Done, false)
        );

        // Multi-packet frame without NLMSG_DONE returns Continue.
        let partial = build_conntrack_new_msg(Some((other_a, other_b)), Some((other_b, other_a)));
        assert_eq!(
            parse_conntrack_frame(&partial, &targets).unwrap(),
            (NetlinkControl::Continue, false)
        );

        // Truncated frame, malformed IPv4 attr, and non-zero NLMSG_ERROR fail closed.
        assert!(parse_conntrack_frame(&absent[..10], &targets).is_err());
        let mut err_frame = Vec::new();
        push_nlmsg(&mut err_frame, NLMSG_ERROR, 0, 1, &(-1i32).to_ne_bytes());
        assert!(parse_conntrack_frame(&err_frame, &targets).is_err());

        let mut bad_ip = Vec::new();
        push_nlattr(&mut bad_ip, CTA_IP_V4_SRC, &[100, 64, 0]);
        let mut bad_tuple = Vec::new();
        push_nlattr(&mut bad_tuple, CTA_TUPLE_IP | 0x8000, &bad_ip);
        let mut bad_payload = vec![2, 0, 0, 0];
        push_nlattr(&mut bad_payload, CTA_TUPLE_ORIG | 0x8000, &bad_tuple);
        let mut bad_msg = Vec::new();
        push_nlmsg(&mut bad_msg, IPCTNL_MSG_CT_NEW, 0, 1, &bad_payload);
        assert!(parse_conntrack_frame(&bad_msg, &targets).is_err());
    }

    #[test]
    fn conntrack_text_contains_any_checks_all_tuple_positions_and_fails_closed() {
        let targets = [Ipv4Addr::new(100, 64, 0, 5), Ipv4Addr::new(100, 64, 0, 6)];
        for line in [
            b"tcp 6 10 ESTABLISHED src=100.64.0.6 dst=8.8.8.8 sport=1000 dport=443 src=8.8.8.8 dst=192.0.2.1 sport=443 dport=1000 [ASSURED]\n".as_slice(),
            b"tcp 6 10 ESTABLISHED src=8.8.8.8 dst=100.64.0.6 sport=1000 dport=443 src=192.0.2.1 dst=8.8.8.8 sport=443 dport=1000 [ASSURED]\n".as_slice(),
            b"tcp 6 10 ESTABLISHED src=8.8.8.8 dst=1.1.1.1 sport=1000 dport=443 src=100.64.0.5 dst=8.8.8.8 sport=443 dport=1000 [ASSURED]\n".as_slice(),
            b"tcp 6 10 ESTABLISHED src=8.8.8.8 dst=1.1.1.1 sport=1000 dport=443 src=1.1.1.1 dst=100.64.0.5 sport=443 dport=1000 [ASSURED]\n".as_slice(),
        ] {
            assert!(conntrack_text_contains_any(line, &targets).unwrap());
        }

        let unrelated = b"tcp 6 10 ESTABLISHED src=192.0.2.1 dst=8.8.8.8 sport=1000 dport=443 src=8.8.8.8 dst=192.0.2.2 sport=443 dport=1000 [ASSURED]\n";
        assert!(!conntrack_text_contains_any(unrelated, &targets).unwrap());
        assert!(!conntrack_text_contains_any(b"", &targets).unwrap());
        assert!(!conntrack_text_contains_any(b"  \n\n", &targets).unwrap());

        assert!(conntrack_text_contains_any(&[0xff, 0xfe], &targets).is_err());
        assert!(conntrack_text_contains_any(b"invalid line\n", &targets).is_err());
        assert!(
            conntrack_text_contains_any(b"src=bad dst=1.1.1.1 src=1.1.1.1 dst=2.2.2.2\n", &targets)
                .is_err()
        );
        assert!(conntrack_text_contains_any(b"src=100.64.0.6 dst=1.1.1.1\n", &targets).is_err());
    }
}
