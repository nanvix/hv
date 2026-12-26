// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's CPUID view, against fixtures: the nested-VMX dump of docs/nested-probe.md, and
//! synthetic results that exercise each rule.

use hv_partition::root::cpuid::{Config, Regs, hypervisor_leaf, view};

fn hex(field: &str) -> u32 {
    u32::from_str_radix(field.trim_start_matches("0x"), 16).unwrap()
}

fn regs(fields: &[&str]) -> Regs {
    let [eax, ebx, ecx, edx] = [0, 1, 2, 3].map(|i| hex(fields[i]));
    Regs { eax, ebx, ecx, edx }
}

/// The configuration that a fixture row names: its flags, its six topology counts, and, after a
/// `/`, the four counts of AMD's extended topology leaf, which are 0 if the row has none.
fn config(flags: &str, topology: &str) -> Config {
    let (topology, ext) = topology.split_once('/').unwrap_or((topology, "0,0,0,0"));
    let counts = |field: &str| -> Vec<u16> {
        field
            .split(',')
            .map(|count| count.parse().unwrap())
            .collect()
    };
    Config {
        hide_monitor: flags.contains('m'),
        rdtscp: flags.contains('r'),
        invpcid: flags.contains('i'),
        xsaves: flags.contains('x'),
        user_wait: flags.contains('w'),
        hide_cet: flags.contains('c'),
        hide_tsc_msrs: flags.contains('t'),
        hide_rdseed: flags.contains('s'),
        cap_addresses: flags.contains('a'),
        topology: counts(topology).try_into().expect("six topology counts"),
        ext_topology: counts(ext)
            .try_into()
            .expect("four extended topology counts"),
    }
}

/// Checks every row of `fixture`, and returns how many there are. Blank lines and comments, which
/// start with `#`, aren't rows.
fn check(fixture: &str) -> usize {
    let rows = fixture
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'));
    rows.inspect(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        assert_eq!(fields.len(), 13, "{line}");
        let (leaf, subleaf, cr4) = (hex(fields[3]), hex(fields[4]), u64::from(hex(fields[2])));
        let native = regs(&fields[5..9]);
        let r = view(leaf, subleaf, native, cr4, config(fields[0], fields[1]));
        assert_eq!(r, regs(&fields[9..13]), "{line}");
    })
    .count()
}

#[test]
fn nested_probe_dump() {
    assert_eq!(check(include_str!("fixtures/nested-probe-cpuid.txt")), 25);
}

#[test]
fn each_rule() {
    assert_eq!(check(include_str!("fixtures/root-cpuid-rules.txt")), 86);
}

#[test]
fn hypervisor_range() {
    assert!(!hypervisor_leaf(0x3fff_ffff));
    assert!(hypervisor_leaf(0x4000_0000));
    assert!(hypervisor_leaf(0x4fff_ffff));
    assert!(!hypervisor_leaf(0x5000_0000));
}
