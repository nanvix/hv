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

/// The configuration that a fixture row names: its flags and its topology counts.
fn config(flags: &str, topology: &str) -> Config {
    let mut counts = [0; 6];
    for (count, field) in counts.iter_mut().zip(topology.split(',')) {
        *count = field.parse().unwrap();
    }
    Config {
        hide_monitor: flags.contains('m'),
        rdtscp: flags.contains('r'),
        invpcid: flags.contains('i'),
        xsaves: flags.contains('x'),
        user_wait: flags.contains('w'),
        topology: counts,
    }
}

/// Checks every row of `fixture`, and returns how many there are.
fn check(fixture: &str) -> usize {
    let rows = fixture.lines().filter(|line| !line.starts_with('#'));
    rows.inspect(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let (leaf, subleaf, cr4) = (hex(fields[3]), hex(fields[4]), u64::from(hex(fields[2])));
        if fields[9] == "-" {
            assert!(hypervisor_leaf(leaf), "{line}");
        } else {
            assert!(!hypervisor_leaf(leaf), "{line}");
            let native = regs(&fields[5..9]);
            let r = view(leaf, subleaf, native, cr4, config(fields[0], fields[1]));
            assert_eq!(r, regs(&fields[9..13]), "{line}");
        }
    })
    .count()
}

#[test]
fn nested_probe_dump() {
    assert_eq!(check(include_str!("fixtures/nested-probe-cpuid.txt")), 25);
}

#[test]
fn each_rule() {
    assert_eq!(check(include_str!("fixtures/root-cpuid-rules.txt")), 28);
}

#[test]
fn hypervisor_range() {
    assert!(!hypervisor_leaf(0x3fff_ffff));
    assert!(hypervisor_leaf(0x4000_0000));
    assert!(hypervisor_leaf(0x4fff_ffff));
    assert!(!hypervisor_leaf(0x5000_0000));
}
