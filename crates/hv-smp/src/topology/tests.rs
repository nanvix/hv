// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::string::ToString;

use super::{More, NoSmtLevel, runs_root, runs_root_with, thread_bits_from_cpuid};

/// Leaf 0x0B's ECX for subleaf 0 when its level is the SMT level, type 1 (SDM Vol. 2A, CPUID).
const SMT_LEVEL: u32 = 1 << 8;
/// Leaf 0x0B's ECX for subleaf 0 when its level is the core level, type 2.
const CORE_LEVEL: u32 = 2 << 8;

#[test]
fn the_first_thread_of_each_core_runs_a_root_vcpu() {
    // Four cores of two threads each, as smp-smoke's QEMU topology.
    let roots: [bool; 8] = core::array::from_fn(|id| runs_root(id as u32, 0, 1));
    assert_eq!(roots, [true, false, true, false, true, false, true, false]);
}

#[test]
fn the_bootstrap_processor_takes_its_cores_place() {
    // The bootstrap processor is the second thread of core 0, whose first thread is a sibling.
    assert!(runs_root(1, 1, 1));
    assert!(!runs_root(0, 1, 1));
    assert!(runs_root(2, 1, 1));
    assert!(!runs_root(3, 1, 1));
}

#[test]
fn without_smt_every_cpu_runs_a_root_vcpu() {
    assert!((0..8).all(|id| runs_root(id, 0, 0)));
    // Four threads per core, and IDs above 255, as x2APIC entries list them.
    assert!(runs_root(0x104, 0, 2));
    assert!(!runs_root(0x107, 0, 2));
}

#[test]
fn cpuid_gives_the_smt_levels_shift() {
    // Two threads per core: a shift of 1, 2 logical processors at the level.
    assert_eq!(thread_bits_from_cpuid(0x1f, 1, 2, SMT_LEVEL), Some(1));
    // EAX[31:5] are reserved, and ECX[7:0] is the subleaf.
    assert_eq!(
        thread_bits_from_cpuid(0xb, 0xffff_ffe0, 1, SMT_LEVEL | 0xff),
        Some(0)
    );
}

#[test]
fn the_topology_is_unknown_without_a_valid_smt_level() {
    // TCG's maximum leaf is 0xd, and a leaf above it returns another leaf's registers.
    assert_eq!(thread_bits_from_cpuid(0xa, 1, 2, SMT_LEVEL), None);
    // The first level is invalid, or isn't the SMT level.
    assert_eq!(thread_bits_from_cpuid(0x1f, 1, 0, SMT_LEVEL), None);
    assert_eq!(thread_bits_from_cpuid(0x1f, 4, 8, CORE_LEVEL), None);
    assert_eq!(thread_bits_from_cpuid(0x1f, 0, 0, 0), None);
}

#[test]
fn with_an_unknown_topology_only_the_bootstrap_processor_runs_a_root_vcpu() {
    let roots: [bool; 8] = core::array::from_fn(|id| runs_root_with(id as u32, 3, None));
    assert_eq!(
        roots,
        [false, false, false, true, false, false, false, false]
    );
}

#[test]
fn with_a_known_topology_the_rule_is_runs_roots() {
    assert!((0..8).all(|id| runs_root_with(id, 1, Some(1)) == runs_root(id, 1, 1)));
}

/// The lines that hv logs about its list, which the bare-metal probe predicts.
#[test]
fn says_what_the_list_leaves_out() {
    let smt = "CPUID doesn't give the SMT level: only the bootstrap processor runs a root vCPU";
    assert_eq!(NoSmtLevel.to_string(), smt);
    let more = "3 more processors than the 64 that hv runs on";
    assert_eq!(More { more: 3, max: 64 }.to_string(), more);
}
