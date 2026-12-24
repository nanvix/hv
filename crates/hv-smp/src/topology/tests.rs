// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::string::ToString;
use std::vec::Vec;

use super::UnknownTopology::{Contradiction, NoSmtLevel};
use super::{
    Leaves, Level, More, UnknownTopology, apic_id_from_cpuid, list, runs_root, runs_root_smt,
    runs_root_with, thread_bits_from_cpuid,
};

/// Leaf 0x0B's ECX for subleaf 0 when its level is the SMT level, type 1 (SDM Vol. 2A, CPUID).
const SMT_LEVEL: u32 = 1 << 8;
/// Leaf 0x0B's ECX for subleaf 0 when its level is the core level, type 2.
const CORE_LEVEL: u32 = 2 << 8;
/// A topology leaf that the processor reports empty.
const EMPTY: Level = level(0, 0, 0);

const fn level(eax: u32, ebx: u32, ecx: u32) -> Level {
    Level { eax, ebx, ecx }
}

/// The thread bits where leaf 0x0B's first level has these registers, on a processor whose maximum
/// basic leaf is `max` and whose other topology leaves are empty.
fn from_leaf_0b(max: u32, eax: u32, ebx: u32, ecx: u32) -> Result<u32, UnknownTopology> {
    thread_bits_from_cpuid(&Leaves {
        max_basic: max,
        max_extended: 0x8000_0026,
        leaf_0b: level(eax, ebx, ecx),
        leaf_1f: EMPTY,
        leaf_8000_0026: EMPTY,
    })
}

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
    assert_eq!(from_leaf_0b(0x1f, 1, 2, SMT_LEVEL), Ok(1));
    // One thread of the two that the shift numbers, as on a hybrid processor's cores without SMT.
    assert_eq!(from_leaf_0b(0x1f, 1, 1, SMT_LEVEL), Ok(1));
    // EAX[31:5] are reserved, and ECX[7:0] is the subleaf.
    assert_eq!(from_leaf_0b(0xb, 0xffff_ffe0, 1, SMT_LEVEL | 0xff), Ok(0));
}

#[test]
fn the_topology_is_unknown_without_a_valid_smt_level() {
    // TCG's maximum leaf is 0xd, and a leaf above it returns another leaf's registers.
    assert_eq!(from_leaf_0b(0xa, 1, 2, SMT_LEVEL), Err(NoSmtLevel));
    // The first level is invalid, or isn't the SMT level.
    assert_eq!(from_leaf_0b(0x1f, 1, 0, SMT_LEVEL), Err(NoSmtLevel));
    assert_eq!(from_leaf_0b(0x1f, 4, 8, CORE_LEVEL), Err(NoSmtLevel));
    assert_eq!(from_leaf_0b(0x1f, 0, 0, 0), Err(NoSmtLevel));
}

#[test]
fn the_topology_is_unknown_where_the_shift_is_too_small_for_the_threads() {
    // Two threads per core at a shift of 0: taking the shift would run a root vCPU on each of them.
    assert_eq!(from_leaf_0b(0xb, 0, 2, SMT_LEVEL), Err(Contradiction));
    assert!(runs_root(1, 0, 0) && !runs_root_with(1, 0, None));
    assert_eq!(from_leaf_0b(0x1f, 1, 3, SMT_LEVEL), Err(Contradiction));
}

#[test]
fn the_topology_is_unknown_where_its_leaves_disagree() {
    // Two threads per core by leaf 0x0B, and leaves 0x1F and 0x8000_0026 as given.
    let two = level(1, 2, SMT_LEVEL);
    let leaves = |leaf_1f, leaf_8000_0026| Leaves {
        max_basic: 0x1f,
        max_extended: 0x8000_0026,
        leaf_0b: two,
        leaf_1f,
        leaf_8000_0026,
    };
    let bits = |leaf_1f, leaf_8000_0026| thread_bits_from_cpuid(&leaves(leaf_1f, leaf_8000_0026));
    assert_eq!(bits(EMPTY, EMPTY), Ok(1));
    assert_eq!(bits(two, two), Ok(1));
    for other in [
        // Another shift: one thread per core, and four.
        level(0, 1, SMT_LEVEL),
        level(2, 4, SMT_LEVEL),
        // Another type of level first.
        level(1, 2, CORE_LEVEL),
        // A count that the shift doesn't number.
        level(1, 3, SMT_LEVEL),
        // A type and no count, which the root's view of the leaf fills in.
        level(0, 0, CORE_LEVEL),
        level(1, 0, SMT_LEVEL),
        // A count and no type.
        level(1, 2, 0),
    ] {
        let unknown = Err(Contradiction);
        assert_eq!(bits(other, EMPTY), unknown, "leaf 0x1F: {other:x?}");
        assert_eq!(bits(EMPTY, other), unknown, "leaf 0x8000_0026: {other:x?}");
    }
    // Leaf 0x0B lists no level, or another first, while another leaf gives the SMT level.
    for leaf_0b in [EMPTY, level(4, 8, CORE_LEVEL)] {
        for others in [leaves(two, EMPTY), leaves(EMPTY, two)] {
            let c = Leaves { leaf_0b, ..others };
            assert_eq!(thread_bits_from_cpuid(&c), Err(Contradiction), "{c:x?}");
        }
    }
    // Above the maximum leaves, the other leaves' registers don't count.
    let absent = Leaves {
        max_basic: 0x1e,
        max_extended: 0x8000_0025,
        ..leaves(level(0, 1, SMT_LEVEL), level(0, 1, SMT_LEVEL))
    };
    assert_eq!(thread_bits_from_cpuid(&absent), Ok(1));
    let absent = Leaves {
        leaf_0b: EMPTY,
        ..absent
    };
    assert_eq!(thread_bits_from_cpuid(&absent), Err(NoSmtLevel));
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

#[test]
fn with_smt_on_every_cpu_runs_a_root_vcpu() {
    // Four cores of two threads each, and a topology that CPUID doesn't give.
    for bits in [Some(1), None] {
        assert!((0..8).all(|id| runs_root_smt(id, 3, bits, true)));
        assert!((0..8).all(|id| runs_root_smt(id, 3, bits, false) == runs_root_with(id, 3, bits)));
    }
}

/// `list`'s CPUs and how many more processors there were, with room for `cap` CPUs.
fn listed(processors: &[u32], bsp: u32, bits: Option<u32>, cap: usize) -> (Vec<u32>, usize) {
    let mut cpus = std::vec![0; cap];
    let (count, more) = list(processors, bsp, bits, &mut cpus);
    cpus.truncate(count);
    (cpus, more)
}

/// hv lists the bootstrap processor, then the CPUs that run root vCPUs, then the parked threads,
/// each in the MADT's order and each ID once.
#[test]
fn lists_the_root_vcpus_cpus_first() {
    // Four cores of two threads each, as smp-smoke's QEMU topology.
    let roots_first = std::vec![0, 2, 4, 6, 1, 3, 5, 7];
    assert_eq!(
        listed(&[0, 1, 2, 3, 4, 5, 6, 7], 0, Some(1), 64),
        (roots_first, 0)
    );
    // An ID that the MADT lists twice, and a bootstrap processor that it doesn't list.
    assert_eq!(
        listed(&[2, 3, 2, 4], 1, Some(1), 64),
        (std::vec![1, 2, 4, 3], 0)
    );
    // Without the SMT level, only the bootstrap processor runs a root vCPU.
    assert_eq!(
        listed(&[0, 1, 2, 3], 2, None, 64),
        (std::vec![2, 0, 1, 3], 0)
    );
}

/// Past the list's room, each processor that hv leaves out counts once, however often the MADT
/// lists it, and parked threads are left out before CPUs that run root vCPUs.
#[test]
fn counts_the_processors_past_the_list_once() {
    // Without SMT, every CPU runs a root vCPU.
    assert_eq!(
        listed(&[0, 1, 2, 3, 3, 4], 0, Some(0), 3),
        (std::vec![0, 1, 2], 2)
    );
    assert_eq!(listed(&[0, 1, 2], 0, Some(0), 3), (std::vec![0, 1, 2], 0));
    assert_eq!(
        listed(&[0, 1, 2, 3], 0, Some(1), 3),
        (std::vec![0, 2, 1], 1)
    );
}

#[test]
fn cpuid_gives_the_x2apic_id() {
    // Leaf 0x0B's EDX, where its first level is valid.
    assert_eq!(apic_id_from_cpuid(0x1f, 2, 0x105, 0x0400_0000), 0x105);
    // Leaf 1's initial APIC ID, where leaf 0x0B doesn't exist or its first level isn't valid.
    assert_eq!(apic_id_from_cpuid(0xa, 2, 0x105, 0x0400_0000), 4);
    assert_eq!(apic_id_from_cpuid(0x1f, 0, 0x105, 0x0400_0000), 4);
}

/// The lines that hv logs about its list, which the bare-metal probe predicts.
#[test]
fn says_what_is_wrong_with_the_list() {
    let smt = "CPUID doesn't give the SMT level: only the bootstrap processor runs a root vCPU";
    assert_eq!(NoSmtLevel.to_string(), smt);
    let smt =
        "CPUID contradicts itself on the SMT level: only the bootstrap processor runs a root vCPU";
    assert_eq!(Contradiction.to_string(), smt);
    let more = "hv refuses to start: the firmware lists 3 more processors than the 64 that hv runs \
                on: switch SMT off in the firmware, or some cores";
    assert_eq!(More { more: 3, max: 64 }.to_string(), more);
}
