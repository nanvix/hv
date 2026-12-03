// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::runs_root;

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
