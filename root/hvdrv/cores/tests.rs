// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{sharing, unpaired};

/// The bits of an x2APIC ID that number a core's threads, for two threads per core.
const THREAD_BITS: u32 = 1;

/// `sharing` for CPUs with these x2APIC IDs, of which those in `offline` are offline.
fn of(ids: &[u32], offline: &[u32]) -> Option<(u32, u32)> {
    sharing(
        ids.len() as u32,
        |cpu| !offline.contains(&cpu),
        |cpu| ids[cpu as usize] >> THREAD_BITS,
    )
}

#[test]
fn cores_with_one_thread_each_share_nothing() {
    assert_eq!(of(&[], &[]), None);
    assert_eq!(of(&[0], &[]), None);
    // As hv lists the root's CPUs with SMT off: the first thread of each core.
    assert_eq!(of(&[0, 2, 4, 6], &[]), None);
}

#[test]
fn two_threads_of_a_core_share_it() {
    // As hv lists them with SMT on: each core's first thread, and then the siblings.
    assert_eq!(of(&[0, 2, 1, 3], &[]), Some((0, 2)));
    // Neighbours, and IDs that need x2APIC.
    assert_eq!(of(&[0x1fe, 0x200, 0x201], &[]), Some((1, 2)));
}

#[test]
fn only_online_threads_count() {
    let ids = [0, 2, 1, 3];
    assert_eq!(of(&ids, &[2, 3]), None);
    assert_eq!(of(&ids, &[0, 3]), None);
    // One core's sibling is enough, whichever core it is.
    assert_eq!(of(&ids, &[2]), Some((1, 3)));
    assert_eq!(of(&ids, &[1]), Some((0, 2)));
}

/// `unpaired` for CPUs with these x2APIC IDs, where each CPU's sibling mask has the CPU itself, and
/// those of `masks` that follow it.
fn unpaired_of(ids: &[u32], offline: &[u32], masks: &[(u32, u32)]) -> Option<(u32, u32)> {
    unpaired(
        ids.len() as u32,
        |cpu| !offline.contains(&cpu),
        |cpu| ids[cpu as usize] >> THREAD_BITS,
        |a, b| a == b || masks.contains(&(a, b)),
    )
}

#[test]
fn threads_in_each_others_masks_are_paired() {
    let masks = [(0, 2), (2, 0), (1, 3), (3, 1)];
    assert_eq!(unpaired_of(&[0, 2, 1, 3], &[], &masks), None);
    // Cores with one thread each have nothing to pair.
    assert_eq!(unpaired_of(&[0, 2, 4, 6], &[], &[]), None);
}

#[test]
fn a_core_whose_threads_the_kernel_leaves_apart_is_found() {
    let ids = [0, 2, 1, 3];
    // Every core, one of them, and one whose masks disagree, either way.
    assert_eq!(unpaired_of(&ids, &[], &[]), Some((0, 2)));
    assert_eq!(unpaired_of(&ids, &[], &[(0, 2), (2, 0)]), Some((1, 3)));
    for one_way in [(1, 3), (3, 1)] {
        let masks = [(0, 2), (2, 0), one_way];
        assert_eq!(unpaired_of(&ids, &[], &masks), Some((1, 3)));
    }
    // Only while both of its threads are online.
    assert_eq!(unpaired_of(&ids, &[3], &[(0, 2), (2, 0)]), None);
}
