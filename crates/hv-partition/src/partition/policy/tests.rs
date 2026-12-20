// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::partition::tests::{Table, table};
use hv_abi_verus::policy::{IPI_HYPERCALLS, REMOTE_FLUSH_HYPERCALLS};

fn set_msr_policy(t: &mut Table, p: u64, ranges: &[(u32, u32)]) -> Result<(), Error> {
    t.set_msr_policy(p, ranges, Ghost::assume_new()).0
}

fn set_hypercall_policy(t: &mut Table, p: u64, codes: &[u16]) -> Result<(), Error> {
    t.set_hypercall_policy(p, codes, Ghost::assume_new()).0
}

/// A table with child 1 in setup.
fn child() -> Table {
    let mut t = table(4, 1);
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(1));
    t
}

#[test]
fn a_child_handles_the_msrs_that_its_vmm_leaves_it() {
    let mut t = child();
    // A new child has the default policy.
    assert!(!t.vps.msr_policies.contains_key(&1));
    let ranges = [(0x174, 0x176), (0xc000_0080, 0xc000_0080)];
    assert_eq!(set_msr_policy(&mut t, 1, &ranges), Ok(()));
    assert_eq!(t.vps.msr_policies[&1], ranges);
    // The VMM may intercept every MSR.
    assert_eq!(set_msr_policy(&mut t, 1, &[]), Ok(()));
    assert!(t.vps.msr_policies[&1].is_empty());
}

#[test]
fn policies_refuse_msrs_that_hv_cannot_handle() {
    let mut t = child();
    for ranges in [[(0x174, 0x177)], [(0x173, 0x174)], [(0, u32::MAX)]] {
        assert_eq!(
            set_msr_policy(&mut t, 1, &ranges),
            Err(Error::Invalid(Reason::Parameter))
        );
    }
    assert!(!t.vps.msr_policies.contains_key(&1));
}

#[test]
fn policies_take_the_hypercall_pages_msrs_together() {
    let mut t = child();
    // Fast path 0's MSRs are the guest OS ID's and the hypercall MSR: one alone is part of it.
    for ranges in [[(0x4000_0000, 0x4000_0000)], [(0x4000_0001, 0x4000_0001)]] {
        assert_eq!(
            set_msr_policy(&mut t, 1, &ranges),
            Err(Error::Invalid(Reason::Parameter))
        );
    }
    assert!(!t.vps.msr_policies.contains_key(&1));
    let ranges = [(0x174, 0x176), (0x4000_0000, 0x4000_0001)];
    assert_eq!(set_msr_policy(&mut t, 1, &ranges), Ok(()));
    assert_eq!(t.vps.msr_policies[&1], ranges);
    assert!(t.vps.keeps_page(1));
}

#[test]
fn policies_take_the_vp_index_and_reference_time_whole() {
    let mut t = child();
    // Fast path 3's MSRs are the VP index's and the TSC frequency's, and fast path 4's the
    // reference counter's and the reference TSC MSR: one alone is part of either.
    for msr in [0x4000_0002, 0x4000_0022, 0x4000_0020, 0x4000_0021] {
        assert_eq!(
            set_msr_policy(&mut t, 1, &[(msr, msr)]),
            Err(Error::Invalid(Reason::Parameter))
        );
    }
    assert!(!t.vps.msr_policies.contains_key(&1));
    let ranges = [(0x4000_0002, 0x4000_0002), (0x4000_0020, 0x4000_0022)];
    assert_eq!(set_msr_policy(&mut t, 1, &ranges), Ok(()));
    assert_eq!(t.vps.msr_policies[&1], ranges);
    assert!(t.vps.keeps_tsc_page(1) && !t.vps.keeps_page(1));
}

#[test]
fn policies_take_the_mtrrs_whole() {
    let mut t = child();
    // Fast path 5's MSRs, which the double handles: part of them fails, and all of them don't.
    let whole = [
        (0xfe, 0xfe),
        (0x200, 0x20f),
        (0x250, 0x250),
        (0x258, 0x259),
        (0x268, 0x26f),
        (0x2ff, 0x2ff),
        (0xc001_0010, 0xc001_0010),
    ];
    for ranges in [&whole[1..], &whole[5..6]] {
        assert_eq!(
            set_msr_policy(&mut t, 1, ranges),
            Err(Error::Invalid(Reason::Parameter))
        );
    }
    assert!(!t.vps.msr_policies.contains_key(&1));
    assert_eq!(set_msr_policy(&mut t, 1, &whole), Ok(()));
    assert_eq!(t.vps.msr_policies[&1], whole);
}

#[test]
fn policies_take_reference_time_only_where_the_tsc_runs_faster_than_10_mhz() {
    let mut t = child();
    t.tsc_hz = 10_000_000;
    let (index, time) = (
        [(0x4000_0002, 0x4000_0002), (0x4000_0022, 0x4000_0022)],
        [(0x4000_0020, 0x4000_0021)],
    );
    assert_eq!(
        set_msr_policy(&mut t, 1, &time),
        Err(Error::Invalid(Reason::Parameter))
    );
    assert!(!t.vps.msr_policies.contains_key(&1));
    // The VP index's take any TSC.
    assert_eq!(set_msr_policy(&mut t, 1, &index), Ok(()));
    t.tsc_hz = 10_000_001;
    assert_eq!(set_msr_policy(&mut t, 1, &time), Ok(()));
    assert_eq!(t.vps.msr_policies[&1], time);
}

#[test]
fn policies_are_set_while_a_child_is_in_setup() {
    let mut t = child();
    for p in [0, 2, u64::MAX] {
        assert_eq!(
            set_msr_policy(&mut t, p, &[]),
            Err(Error::Invalid(Reason::Partition))
        );
    }
    assert_eq!(set_msr_policy(&mut t, 1, &[(0x174, 0x174)]), Ok(()));
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    assert_eq!(
        set_msr_policy(&mut t, 1, &[]),
        Err(Error::Invalid(Reason::State))
    );
    assert_eq!(t.vps.msr_policies[&1], [(0x174, 0x174)]);
    // A new child in the slot starts with the default policy.
    assert_eq!(t.delete_partition(1, Ghost::assume_new()).0, Ok(()));
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(1));
    assert!(!t.vps.msr_policies.contains_key(&1));
}

#[test]
fn hypercall_policies_take_the_flushs_calls_whole_and_publish_them() {
    let mut t = child();
    assert_eq!(set_hypercall_policy(&mut t, 1, &[]), Ok(()));
    assert_eq!(t.vps.hypercall_policies.borrow()[&1], 0);
    assert_eq!(
        set_hypercall_policy(&mut t, 1, &REMOTE_FLUSH_HYPERCALLS),
        Ok(())
    );
    assert_eq!(t.vps.hypercall_policies.borrow()[&1], 2);
    // The IPI's calls, which need stage B, part of the flush's, and a code that no fast path takes
    // leave the policy as it was.
    for codes in [
        &IPI_HYPERCALLS[..],
        &REMOTE_FLUSH_HYPERCALLS[..1],
        &[0x0001][..],
    ] {
        assert_eq!(
            set_hypercall_policy(&mut t, 1, codes),
            Err(Error::Invalid(Reason::Parameter))
        );
    }
    assert_eq!(t.vps.hypercall_policies.borrow()[&1], 2);
    assert_eq!(set_hypercall_policy(&mut t, 1, &[]), Ok(()));
    assert_eq!(t.vps.hypercall_policies.borrow()[&1], 0);
}

#[test]
fn a_flush_policy_holds_the_flushs_calls_whole_where_hv_has_fast_path_1() {
    let [space, list, space_ex, list_ex] = REMOTE_FLUSH_HYPERCALLS;
    // In any order, each code once or more.
    for codes in [
        &REMOTE_FLUSH_HYPERCALLS[..],
        &[list_ex, space, list, space_ex, space][..],
    ] {
        assert_eq!(flush_policy(codes, 0x1b), Some(true));
        // Discovery doesn't report fast path 1 yet.
        assert_eq!(flush_policy(codes, 0x19), None);
    }
    assert_eq!(flush_policy(&[], 0x1b), Some(false));
    // Part of the flush's calls, an IPI's, and a code that no fast path takes.
    for codes in [
        &REMOTE_FLUSH_HYPERCALLS[..3],
        &[space, list, space_ex, list_ex, IPI_HYPERCALLS[0]][..],
        &[0x0001, space, list, space_ex, list_ex][..],
    ] {
        assert_eq!(flush_policy(codes, 0x1b), None);
    }
}

#[test]
fn a_child_with_the_flushs_calls_needs_the_hypercall_page_to_be_finalized() {
    let mut t = child();
    assert_eq!(
        set_hypercall_policy(&mut t, 1, &REMOTE_FLUSH_HYPERCALLS),
        Ok(())
    );
    assert_eq!(
        t.finalize_partition(1, Ghost::assume_new()).0,
        Err(Error::Invalid(Reason::Parameter))
    );
    assert_eq!(
        set_msr_policy(&mut t, 1, &[(0x4000_0000, 0x4000_0001)]),
        Ok(())
    );
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
}

#[test]
fn hypercall_policies_are_set_while_a_child_is_in_setup() {
    let mut t = child();
    for p in [0, 2, u64::MAX] {
        for codes in [&[][..], &REMOTE_FLUSH_HYPERCALLS[..]] {
            assert_eq!(
                set_hypercall_policy(&mut t, p, codes),
                Err(Error::Invalid(Reason::Partition))
            );
        }
    }
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    for codes in [&[][..], &REMOTE_FLUSH_HYPERCALLS[..]] {
        assert_eq!(
            set_hypercall_policy(&mut t, 1, codes),
            Err(Error::Invalid(Reason::State))
        );
    }
}
