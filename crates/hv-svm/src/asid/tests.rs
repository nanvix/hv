// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use hv_hwspec::svm::exit::VMEXIT_HLT;

const ROOT_A: u64 = 0x1000;
const ROOT_B: u64 = 0x2000;
const VP: u64 = 1;

/// The ASID and TLB_CONTROL that a VMRUN with `r` takes.
fn got(r: Assigned) -> (u32, u8) {
    (r.asid, r.tlb_control)
}

/// A pool whose first VMRUN, which flushed every ASID, ran with ASID 1.
fn running(cpu: u32, max_asid: u32) -> Pool {
    let mut pool = Pool::new(cpu, max_asid);
    let first = pool.assign(&mut Tag::stale(), 0, 0);
    assert_eq!(got(first), (1, 1));
    pool.entered(first);
    pool
}

#[test]
fn the_first_vmrun_flushes_every_asid_and_a_block_then_keeps_its_own() {
    let mut pool = Pool::new(0, 15);
    let mut tag = Tag::stale();
    let first = pool.assign(&mut tag, ROOT_A, VP);
    assert_eq!(got(first), (1, 1));
    // The flush of every ASID is owed until a VMRUN.
    assert_eq!(pool.assign(&mut tag, ROOT_A, VP), first);
    pool.entered(first);
    assert_eq!(got(pool.assign(&mut tag, ROOT_A, VP)), (1, 0));
}

#[test]
fn a_block_takes_a_fresh_asid_for_another_root_vp_or_cpu() {
    let mut pool = running(0, 15);
    let mut tag = Tag::stale();
    assert_eq!(got(pool.assign(&mut tag, ROOT_A, VP)), (2, 0));
    assert_eq!(got(pool.assign(&mut tag, ROOT_B, VP)), (3, 0));
    assert_eq!(got(pool.assign(&mut tag, ROOT_B, VP + 1)), (4, 0));
    let mut elsewhere = running(1, 15);
    let mut moved = Tag::stale();
    assert_eq!(got(elsewhere.assign(&mut moved, ROOT_A, VP)), (2, 0));
    // CPU 1's ASIDs mean nothing on CPU 0.
    assert_eq!(got(pool.assign(&mut moved, ROOT_A, VP)), (5, 0));
    assert_eq!(got(elsewhere.assign(&mut moved, ROOT_A, VP)), (3, 0));
}

#[test]
fn a_partitions_flush_retires_only_the_asids_of_its_nested_root() {
    let mut pool = running(0, 15);
    let (mut a, mut b) = (Tag::stale(), Tag::stale());
    assert_eq!(got(pool.assign(&mut a, ROOT_A, VP)), (2, 0));
    assert_eq!(got(pool.assign(&mut b, ROOT_B, VP + 1)), (3, 0));
    pool.flush(Flush::Partition(ROOT_A));
    assert_eq!(got(pool.assign(&mut a, ROOT_A, VP)), (4, 0));
    assert_eq!(got(pool.assign(&mut b, ROOT_B, VP + 1)), (3, 0));
}

#[test]
fn a_vps_flush_retires_only_the_asids_of_its_tag() {
    let mut pool = running(0, 15);
    let (mut a, mut b) = (Tag::stale(), Tag::stale());
    assert_eq!(got(pool.assign(&mut a, ROOT_A, VP)), (2, 0));
    assert_eq!(got(pool.assign(&mut b, ROOT_A, VP + 1)), (3, 0));
    pool.flush(Flush::Vp(VP));
    assert_eq!(got(pool.assign(&mut a, ROOT_A, VP)), (4, 0));
    assert_eq!(got(pool.assign(&mut b, ROOT_A, VP + 1)), (3, 0));
}

#[test]
fn a_flush_of_everything_starts_a_generation_that_flushes_every_asid() {
    let mut pool = running(0, 15);
    let mut tag = Tag::stale();
    assert_eq!(got(pool.assign(&mut tag, ROOT_A, VP)), (2, 0));
    pool.flush(Flush::All);
    let next = pool.assign(&mut tag, ROOT_A, VP);
    assert_eq!(got(next), (1, 1));
    pool.entered(next);
    assert_eq!(got(pool.assign(&mut tag, ROOT_A, VP)), (1, 0));
}

#[test]
fn a_cpu_that_runs_out_of_asids_starts_a_new_generation() {
    let mut pool = running(0, 2);
    let (mut a, mut b) = (Tag::stale(), Tag::stale());
    assert_eq!(got(pool.assign(&mut a, ROOT_A, VP)), (2, 0));
    assert_eq!(got(pool.assign(&mut b, ROOT_B, VP)), (1, 1));
    // The old generation's tag is stale.
    assert_eq!(got(pool.assign(&mut a, ROOT_A, VP)), (2, 1));
}

#[test]
fn a_flush_of_everything_before_entered_stays_owed() {
    let mut pool = running(0, 15);
    let mut tag = Tag::stale();
    let r = pool.assign(&mut tag, ROOT_A, VP);
    pool.flush(Flush::All);
    pool.entered(r);
    assert_eq!(got(pool.assign(&mut tag, ROOT_A, VP)), (1, 1));
    let mut fresh = Pool::new(1, 15);
    let r = fresh.assign(&mut Tag::stale(), ROOT_A, VP);
    assert_eq!(got(r), (1, 1));
    fresh.flush(Flush::All);
    // That VMRUN's flush was its own generation's, not the newer one's.
    fresh.entered(r);
    assert_eq!(got(fresh.assign(&mut Tag::stale(), ROOT_B, VP)), (1, 1));
}

#[test]
fn only_a_vmrun_that_passed_its_checks_carries_out_the_owed_flush() {
    let mut pool = Pool::new(0, 15);
    let mut tag = Tag::stale();
    let first = pool.assign(&mut tag, ROOT_A, VP);
    assert_eq!(got(first), (1, 1));
    // VMRUN's checks refused it, so the pool doesn't count on its TLB_CONTROL.
    pool.exited(first, VMEXIT_INVALID);
    let again = pool.assign(&mut tag, ROOT_A, VP);
    assert_eq!(got(again), (1, 1));
    pool.exited(again, VMEXIT_HLT);
    assert_eq!(got(pool.assign(&mut tag, ROOT_A, VP)), (1, 0));
}

#[test]
fn a_cpu_hands_out_at_most_slots_less_one_asids_per_generation() {
    let mut pool = running(0, 0xffff);
    for vp in 2..SLOTS as u64 {
        let r = pool.assign(&mut Tag::stale(), ROOT_A, vp);
        assert_eq!(got(r), (vp as u32, 0));
    }
    assert_eq!(got(pool.assign(&mut Tag::stale(), ROOT_B, VP)), (1, 1));
}
