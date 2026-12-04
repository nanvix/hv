// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

const ROOT_A: u64 = 0x1000;
const ROOT_B: u64 = 0x2000;
const VP: u64 = 1;

fn at(asid: u32, tlb_control: u8) -> Assigned {
    Assigned { asid, tlb_control }
}

/// A pool whose first VMRUN, which flushed every ASID, ran with ASID 1.
fn running(cpu: u32, max_asid: u32) -> Pool {
    let mut pool = Pool::new(cpu, max_asid);
    let first = pool.assign(&mut Tag::stale(), 0, 0);
    assert_eq!(first, at(1, 1));
    pool.entered(first);
    pool
}

#[test]
fn the_first_vmrun_flushes_every_asid_and_a_block_then_keeps_its_own() {
    let mut pool = Pool::new(0, 15);
    let mut tag = Tag::stale();
    let first = pool.assign(&mut tag, ROOT_A, VP);
    assert_eq!(first, at(1, 1));
    assert_eq!(
        pool.assign(&mut tag, ROOT_A, VP),
        first,
        "the flush is owed until a VMRUN"
    );
    pool.entered(first);
    assert_eq!(pool.assign(&mut tag, ROOT_A, VP), at(1, 0));
}

#[test]
fn a_block_takes_a_fresh_asid_for_another_root_vp_or_cpu() {
    let mut pool = running(0, 15);
    let mut tag = Tag::stale();
    assert_eq!(pool.assign(&mut tag, ROOT_A, VP), at(2, 0));
    assert_eq!(pool.assign(&mut tag, ROOT_B, VP), at(3, 0));
    assert_eq!(pool.assign(&mut tag, ROOT_B, VP + 1), at(4, 0));
    let mut elsewhere = running(1, 15);
    let mut moved = Tag::stale();
    assert_eq!(elsewhere.assign(&mut moved, ROOT_A, VP), at(2, 0));
    assert_eq!(
        pool.assign(&mut moved, ROOT_A, VP),
        at(5, 0),
        "CPU 1's ASIDs aren't CPU 0's"
    );
    assert_eq!(elsewhere.assign(&mut moved, ROOT_A, VP), at(3, 0));
}

#[test]
fn a_partitions_flush_retires_only_the_asids_of_its_nested_root() {
    let mut pool = running(0, 15);
    let (mut a, mut b) = (Tag::stale(), Tag::stale());
    assert_eq!(pool.assign(&mut a, ROOT_A, VP), at(2, 0));
    assert_eq!(pool.assign(&mut b, ROOT_B, VP + 1), at(3, 0));
    pool.flush(Flush::Partition(ROOT_A));
    assert_eq!(pool.assign(&mut a, ROOT_A, VP), at(4, 0));
    assert_eq!(pool.assign(&mut b, ROOT_B, VP + 1), at(3, 0));
}

#[test]
fn a_vps_flush_retires_only_the_asids_of_its_tag() {
    let mut pool = running(0, 15);
    let (mut a, mut b) = (Tag::stale(), Tag::stale());
    assert_eq!(pool.assign(&mut a, ROOT_A, VP), at(2, 0));
    assert_eq!(pool.assign(&mut b, ROOT_A, VP + 1), at(3, 0));
    pool.flush(Flush::Vp(VP));
    assert_eq!(pool.assign(&mut a, ROOT_A, VP), at(4, 0));
    assert_eq!(pool.assign(&mut b, ROOT_A, VP + 1), at(3, 0));
}

#[test]
fn a_flush_of_everything_starts_a_generation_that_flushes_every_asid() {
    let mut pool = running(0, 15);
    let mut tag = Tag::stale();
    assert_eq!(pool.assign(&mut tag, ROOT_A, VP), at(2, 0));
    pool.flush(Flush::All);
    let next = pool.assign(&mut tag, ROOT_A, VP);
    assert_eq!(next, at(1, 1));
    pool.entered(next);
    assert_eq!(pool.assign(&mut tag, ROOT_A, VP), at(1, 0));
}

#[test]
fn a_cpu_that_runs_out_of_asids_starts_a_new_generation() {
    let mut pool = running(0, 2);
    let (mut a, mut b) = (Tag::stale(), Tag::stale());
    assert_eq!(pool.assign(&mut a, ROOT_A, VP), at(2, 0));
    assert_eq!(pool.assign(&mut b, ROOT_B, VP), at(1, 1));
    assert_eq!(
        pool.assign(&mut a, ROOT_A, VP),
        at(2, 1),
        "the old generation's tag is stale"
    );
}

#[test]
fn a_flush_between_assign_and_entered_stays_owed() {
    let mut pool = running(0, 15);
    let mut tag = Tag::stale();
    let r = pool.assign(&mut tag, ROOT_A, VP);
    pool.flush(Flush::All);
    pool.entered(r);
    assert_eq!(pool.assign(&mut tag, ROOT_A, VP), at(1, 1));
}

#[test]
fn a_cpu_hands_out_at_most_slots_less_one_asids_per_generation() {
    let mut pool = running(0, 0xffff);
    for vp in 2..SLOTS as u64 {
        assert_eq!(pool.assign(&mut Tag::stale(), ROOT_A, vp), at(vp as u32, 0));
    }
    assert_eq!(pool.assign(&mut Tag::stale(), ROOT_B, VP), at(1, 1));
}
