// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use super::slot::tests::{Frames, frame};
use super::slot::{Claim, Observed};
use super::*;

pub(super) fn directory() -> Directory<u64, Frames> {
    Directory::new(
        4,
        2,
        MsrRules {
            la57: false,
            star_low_reserved: true,
        },
        true,
    )
}

pub(super) fn create(d: &Directory<u64, Frames>, p: u64, i: u64) -> Claim<u64, Frames> {
    d.slot(p, i)
        .create(frame(), Tracked::assume_new())
        .ok()
        .unwrap()
        .0
}

#[test]
fn a_new_directory_has_no_partitions_and_no_vps() {
    let d = directory();
    for p in 0..4 {
        assert_eq!((d.phase(p), d.tsc_offset(p)), (Phase::None, 0));
        for i in [0, MAX_VPS - 1] {
            assert_eq!(d.slot(p, i).hold(0).err(), Some(Observed::Empty));
        }
    }
}

#[test]
fn each_vp_index_of_each_partition_has_its_own_slot() {
    let d = directory();
    let vps = [(0, 0), (0, 1), (1, 0), (3, MAX_VPS - 1)];
    for (n, &(p, i)) in vps.iter().enumerate() {
        let mut vp = create(&d, p, i);
        *vp.get_mut() = n as u64;
        d.slot(p, i).park(vp);
    }
    for (n, &(p, i)) in vps.iter().enumerate() {
        let mut held = d.slot(p, i).hold(0).ok().unwrap();
        assert_eq!(*held.get_mut(), n as u64);
        d.slot(p, i).park(held);
    }
    assert_eq!(d.slot(2, 0).hold(0).err(), Some(Observed::Empty));
}

#[test]
fn partitions_keep_their_phase_tsc_offset_msr_policy_and_hypercall_page() {
    let d = directory();
    d.set_phase(1, Phase::Setup);
    d.set_phase(2, Phase::Finalized);
    d.set_words(2, Some(u64::MAX), None, None, Tracked::assume_new());
    d.set_msrs(3, 0b101);
    d.set_words(
        1,
        None,
        Some((0x8100_0000_0000_0000, 0x1001)),
        None,
        Tracked::assume_new(),
    );
    assert_eq!(
        [d.phase(0), d.phase(1), d.phase(2)],
        [Phase::None, Phase::Setup, Phase::Finalized]
    );
    assert_eq!([d.tsc_offset(1), d.tsc_offset(2)], [0, u64::MAX]);
    assert_eq!([d.msrs(2), d.msrs(3)], [0, 0b101]);
    assert_eq!(
        [
            d.guest_os_id(1),
            d.hypercall_msr(1),
            d.guest_os_id(2),
            d.hypercall_msr(2)
        ],
        [0x8100_0000_0000_0000, 0x1001, 0, 0]
    );
    d.set_phase(2, Phase::None);
    assert_eq!(d.phase(2), Phase::None);
}

#[test]
fn a_take_clears_only_its_own_vps_stale_mark() {
    let d = directory();
    let vps = [(0, 0), (0, 63), (0, 64), (3, MAX_VPS - 1)];
    for &(p, i) in &vps {
        assert!(!d.take_stale(p, i), "a new directory's VPs aren't stale");
        d.mark_stale(p, i);
    }
    d.mark_stale(0, 0);
    assert!(!d.take_stale(1, 0), "a mark is its own partition's");
    assert!(!d.take_stale(0, 1), "and its own VP's");
    for &(p, i) in &vps {
        assert!(d.take_stale(p, i));
        assert!(!d.take_stale(p, i), "the take cleared it");
    }
    d.mark_stale(3, 5);
    d.set_phase(3, Phase::Setup);
    assert!(!d.take_stale(3, 5), "a new partition has no stale VPs");
}

#[test]
fn the_right_to_write_a_partitions_words_is_handed_out_once() {
    let d = directory();
    assert!(d.writer(1).is_some());
    assert!(d.writer(1).is_none());
    assert!(d.writer(2).is_some());
}

#[test]
fn a_read_of_the_offset_and_the_synthetic_msrs_waits_out_a_write_in_progress() {
    let d = directory();
    d.set_words(
        1,
        Some(5),
        Some((0x8100_0000_0000_0000, 0x1001)),
        Some(0x2001),
        Tracked::assume_new(),
    );
    // A lock holder's write, partway: the count stays odd until all its words are stored.
    d.set_count(1, 3);
    std::thread::scope(|scope| {
        let readers = [
            scope.spawn(|| d.tsc_offset(1)),
            scope.spawn(|| d.guest_os_id(1)),
            scope.spawn(|| d.hypercall_msr(1)),
            scope.spawn(|| d.reference_tsc(1)),
        ];
        std::thread::sleep(std::time::Duration::from_millis(50));
        // Release the write before asserting, so that a reader that doesn't wait fails the test
        // rather than leaving the others spinning.
        let waited = readers.iter().all(|r| !r.is_finished());
        d.set_count(1, 4);
        assert!(waited, "no read returns during a write");
        assert_eq!(
            readers.map(|r| r.join().unwrap()),
            [5, 0x8100_0000_0000_0000, 0x1001, 0x2001]
        );
    });
}
