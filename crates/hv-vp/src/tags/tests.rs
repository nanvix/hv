// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn every_vp_of_partitions_1_to_255_takes_a_vpid_of_its_own() {
    let mut taken = alloc::vec![false; LAST_VP_TAG as usize + 1];
    for p in 1..=TAGGED_PARTITIONS as u16 {
        for i in 0..MAX_VPS as u32 {
            let t = own_vp_tag(p, i);
            assert!((FIRST_OWN_VP_TAG..=LAST_VP_TAG).contains(&t));
            assert!(
                !taken[t as usize],
                "VP {i} of partition {p} takes VPID {t} again"
            );
            taken[t as usize] = true;
        }
    }
}

#[test]
fn partitions_255_apart_share_own_tags() {
    assert_eq!(own_vp_tag(1, 7), own_vp_tag(256, 7));
    assert_eq!(own_vp_tag(0, 0), FIRST_OWN_VP_TAG);
    assert_eq!(
        own_vp_tag(u16::MAX, MAX_VPS as u32 - 1),
        own_vp_tag(0, MAX_VPS as u32 - 1)
    );
}

#[test]
fn a_backend_without_own_tags_gives_every_vp_the_shared_one() {
    assert_eq!(child_vp_tag(false, 3, 4), CHILD_VP_TAG);
    assert_eq!(child_vp_tag(true, 3, 4), own_vp_tag(3, 4));
}
