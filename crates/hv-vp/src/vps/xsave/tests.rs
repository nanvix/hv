// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

/// An XSAVE state of components `e`, which XRSTORS takes.
fn state(e: u64) -> Page {
    let mut s = [0; 4096];
    s[24..28].copy_from_slice(&0x1f80u32.to_le_bytes());
    s[512..520].copy_from_slice(&(e & 3).to_le_bytes());
    s[520..528].copy_from_slice(&(e | 1 << 63).to_le_bytes());
    s
}

#[test]
fn a_state_is_taken_only_as_a_compacted_area_of_the_vps_components() {
    let take = |s: &Page| takes(0x7, s, Ghost::assume_new());
    assert!(take(&state(0x7)));
    // Another format or other components.
    assert!(!take(&state(0x3)));
    let mut s = state(0x7);
    s[527] = 0;
    assert!(!take(&s));
    // XSTATE_BV with a component that the VP doesn't have.
    let mut s = state(0x7);
    s[512] = 0x8;
    assert!(!take(&s));
    // A reserved byte of the header, or a reserved bit of MXCSR.
    let mut s = state(0x7);
    s[575] = 1;
    assert!(!take(&s));
    let mut s = state(0x7);
    s[26] = 1;
    assert!(!take(&s));
}

#[test]
fn a_reset_area_holds_mxcsr_sse_and_the_compacted_format() {
    let area = reset_area(0xe7);
    assert_eq!(u32::from_le_bytes(area[24..28].try_into().unwrap()), 0x1f80);
    assert_eq!(area[512], 2);
    let xcomp = u64::from_le_bytes(area[520..528].try_into().unwrap());
    assert_eq!(xcomp, 0x8000_0000_0000_00e7);
    let others = area
        .iter()
        .enumerate()
        .filter(|&(k, _)| !(24..26).contains(&k) && k != 512 && !(520..528).contains(&k));
    assert!(others.clone().all(|(_, &byte)| byte == 0));
    assert_eq!(others.count(), 4096 - 11);
}
