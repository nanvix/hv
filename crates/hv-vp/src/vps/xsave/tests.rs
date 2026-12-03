// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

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
