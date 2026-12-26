// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec;
use std::vec::Vec;

use super::*;

/// The MTRRs that hv keeps, by MSR, with their TLFS register names: IA32_MTRR_DEF_TYPE, the 8
/// variable ranges' bases and masks, and the 11 fixed ranges.
fn mtrrs() -> Vec<(u32, u32)> {
    let mut m = vec![(0x2ff, 0x0008_000e)];
    for n in 0..8 {
        m.push((0x200 + 2 * n, 0x0008_0010 + n));
        m.push((0x201 + 2 * n, 0x0008_0040 + n));
    }
    m.extend([
        (0x250, 0x0008_0070),
        (0x258, 0x0008_0071),
        (0x259, 0x0008_0072),
    ]);
    m.extend((0..8).map(|n| (0x268 + n, 0x0008_0073 + n)));
    m
}

#[test]
fn each_mtrr_that_hv_keeps_has_its_own_slot_under_its_tlfs_name() {
    let m = mtrrs();
    assert_eq!(m.len(), 28);
    let mut used = [false; 28];
    for (msr, register) in m {
        let k = slot(msr).unwrap_or_else(|| panic!("MSR {msr:#x} has no slot"));
        assert!(!used[k], "MSR {msr:#x} shares slot {k}");
        used[k] = true;
        assert_eq!(name(k), register, "MSR {msr:#x}");
        assert!(answered(msr));
    }
}

#[test]
fn hv_answers_mtrrcap_and_syscfg_but_not_the_variable_ranges_past_eight() {
    assert!(answered(0xfe) && answered(0xc001_0010));
    assert_eq!((slot(0xfe), slot(0xc001_0010)), (None, None));
    for msr in [
        0x1ff, 0x210, 0x21f, 0x24f, 0x251, 0x25a, 0x267, 0x270, 0x2fe, 0x300,
    ] {
        assert!(!answered(msr), "MSR {msr:#x}");
    }
}
