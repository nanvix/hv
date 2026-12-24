// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::soft::{merge, stale};
use super::*;
use crate::caps::discover;
use crate::fixtures::{NESTED, host, root_choice};
use crate::vmcs::{
    Checked, SOFT_ALL, SOFT_CR2, SOFT_DR0, SOFT_DR1, SOFT_DR2, SOFT_DR3, SOFT_DR6, Soft, Unchecked,
    controls, real_mode_guest,
};

#[test]
fn an_exit_leaves_the_cr_bits_that_hv_owns() {
    let caps = discover(&NESTED).unwrap();
    let checked = Checked {
        controls: controls(&caps, &root_choice()),
        host: host(),
        guest: real_mode_guest(&caps, 0x8000, 0),
    };
    let unchecked = Unchecked {
        rsp: 0,
        guest_sysenter_cs: 0,
        host_sysenter_cs: 0,
        exception_bitmap: 0,
        pf_error_code_mask: 0,
        pf_error_code_match: 0,
        cr0_mask: 0x6000_0000,
        cr0_read_shadow: 0,
        cr4_mask: 0x2000,
        cr4_read_shadow: 0,
        tsc_offset: 0,
        xss_exiting: 0,
    };
    let mut vmcs = Vmcs::new(0x0040_0000, checked, unchecked);
    // VM entry doesn't load CR0.CD and NW from the field (§28.3.2.1), so an exit can save a CR0
    // without them although hv set them. The bits that the guest owns keep what the exit saved.
    vmcs.checked.guest.cr0 = 0x11;
    vmcs.checked.guest.cr4 = 0x2_0000;
    keep_owned(&mut vmcs, 0x6000_0030, 0x2000);
    assert_eq!(vmcs.checked.guest.cr0, 0x6000_0011);
    assert_eq!(vmcs.checked.guest.cr4, 0x2_2000);
}

/// CR2, DR0 to DR3, and DR6 of `s`, to compare.
fn regs(s: &Soft) -> (u64, [u64; 4], u64) {
    (s.cr2, s.dr, s.dr6)
}

#[test]
fn a_merge_takes_exactly_the_soft_registers_in_its_mask() {
    let mine = Soft {
        cr2: 1,
        dr: [2, 3, 4, 5],
        dr6: 6,
    };
    let theirs = Soft {
        cr2: 11,
        dr: [12, 13, 14, 15],
        dr6: 16,
    };
    assert_eq!(regs(&merge(mine, &theirs, 0)), regs(&mine));
    assert_eq!(regs(&merge(mine, &theirs, SOFT_ALL)), regs(&theirs));
    assert_eq!(regs(&merge(mine, &theirs, SOFT_CR2)), (11, [2, 3, 4, 5], 6));
    assert_eq!(regs(&merge(mine, &theirs, SOFT_DR0)), (1, [12, 3, 4, 5], 6));
    assert_eq!(regs(&merge(mine, &theirs, SOFT_DR1)), (1, [2, 13, 4, 5], 6));
    assert_eq!(regs(&merge(mine, &theirs, SOFT_DR2)), (1, [2, 3, 14, 5], 6));
    assert_eq!(regs(&merge(mine, &theirs, SOFT_DR3)), (1, [2, 3, 4, 15], 6));
    assert_eq!(regs(&merge(mine, &theirs, SOFT_DR6)), (1, [2, 3, 4, 5], 16));
    // The root coming back from a child after hv set its CR2 and DR6 takes those two from its
    // block, and keeps the rest as the processor saved them.
    assert_eq!(
        regs(&merge(mine, &theirs, SOFT_CR2 | SOFT_DR6)),
        (11, [2, 3, 4, 5], 16)
    );
}

#[test]
fn only_a_soft_register_in_the_mask_that_may_differ_is_written() {
    // Outside the mask, never.
    assert!(!stale(SOFT_DR0, SOFT_CR2, true, 1, 2));
    assert!(!stale(SOFT_DR0, SOFT_CR2, false, 1, 2));
    // In it, when the processor holds another value, or hv doesn't know what it holds.
    assert!(!stale(SOFT_CR2, SOFT_CR2, true, 7, 7));
    assert!(stale(SOFT_CR2, SOFT_CR2, true, 7, 8));
    assert!(stale(SOFT_CR2, SOFT_CR2, false, 7, 7));
    assert!(stale(SOFT_CR2, SOFT_CR2, false, 7, 8));
    assert!(!stale(SOFT_ALL, SOFT_DR6, true, 0xffff_0ff0, 0xffff_0ff0));
    assert!(stale(SOFT_ALL, SOFT_DR6, true, 0, 0xffff_0ff0));
}
