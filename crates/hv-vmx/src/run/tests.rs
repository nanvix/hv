// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::caps::discover;
use crate::fixtures::{NESTED, host, root_choice};
use crate::vmcs::{Checked, Unchecked, controls, real_mode_guest};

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
