// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::fixtures::shadow;

#[test]
fn an_exit_leaves_the_cr_bits_that_hv_owns() {
    let mut vmcs = shadow();
    // VM entry doesn't load CR0.CD and NW from the field (§28.3.2.1), so an exit can save a CR0
    // without them although hv set them. The bits that the guest owns keep what the exit saved.
    vmcs.checked.guest.cr0 = 0x11;
    vmcs.checked.guest.cr4 = 0x2_0000;
    keep_owned(&mut vmcs, 0x6000_0030, 0x2000);
    assert_eq!(vmcs.checked.guest.cr0, 0x6000_0011);
    assert_eq!(vmcs.checked.guest.cr4, 0x2_2000);
}
