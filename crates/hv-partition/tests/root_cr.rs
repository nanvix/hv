// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's control registers: the values it runs with, and the ones it sees.

use hv_partition::root::cr::{CR4_OWNED, actual_cr0, actual_cr4, visible_cr4};

#[test]
fn init_state_runs_with_ne_and_vmxe() {
    assert_eq!(actual_cr0(0x6000_0010), 0x6000_0030);
    assert_eq!(actual_cr4(0), 0x2000);
    assert_eq!(visible_cr4(0x2000), 0);
}

#[test]
fn a_linux_root_reads_back_its_own_cr4() {
    let linux = 0x0037_0ee0;
    assert_eq!(actual_cr4(linux), 0x0037_2ee0);
    assert_eq!(visible_cr4(actual_cr4(linux)), linux);
    assert_eq!(actual_cr0(0x8005_0033), 0x8005_0033);
}

#[test]
fn owned_bits_never_reach_the_hardware() {
    assert_eq!(actual_cr4(!0) & CR4_OWNED, 0x2000);
    for hidden in [1 << 14, 1 << 25, 1 << 32] {
        assert_eq!(actual_cr4(hidden), 0x2000, "{hidden:#x}");
    }
    assert_eq!(visible_cr4(!0) & CR4_OWNED, 0);
}
