// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's control registers: the values it runs with, and the ones it sees.

use hv_partition::root::cr::{
    CR0_NE, CR4_CET, CR4_FRED, CR4_OWNED, CR4_SMXE, CR4_UINTR, CR4_VMXE, actual_cr0, actual_cr4,
    cr0_owned, cr0_runs, cr0_shadow, cr4_mask, cr4_owned, visible_cr4,
};

#[test]
fn init_state_runs_with_ne_and_vmxe() {
    assert_eq!(actual_cr0(0x6000_0010), 0x6000_0030);
    assert_eq!(actual_cr4(0, CR4_VMXE), 0x2000);
    assert_eq!(visible_cr4(0x2000), 0);
}

#[test]
fn a_linux_root_reads_back_its_own_cr4() {
    let linux = 0x0037_0ee0;
    assert_eq!(actual_cr4(linux, CR4_VMXE), 0x0037_2ee0);
    assert_eq!(visible_cr4(actual_cr4(linux, CR4_VMXE)), linux);
    assert_eq!(actual_cr0(0x8005_0033), 0x8005_0033);
}

/// Under SVM, which fixes no CR4 bit and reserves bit 13, the root runs with its own CR4, and
/// still with NE, as hv's policy keeps it on both backends.
#[test]
fn under_svm_the_root_runs_without_vmxe() {
    let linux = 0x0037_0ee0;
    assert_eq!(actual_cr4(0, 0), 0);
    assert_eq!(actual_cr4(linux, 0), linux);
    assert_eq!(visible_cr4(actual_cr4(linux, 0)), linux);
    assert_eq!(actual_cr0(0x10), 0x30);
}

/// The root's NW lives in its read shadow, which keeps it across entries, while PE and PG follow
/// the CR0 that it runs with, which never has NW.
#[test]
fn the_roots_nw_stays_in_the_read_shadow() {
    assert_eq!(cr0_runs(0x6000_0031), 0x4000_0031);
    assert_eq!(cr0_shadow(0x4000_0031, 0x2000_0000), 0x2000_0021);
    assert_eq!(cr0_shadow(0x8005_0033, 0x2000_0001), 0xa000_0021);
    assert_eq!(cr0_shadow(0x6000_0030, 0), 0x20);
}

/// hv owns NE on both backends, with a read shadow that keeps it set: the root reads NE set, a
/// write that keeps NE changes no owned bit, and one that clears it changes one, so it exits to
/// hv, which raises #GP, rather than running natively or being completed by an SVM backend.
#[test]
fn clearing_the_roots_ne_exits() {
    let owned = cr0_owned(cr0_shadow(0x30, 0));
    assert_eq!(owned.visible(0x30), 0x30);
    assert_eq!((0x30 ^ owned.shadow) & owned.mask, 0);
    assert_eq!((0x10 ^ owned.shadow) & owned.mask, CR0_NE);
}

/// Of the CR4 bits that hv owns, only VMXE, which VMX operation needs, reaches the hardware, and only
/// under VMX, and the root reads none of them.
#[test]
fn hidden_bits_never_reach_the_hardware() {
    assert_eq!(actual_cr4(!0, CR4_VMXE) & CR4_OWNED, 0x2000);
    assert_eq!(actual_cr4(!0, 0) & CR4_OWNED, 0);
    for hidden in [CR4_SMXE, CR4_UINTR, CR4_FRED] {
        assert_eq!(actual_cr4(hidden, CR4_VMXE), 0x2000, "{hidden:#x}");
        assert_eq!(actual_cr4(hidden, 0), 0, "{hidden:#x}");
    }
    assert_eq!(visible_cr4(!0) & CR4_OWNED, 0);
}

/// hv owns CET's bit only where the root's CPUID view hides CET, so that no write that a backend
/// completes can enable it there.
#[test]
fn hv_owns_cet_where_the_view_hides_it() {
    assert_eq!(cr4_mask(false), CR4_OWNED);
    assert_eq!(cr4_mask(true), CR4_OWNED | CR4_CET);
    assert_eq!(cr4_owned(true).mask, 0x1_0280_6000);
    assert_eq!(cr4_owned(false).shadow, 0);
}
