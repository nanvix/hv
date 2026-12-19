// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;

use hv_hwspec::svm::caps::SvmCaps;

use super::vmrun_checks_pass;
use crate::vmcb::Vmcb;

/// A processor with nested paging, long mode, and 48-bit physical addresses, which supports CR4's
/// and EFER's bits that the tests' guests set, and GuestSpecCtrl if `spec_ctrl`.
fn caps(spec_ctrl: bool) -> SvmCaps {
    SvmCaps {
        revision: 1,
        nasid: 0x8000,
        features: if spec_ctrl { 1 | (1 << 20) } else { 1 },
        long_mode: true,
        phys_width: 48,
        linear_width: 48,
        guest_phys_width: 48,
        cr4_supported: 0x7ff,
        efer_supported: 0x1d01,
    }
}

/// Whether a VMCB for a 64-bit guest, which passes VMRUN's checks, still does once `change` has
/// changed it, on a processor with GuestSpecCtrl if `spec_ctrl`.
fn passes_on(spec_ctrl: bool, change: impl FnOnce(&mut Vmcb)) -> bool {
    // SAFETY: a VMCB is integers, for which zero is a value.
    let mut v = Box::new(unsafe { core::mem::zeroed::<Vmcb>() });
    let c = &mut v.control;
    (c.intercept_misc2, c.guest_asid, c.nested_control) = (1, 1, 1);
    (c.iopm_base_pa, c.msrpm_base_pa, c.nested_cr3) = (0x10_0000, 0x10_3000, 0x20_0000);
    let s = &mut v.save;
    // SVME, LME, and LMA; PG, ET, and PE; PAE; a 64-bit code segment; and the power-up PAT.
    (s.efer, s.cr0, s.cr4) = (0x1500, 0x8000_0011, 0x20);
    (s.cs.attributes, s.g_pat) = (0x29b, 0x0007_0406_0007_0406);
    change(&mut v);
    vmrun_checks_pass(&caps(spec_ctrl), &v.control, &v.save)
}

/// `passes_on` a processor without GuestSpecCtrl.
fn passes(change: impl FnOnce(&mut Vmcb)) -> bool {
    passes_on(false, change)
}

#[test]
fn a_64_bit_guest_passes() {
    assert!(passes(|_| {}));
}

#[test]
fn the_guest_state_needs_svme_and_consistent_long_mode() {
    assert!(!passes(|v| v.save.efer &= !0x1000));
    // LMA without CR0.PG, and PG and LME without PAE.
    assert!(!passes(|v| v.save.cr0 &= !0x8000_0000));
    assert!(!passes(|v| v.save.cr4 = 0));
    // CS with both L and D.
    assert!(!passes(|v| v.save.cs.attributes |= 0x400));
    assert!(!passes(|v| v.save.dr7 = 1 << 32));
}

#[test]
fn the_controls_need_vmrun_intercepted_an_asid_and_addressable_maps() {
    assert!(!passes(|v| v.control.intercept_misc2 = 0));
    assert!(!passes(|v| v.control.guest_asid = 0));
    assert!(!passes(|v| v.control.guest_asid = 0x8000));
    // The MSRPM's last byte at or above 2^48.
    assert!(!passes(|v| v.control.msrpm_base_pa = 0xffff_ffff_f000));
    // Its last byte at 2^48 - 1, the highest address, which the model takes VMRUN to refuse, and
    // the page below.
    assert!(!passes(|v| v.control.msrpm_base_pa = 0xffff_ffff_e000));
    assert!(passes(|v| v.control.msrpm_base_pa = 0xffff_ffff_d000));
}

#[test]
fn an_injection_must_be_one_that_vmrun_delivers() {
    // An external interrupt to vector 0x20.
    assert!(passes(|v| v.control.event_injection = 0x8000_0020));
    // Reserved type 1, and #GP without its error code.
    assert!(!passes(|v| v.control.event_injection = 0x8000_0120));
    assert!(!passes(|v| v.control.event_injection = 0x8000_030d));
    assert!(passes(|v| v.control.event_injection = 0x8000_0b0d));
}

#[test]
fn nested_paging_needs_an_aligned_root_and_a_valid_pat() {
    assert!(!passes(|v| v.control.nested_cr3 |= 0x18));
    assert!(!passes(|v| v.save.g_pat = 0x0007_0406_0007_0402));
}

#[test]
fn the_vmcb_stays_within_the_model() {
    assert!(!passes(|v| v.control.vmcb_clean = 1));
    assert!(!passes(|v| v.control.tlb_control = 3));
    assert!(!passes(|v| v.control.interrupt_state = 2));
    // SPEC_CTRL's field is only for processors with GuestSpecCtrl.
    assert!(!passes(|v| v.save.spec_ctrl = 1));
    assert!(passes_on(true, |v| v.save.spec_ctrl = 1));
}
