// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Executable counterparts of hv-hwspec's model of VMRUN's consistency checks
//! (`hv_hwspec::svm::vmrun`), each verified to compute its spec function, so that hv can check a
//! VMCB before it enters a guest with it (T8), as hv-vmx's checks do for VM entry. They take the
//! processor's capabilities as the model states them, with a physical-address width below 64 bits,
//! which every processor has.

use hv_hwspec::svm::caps::SvmCaps;
use vstd::prelude::*;

use crate::bits::{bit, bits, mask};
use crate::vmcb::{Control, Save};

#[cfg(test)]
mod tests;

verus! {

/// `caps::phys_addr_ok`: `addr` lies below the maximum supported physical address.
fn phys_addr_ok(caps: &SvmCaps, addr: u64) -> (r: bool)
    requires
        caps.phys_width < 64,
    ensures
        r == hv_hwspec::svm::caps::phys_addr_ok(*caps, addr),
{
    addr >> caps.phys_width == 0
}

/// `vmrun::cr3_ok`: the guest's CR3 sets no bit that VMRUN requires to be zero.
fn cr3_ok(caps: &SvmCaps, s: &Save) -> (r: bool)
    requires
        caps.phys_width < 64,
    ensures
        r == hv_hwspec::svm::vmrun::cr3_ok(*caps, s@),
{
    if bit(s.efer, 10) {
        s.cr3 & mask(63, 52) == 0 && phys_addr_ok(caps, s.cr3)
    } else {
        s.cr3 >> 32 == 0
    }
}

/// `vmrun::save_ok`: guest state `s` passes VMRUN's consistency checks.
pub fn save_ok(caps: &SvmCaps, s: &Save) -> (r: bool)
    requires
        caps.phys_width < 64,
    ensures
        r == hv_hwspec::svm::vmrun::save_ok(*caps, s@),
{
    let (efer, cr0, cr4, cs) = (s.efer, s.cr0, s.cr4, s.cs.attributes as u64);
    let lme_pg = bit(efer, 8) && bit(cr0, 31);
    let efer_ok = bit(efer, 12) && efer & !caps.efer_supported == 0 && (caps.long_mode || (!bit(
        efer,
        8,
    ) && !bit(efer, 10))) && bit(efer, 10) == lme_pg;
    let cr_ok = cr0 >> 32 == 0 && (!bit(cr0, 29) || bit(cr0, 30)) && cr3_ok(caps, s) && cr4
        & !caps.cr4_supported == 0;
    let dr_ok = s.dr6 >> 32 == 0 && s.dr7 >> 32 == 0;
    let long_ok = !lme_pg || (bit(cr4, 5) && bit(cr0, 0) && !(bit(cs, 9) && bit(cs, 10)));
    let cet_ok = s.s_cet & mask(63, 2) == 0 && (!bit(cr4, 23) || (bit(cr0, 16) && !bit(
        s.rflags,
        17,
    )));
    efer_ok && cr_ok && dr_ok && long_ok && cet_ok
}

/// `vmrun::map_ok`: the address right after a permission map at `base`, of `size` bytes, is a
/// supported physical address, so that the map's last byte lies below the highest one.
fn map_ok(caps: &SvmCaps, base: u64, size: u64) -> (r: bool)
    requires
        caps.phys_width < 64,
        1 <= size,
    ensures
        r == hv_hwspec::svm::vmrun::map_ok(*caps, base, size),
{
    match (base & !0xfffu64).checked_add(size) {
        Some(end) => phys_addr_ok(caps, end),
        None => false,
    }
}

/// `event::injection_ok`: VMRUN delivers EVENTINJ `e` rather than refusing it, for a guest in
/// protected mode if `protected`, and in 64-bit mode if `mode64`.
fn injection_ok(e: u64, protected: bool, mode64: bool) -> (r: bool)
    ensures
        r == hv_hwspec::svm::event::injection_ok(e, protected, mode64),
{
    let (kind, vector) = (bits(e, 10, 8), bits(e, 7, 0));
    let exception = kind == 3;
    let pushes = vector == 8 || vector == 10 || vector == 11 || vector == 12 || vector == 13
        || vector == 14 || vector == 17 || vector == 21;
    let vector_ok = vector <= 21 && vector != 2 && vector != 9 && vector != 15 && vector != 20 && !(
    mode64 && (vector == 4 || vector == 5));
    !bit(e, 31) || ((kind == 0 || kind == 2 || exception || kind == 4) && (!exception || vector_ok)
        && bit(e, 11) == (exception && pushes && protected) && bits(e, 30, 12) == 0)
}

/// `vmrun::control_ok`: controls `c` pass VMRUN's checks, for guest state `s`.
pub fn control_ok(caps: &SvmCaps, c: &Control, s: &Save) -> (r: bool)
    requires
        caps.phys_width < 64,
    ensures
        r == hv_hwspec::svm::vmrun::control_ok(*caps, c@, s@),
{
    let mode64 = bit(s.efer, 10) && bit(s.cs.attributes as u64, 9);
    let maps_ok = map_ok(caps, c.iopm_base_pa, 0x3000) && map_ok(caps, c.msrpm_base_pa, 0x2000);
    let asid_ok = 0 < c.guest_asid && c.guest_asid < caps.nasid;
    bit(c.intercept_misc2 as u64, 0) && maps_ok && injection_ok(
        c.event_injection,
        bit(s.cr0, 0),
        mode64,
    ) && asid_ok
}

/// `vmrun::pat_ok`: each entry of `pat` holds a memory type, with its reserved bits zero.
fn pat_ok(pat: u64) -> (r: bool)
    ensures
        r == hv_hwspec::svm::vmrun::pat_ok(pat),
{
    let mut i: u64 = 0;
    while i < 8
        invariant
            i <= 8,
            forall|j: u64|
                j < i ==> {
                    let e = #[trigger] hv_hwspec::svm::vmrun::pat_entry(pat, j);
                    e <= 7 && e != 2 && e != 3
                },
        decreases 8 - i,
    {
        let e = (pat >> (8 * i)) & 0xff;
        if e > 7 || e == 2 || e == 3 {
            assert(hv_hwspec::svm::vmrun::pat_entry(pat, i) == e);
            return false;
        }
        i += 1;
    }
    true
}

/// `vmrun::nested_ok`: nested paging passes VMRUN's checks, for controls `c` and guest state `s`.
pub fn nested_ok(caps: &SvmCaps, c: &Control, s: &Save) -> (r: bool)
    requires
        caps.phys_width < 64,
    ensures
        r == hv_hwspec::svm::vmrun::nested_ok(*caps, c@, s@),
{
    bit(caps.features as u64, 0) && c.nested_cr3 & (mask(63, 52) | mask(11, 0)) == 0
        && phys_addr_ok(caps, c.nested_cr3) && pat_ok(s.g_pat)
}

/// `vmrun::vmcb_modeled`: a VMCB with control area `c` and state-save area `s` is within the model
/// of VMRUN's checks.
pub fn vmcb_modeled(caps: &SvmCaps, c: &Control, s: &Save) -> (r: bool)
    ensures
        r == hv_hwspec::svm::vmrun::vmcb_modeled(
            *caps,
            hv_hwspec::svm::vmcb::Vmcb { control: c@, save: s@ },
        ),
{
    let vintr = mask(3, 0) | mask(8, 8) | mask(20, 16) | mask(24, 24) | mask(39, 32);
    c.nested_control == 1 && c.virtualization_extensions == 0 && c.virtual_interrupt & !vintr == 0
        && c.interrupt_state & !1u64 == 0 && c.vmcb_clean == 0 && c.tlb_control <= 1 && (bit(
        caps.features as u64,
        20,
    ) || s.spec_ctrl == 0)
}

/// `vmrun::vmrun_checks_pass`: VMRUN with a VMCB whose control area is `c` and whose state-save
/// area is `s` passes its consistency checks, and enters the guest rather than exiting with
/// VMEXIT_INVALID. The areas needn't be a VMCB's own: the entry checks compose them.
pub fn vmrun_checks_pass(caps: &SvmCaps, c: &Control, s: &Save) -> (r: bool)
    requires
        caps.phys_width < 64,
    ensures
        r == hv_hwspec::svm::vmrun::vmrun_checks_pass(
            *caps,
            hv_hwspec::svm::vmcb::Vmcb { control: c@, save: s@ },
        ),
{
    vmcb_modeled(caps, c, s) && save_ok(caps, s) && control_ok(caps, c, s) && nested_ok(caps, c, s)
}

} // verus!
