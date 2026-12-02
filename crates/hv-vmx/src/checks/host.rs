// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The checks on the host-state area (`hv_hwspec::vmx::host`, SDM Vol. 3C §29.2.2 to §29.2.4).

use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::host::VmcsHost;
use vstd::prelude::*;

use crate::bits::bit;
use crate::caps::Caps;
use crate::checks::caps::{canonical, cr0_fixed_ok, cr3_ok, cr4_fixed_ok, efer_ok, pat_ok};

verus! {

/// hwspec's `CR0_NW_CD`: CR0.NW and CR0.CD, which VM entries don't check.
pub const CR0_NW_CD: u64 = 0x6000_0000;

/// `hv_hwspec::vmx::host::host_control_registers_ok`: the checks on the host control registers
/// and MSRs.
pub fn host_control_registers_ok(caps: &Caps, c: &VmcsControls, h: &VmcsHost) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::host::host_control_registers_ok(caps@, *c, *h),
{
    proof {
        use_type_invariant(caps);
    }
    let exit = c.exit as u64;
    let width = caps.vmx.maxphyaddr - caps.vmx.tme_keyid_bits;
    let crs_ok = cr0_fixed_ok(caps, h.cr0, CR0_NW_CD) && cr4_fixed_ok(caps, h.cr4) && (!bit(
        h.cr4,
        23,
    ) || bit(h.cr0, 16)) && cr3_ok(caps, h.cr3, width);
    let sysenter_ok = canonical(caps, h.sysenter_esp) && canonical(caps, h.sysenter_eip);
    let pat_ok = !bit(exit, 19) || pat_ok(h.pat);
    let efer_ok = !bit(exit, 21) || (efer_ok(caps, h.efer) && bit(h.efer, 10) == bit(exit, 9)
        && bit(h.efer, 8) == bit(exit, 9));
    crs_ok && sysenter_ok && pat_ok && efer_ok
}

/// `hv_hwspec::vmx::host::host_selector_ok`: whether a host selector has RPL and TI clear.
pub fn host_selector_ok(selector: u16) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::host::host_selector_ok(selector),
{
    selector & 7 == 0
}

/// `hv_hwspec::vmx::host::host_segments_ok`: the checks on the host segment and descriptor-table
/// registers.
pub fn host_segments_ok(caps: &Caps, c: &VmcsControls, h: &VmcsHost) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::host::host_segments_ok(caps@, *c, *h),
{
    let selectors_ok = host_selector_ok(h.cs) && host_selector_ok(h.ss) && host_selector_ok(h.ds)
        && host_selector_ok(h.es) && host_selector_ok(h.fs) && host_selector_ok(h.gs)
        && host_selector_ok(h.tr);
    let null_ok = h.cs != 0 && h.tr != 0 && (bit(c.exit as u64, 9) || h.ss != 0);
    let bases_ok = canonical(caps, h.fs_base) && canonical(caps, h.gs_base) && canonical(
        caps,
        h.tr_base,
    ) && canonical(caps, h.gdtr_base) && canonical(caps, h.idtr_base);
    selectors_ok && null_ok && bases_ok
}

/// `hv_hwspec::vmx::host::host_state_ok`: the checks on the host-state area, for a VM entry
/// from IA-32e mode (`host_address_space_ok`), whose host RIP must be canonical for the paging
/// mode of the host CR4 field (`host_rip_canonical`).
pub fn host_state_ok(caps: &Caps, c: &VmcsControls, h: &VmcsHost) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::host::host_state_ok(caps@, *c, *h),
{
    let width: u64 = if bit(h.cr4, 12) {
        57
    } else {
        48
    };
    let high = h.rip >> (width - 1);
    let rip_ok = high == 0 || high == u64::MAX >> (width - 1);
    let address_space_ok = bit(c.exit as u64, 9) && bit(h.cr4, 5) && rip_ok;
    host_control_registers_ok(caps, c, h) && host_segments_ok(caps, c, h) && address_space_ok
}

} // verus!
