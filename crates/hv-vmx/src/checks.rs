// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Executable counterparts of hv-hwspec's VM-entry checks (`hv_hwspec::vmx`), each verified to
//! compute its spec function, so that hv can check a VMCS before it enters a guest with it (T8).

use hv_hwspec::vmx::entry::Vmcs;
use vstd::prelude::*;

use crate::caps::Caps;

pub mod caps;
pub mod controls;
pub mod guest;
pub mod host;

verus! {

/// `hv_hwspec::vmx::entry::vm_entry_checks_pass`: whether a VM entry with VMCS `v` passes every
/// VM-entry check, with VMLAUNCH if `resume` is false and VMRESUME otherwise.
pub fn vm_entry_checks_pass(caps: &Caps, v: &Vmcs, launched: bool, resume: bool) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::entry::vm_entry_checks_pass(caps@, *v, launched, resume),
{
    let modeled = controls::controls_modeled(&v.controls) && guest::guest_modeled(&v.guest);
    resume == launched && modeled && controls::controls_ok(caps, &v.controls, v.guest.cr0)
        && host::host_state_ok(caps, &v.controls, &v.host) && guest::guest_state_ok(
        caps,
        &v.controls,
        &v.guest,
    )
}

} // verus!
