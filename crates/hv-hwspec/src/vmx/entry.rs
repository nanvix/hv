// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VM-entry checks as a whole (SDM Vol. 3C §29.1 to §29.3), which T8 is stated against.

use crate::vmx::controls::*;
use crate::vmx::guest::*;
use crate::vmx::host::*;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::vmx::caps::*;

verus! {

/// The VMCS fields that VM-entry checks read.
pub struct Vmcs {
    pub controls: VmcsControls,
    pub host: VmcsHost,
    pub guest: VmcsGuest,
}

/// Whether VMCS `v` is within the model.
pub open spec fn vmcs_modeled(v: Vmcs) -> bool {
    controls_modeled(v.controls) && guest_modeled(v.guest)
}

/// Whether a VM entry with VMCS `v` passes every VM-entry check, so that it enters the guest
/// (§29.1 to §29.3): VMLAUNCH (`resume` is false) needs the VMCS's launch state to be clear, and
/// VMRESUME needs it to be launched. The model covers VM entries that hv executes in 64-bit mode
/// at CPL 0, outside SMM and SEAM, without blocking by MOV SS, with a current VMCS that isn't
/// a shadow VMCS.
pub open spec fn vm_entry_checks_pass(
    caps: VmxCaps,
    v: Vmcs,
    launched: bool,
    resume: bool,
) -> bool {
    &&& resume == launched
    &&& vmcs_modeled(v)
    &&& controls_ok(caps, v.controls, v.guest.cr0)
    &&& host_state_ok(caps, v.controls, v.host)
    &&& guest_state_ok(caps, v.controls, v.guest)
}

} // verus!
