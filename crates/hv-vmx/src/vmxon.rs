// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Entering VMX operation (SDM Vol. 3C §26.7, §26.8): what IA32_FEATURE_CONTROL, CR0, and CR4 must
//! hold for VMXON.
//!
//! hv never runs in SMX operation, since nothing launches it with GETSEC[SENTER], so VMXON needs
//! "enable VMX outside SMX operation" (IA32_FEATURE_CONTROL[2]). Firmware that sets up TXT may lock
//! the MSR with VMX enabled only inside SMX; hv refuses to start then. If firmware left the MSR
//! unlocked, hv enables VMX outside SMX and locks the MSR itself, as Linux does, and leaves its
//! other bits, such as the SENTER and SGX enables, as firmware left them.

use vstd::prelude::*;

use crate::bits::bit;
use crate::caps::Caps;
use crate::checks::caps::{cr0_fixed_ok, cr4_fixed_ok};

#[cfg(test)]
mod tests;

verus! {

/// CR0.NE (bit 5), which VMX operation fixes to 1 (A.7).
pub const CR0_NE: u64 = 0x20;

/// CR4.VMXE (bit 13), which VMXON needs.
pub const CR4_VMXE: u64 = 0x2000;

/// What VMXON needs of IA32_FEATURE_CONTROL (MSR 3AH) first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FeatureControl {
    /// Nothing: firmware locked it with VMX enabled outside SMX.
    Ready,
    /// A write of this value, which enables VMX outside SMX (bit 2) and sets the lock bit (bit 0).
    /// The lock holds until a power-up reset: a reset that keeps PWRGOOD asserted preserves the
    /// whole locked MSR (SDM Vol. 4, IA32_FEATURE_CONTROL).
    Lock(u64),
}

/// Why VMXON can't run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Blocked {
    /// Firmware locked IA32_FEATURE_CONTROL with VMX disabled outside SMX.
    FeatureControl,
    /// VMX operation fixes a bit of CR0 or CR4 to the other value than hv runs with, other than
    /// CR0.NE and CR4.VMXE, which hv sets (A.7, A.8).
    ControlRegisters,
}

/// What IA32_FEATURE_CONTROL, which holds `msr`, needs before VMXON.
pub fn feature_control(msr: u64) -> (r: Result<FeatureControl, Blocked>)
    ensures
        r matches Ok(FeatureControl::Ready) ==> hv_hwspec::bits::bit(msr, 0)
            && hv_hwspec::bits::bit(msr, 2),
        r matches Ok(FeatureControl::Lock(v)) ==> !hv_hwspec::bits::bit(msr, 0) && v == msr | 5,
        r is Err ==> hv_hwspec::bits::bit(msr, 0) && !hv_hwspec::bits::bit(msr, 2),
{
    if !bit(msr, 0) {
        Ok(FeatureControl::Lock(msr | 5))
    } else if bit(msr, 2) {
        Ok(FeatureControl::Ready)
    } else {
        Err(Blocked::FeatureControl)
    }
}

/// The values of CR0 and CR4 for VMX operation: `cr0` with CR0.NE set, and `cr4` with CR4.VMXE
/// set, if VMX operation supports them (A.7, A.8).
pub fn control_registers(caps: &Caps, cr0: u64, cr4: u64) -> (r: Result<(u64, u64), Blocked>)
    ensures
        r is Ok <==> hv_hwspec::vmx::caps::cr0_fixed_ok(caps@, cr0 | CR0_NE, 0)
            && hv_hwspec::vmx::caps::cr4_fixed_ok(caps@, cr4 | CR4_VMXE),
        r matches Ok((vmx_cr0, vmx_cr4)) ==> vmx_cr0 == cr0 | CR0_NE && vmx_cr4 == cr4 | CR4_VMXE,
{
    let (vmx_cr0, vmx_cr4) = (cr0 | CR0_NE, cr4 | CR4_VMXE);
    if cr0_fixed_ok(caps.vmx(), vmx_cr0, 0) && cr4_fixed_ok(caps.vmx(), vmx_cr4) {
        Ok((vmx_cr0, vmx_cr4))
    } else {
        Err(Blocked::ControlRegisters)
    }
}

} // verus!
