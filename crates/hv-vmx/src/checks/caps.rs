// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The checks that depend on the capabilities alone (`hv_hwspec::vmx::caps`).

use hv_hwspec::vmx::caps::VmxCaps;
use vstd::prelude::*;

verus! {

/// `hv_hwspec::vmx::caps::cr0_fixed_ok`: whether `cr0` has the values that VMX operation fixes,
/// except in the bits of `unchecked`.
pub fn cr0_fixed_ok(caps: &VmxCaps, cr0: u64, unchecked: u64) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::caps::cr0_fixed_ok(*caps, cr0, unchecked),
{
    caps.cr0_fixed0 & !cr0 & !unchecked == 0 && cr0 & !caps.cr0_fixed1 & !unchecked == 0
}

/// `hv_hwspec::vmx::caps::cr4_fixed_ok`: whether `cr4` has the values that VMX operation fixes.
pub fn cr4_fixed_ok(caps: &VmxCaps, cr4: u64) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::caps::cr4_fixed_ok(*caps, cr4),
{
    caps.cr4_fixed0 & !cr4 == 0 && cr4 & !caps.cr4_fixed1 == 0
}

} // verus!
