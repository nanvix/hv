// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The checks that depend on the capabilities alone (`hv_hwspec::vmx::caps`). They take `Caps`,
//! whose invariant bounds the address widths that the shifts use.

use vstd::prelude::*;

use crate::bits::mask;
use crate::caps::Caps;

#[cfg(verus_only)]
use hv_hwspec::memtype::pat_memory_type;

verus! {

/// `hv_hwspec::vmx::caps::allowed_settings`: whether control vector `value` has a setting that
/// capability MSR `msr` allows.
pub fn allowed_settings(msr: u64, value: u32) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::caps::allowed_settings(msr, value),
{
    let v = value as u64;
    msr & 0xffff_ffff & !v == 0 && v & !(msr >> 32) == 0
}

/// `hv_hwspec::vmx::caps::phys_addr_ok`: whether `addr` sets no bit at or above MAXPHYADDR outside
/// SEAM.
pub fn phys_addr_ok(caps: &Caps, addr: u64) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::caps::phys_addr_ok(caps@, addr),
{
    proof {
        use_type_invariant(caps);
    }
    addr >> (caps.vmx.maxphyaddr - caps.vmx.tme_keyid_bits) == 0
}

/// `hv_hwspec::vmx::caps::canonical`: whether `addr` is canonical.
pub fn canonical(caps: &Caps, addr: u64) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::caps::canonical(caps@, addr),
{
    proof {
        use_type_invariant(caps);
    }
    let high = addr >> (caps.vmx.linear_width - 1);
    high == 0 || high == u64::MAX >> (caps.vmx.linear_width - 1)
}

/// `hv_hwspec::vmx::caps::cr0_fixed_ok`: whether `cr0` has the values that VMX operation fixes,
/// except in the bits of `unchecked`.
pub fn cr0_fixed_ok(caps: &Caps, cr0: u64, unchecked: u64) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::caps::cr0_fixed_ok(caps@, cr0, unchecked),
{
    caps.vmx.cr0_fixed0 & !cr0 & !unchecked == 0 && cr0 & !caps.vmx.cr0_fixed1 & !unchecked == 0
}

/// `hv_hwspec::vmx::caps::cr4_fixed_ok`: whether `cr4` has the values that VMX operation fixes.
pub fn cr4_fixed_ok(caps: &Caps, cr4: u64) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::caps::cr4_fixed_ok(caps@, cr4),
{
    caps.vmx.cr4_fixed0 & !cr4 == 0 && cr4 & !caps.vmx.cr4_fixed1 == 0
}

/// `hv_hwspec::vmx::caps::cr3_ok`: whether `cr3` sets no reserved bit for physical-address width
/// `width`.
pub fn cr3_ok(caps: &Caps, cr3: u64, width: u64) -> (r: bool)
    requires
        width < 64,
    ensures
        r == hv_hwspec::vmx::caps::cr3_ok(caps@, cr3, width),
{
    let lam_bits = if caps.vmx.lam {
        mask(62, 61)
    } else {
        0
    };
    (cr3 & !lam_bits) >> width == 0
}

/// `hv_hwspec::vmx::caps::efer_ok`: whether `efer` sets no reserved bit of IA32_EFER.
pub fn efer_ok(caps: &Caps, efer: u64) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::caps::efer_ok(caps@, efer),
{
    let defined = 0x501u64 | if caps.vmx.nx {
        0x800u64
    } else {
        0
    };
    efer & !defined == 0
}

/// `hv_hwspec::vmx::caps::pat_ok`: whether WRMSR could write `pat` to IA32_PAT.
pub fn pat_ok(pat: u64) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::caps::pat_ok(pat),
{
    let mut i: u64 = 0;
    while i < 8
        invariant
            i <= 8,
            forall|j: u64| j < i ==> #[trigger] pat_memory_type(pat, j) is Some,
        decreases 8 - i,
    {
        let kind = (pat >> (8 * i)) & 0xff;
        if !(kind <= 7 && kind != 2 && kind != 3) {
            proof {
                assert(pat_memory_type(pat, i) is None);
            }
            return false;
        }
        i += 1;
    }
    true
}

} // verus!
