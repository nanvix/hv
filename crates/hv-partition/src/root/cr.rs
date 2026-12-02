// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's control registers (docs/architecture/root-partition.md).
//!
//! hv owns the CR4 bits of features that it hides: VMXE, which VMX operation fixes to 1, SMXE, user
//! interrupts (UINTR), and FRED. Their read shadow is 0, so the root reads them clear, and a write that sets one exits and
//! raises #GP, as on a CPU without the feature; writes that leave them clear don't exit. CR0 isn't
//! shadowed: VMX operation fixes CR0.NE to 1, even for an unrestricted guest, and the root sees it
//! set, so no CR0 access exits and hv never emulates MOV to CR0.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// CR0.NE.
pub const CR0_NE: u64 = 1 << 5;

/// CR4.VMXE, CR4.SMXE, CR4.UINTR, and CR4.FRED.
pub const CR4_VMXE: u64 = 1 << 13;

pub const CR4_SMXE: u64 = 1 << 14;

pub const CR4_UINTR: u64 = 1 << 25;

pub const CR4_FRED: u64 = 1 << 32;

/// The CR4 bits that hv owns (the guest/host mask), and what the root reads in them (the read
/// shadow). CR0 has neither.
pub const CR4_OWNED: u64 = CR4_VMXE | CR4_SMXE | CR4_UINTR | CR4_FRED;

pub const CR4_SHADOW: u64 = 0;

/// The CR0 that the root runs with, for the CR0 that it would have on bare metal: NE set.
pub fn actual_cr0(visible: u64) -> (r: u64)
    ensures
        r == spec::actual_cr0(visible),
{
    visible | CR0_NE
}

/// The CR4 that the root runs with, for the CR4 that it sees: VMXE set, and SMXE, UINTR, and FRED
/// clear.
pub fn actual_cr4(visible: u64) -> (r: u64)
    ensures
        r == spec::actual_cr4(visible),
{
    (visible & !CR4_OWNED) | CR4_VMXE
}

/// The CR4 that the root sees, for the CR4 that it runs with: its owned bits from the shadow.
pub fn visible_cr4(actual: u64) -> (r: u64)
    ensures
        r == spec::visible_cr4(actual),
{
    (actual & !CR4_OWNED) | (CR4_SHADOW & CR4_OWNED)
}

} // verus!
