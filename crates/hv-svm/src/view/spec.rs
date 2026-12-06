// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How the VMCB's fields decode into hv-virt's view, and the intercepts that CR0 and CR4
//! ownership needs.

use hv_virt::guest::Owned;
use vstd::prelude::*;

use super::*;

verus! {

/// The VMCB attributes of a segment whose attributes in hv-virt's view are `a`: bits 7:0 as they
/// are, and bits 15:12 (AVL, L, D/B, and G) as bits 11:8.
pub open spec fn vmcb_attributes(a: u64) -> u64 {
    (a & 0xff) | ((a >> 4) & 0xf00)
}

/// Bits 11:8 of a segment's attributes in hv-virt's view, which VMX reserves.
pub open spec fn reserved(a: u64) -> u64 {
    (a >> 8) & 0xf
}

/// The attributes in hv-virt's view of a segment whose VMCB attributes are `v`, with `r` as bits
/// 11:8: bits 7:0 as they are, and `v`'s bits 11:8 as bits 15:12.
pub open spec fn attributes(v: u64, r: u64) -> u64 {
    (v & 0xff) | ((v & 0xf00) << 4) | ((r & 0xf) << 8)
}

/// The interrupt-state word (068h) of a guest in an interrupt shadow if `shadow`.
pub open spec fn interrupt_state(shadow: bool) -> u64 {
    if shadow {
        1
    } else {
        0
    }
}

/// Whether interrupt-state word `w` puts the guest in an interrupt shadow: its bit 0 (Table B-1).
pub open spec fn shadow(w: u64) -> bool {
    w & 1 != 0
}

/// Whether the guest reads an owned bit of `o` otherwise than the register, whose value is
/// `actual`, holds it (`Owned::visible`).
pub open spec fn differs(o: Owned, actual: u64) -> bool {
    (o.shadow ^ actual) & o.mask != 0
}

/// The intercepts that hv's ownership of CR0's bits `cr0` and CR4's bits `cr4` needs while the
/// guest's CR0 and CR4 hold `cr0_value` and `cr4_value`, as vector 0's bits and vector 3's
/// (docs/architecture/svm-control-blocks.md, "Control blocks"):
/// - a block that owns CR0 bits intercepts the MOVs to CR0 that change a bit other than MP and
///   TS, and every LMSW (the selective intercept), and every CR0 write if it owns MP or TS, which
///   CLTS and those MOVs change, or while the guest reads an owned bit otherwise than CR0 holds it;
/// - a block that owns CR4 bits intercepts every CR4 write, since CR4 has no selective intercept;
/// - CR0 and CR4 reads exit only while the guest reads an owned bit of theirs otherwise than the
///   register holds it, so that hv returns the shadow's bits.
pub open spec fn cr_intercepts(cr0: Owned, cr4: Owned, cr0_value: u64, cr4_value: u64) -> (
    u32,
    u32,
) {
    let (d0, d4) = (differs(cr0, cr0_value), differs(cr4, cr4_value));
    let read0 = if d0 {
        CR0_READ
    } else {
        0
    };
    let read4 = if d4 {
        CR4_READ
    } else {
        0
    };
    let write0 = if cr0.mask & MP_TS != 0 || d0 {
        CR0_WRITE
    } else {
        0
    };
    let write4 = if cr4.mask != 0 {
        CR4_WRITE
    } else {
        0
    };
    let selective = if cr0.mask != 0 {
        CR0_SELECTIVE
    } else {
        0
    };
    (read0 | read4 | write0 | write4, selective)
}

} // verus!
