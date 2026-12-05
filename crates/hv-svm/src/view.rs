// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How a VMCB encodes hv-virt's view of a control block (`hv_virt::guest::spec::Guest`): segment
//! attributes, the interrupt shadow, and the CR0 and CR4 intercepts that hv's ownership of their
//! bits needs (docs/architecture/svm-control-blocks.md, "Control blocks"). Each encoder ensures that
//! decoding its result (`spec`) gives back what it encoded, so the SVM control block's setters
//! change its view exactly.
//!
//! hv-virt's segment attributes are in VMX's access-rights layout, which the VMCB packs into 12
//! bits (§15.5.1): bits 7:0 (the type, S, DPL, and P) as they are, and AVL, L, D/B, and G from bits
//! 15:12 to bits 11:8. A segment that isn't present is unusable in both. hv-virt's bits 11:8, which
//! VMX reserves, have no place in the VMCB, so the block keeps them beside it, and writing a
//! segment's attributes changes exactly them; VMRUN's checks refuse a guest that sets them, as
//! VMX's VM-entry checks do.
//!
//! #VMEXIT and VMSAVE give back only some attribute bits as the processor holds them, so the
//! backend gives the others the form that VMX's checks ask for (`normalized`), and the entry
//! checks refuse a view whose bits there have another.

use hv_virt::guest::{Owned, Segment};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Vector 0 (000h), bit 0: reads of CR0, SMSW among them.
pub const CR0_READ: u32 = 1 << 0;

/// Vector 0, bit 4: reads of CR4.
pub const CR4_READ: u32 = 1 << 4;

/// Vector 0, bit 16: writes of CR0, CLTS and LMSW among them.
pub const CR0_WRITE: u32 = 1 << 16;

/// Vector 0, bit 20: writes of CR4.
pub const CR4_WRITE: u32 = 1 << 20;

/// Vector 3 (00Ch), bit 5: the selective CR0 write intercept, which catches every LMSW and the
/// MOVs to CR0 that change a bit other than MP and TS (Table 15-7).
pub const CR0_SELECTIVE: u32 = 1 << 5;

/// CR0's MP (bit 1) and TS (3), the bits that a MOV to CR0 changes past the selective intercept.
pub const MP_TS: u64 = 0xa;

/// The VMCB attributes of a segment whose attributes in hv-virt's view are `a`
/// (`spec::vmcb_attributes`).
pub fn vmcb_attributes(a: u64) -> (v: u16)
    requires
        a <= 0xffff,
    ensures
        v as u64 == spec::vmcb_attributes(a),
        v <= 0xfff,
    no_unwind
{
    let v = (a & 0xff) | ((a >> 4) & 0xf00);
    assert(v <= 0xfff) by (bit_vector)
        requires
            v == (a & 0xff) | ((a >> 4) & 0xf00),
    ;
    v as u16
}

/// Bits 11:8 of a segment's attributes `a` in hv-virt's view, which the block keeps beside the
/// VMCB (`spec::reserved`).
pub fn reserved(a: u64) -> (r: u8)
    requires
        a <= 0xffff,
    ensures
        r as u64 == spec::reserved(a),
        r <= 0xf,
    no_unwind
{
    let r = (a >> 8) & 0xf;
    assert(r <= 0xf) by (bit_vector)
        requires
            r == (a >> 8) & 0xf,
    ;
    r as u8
}

/// The attributes in hv-virt's view of a segment whose VMCB attributes are `v`, with bits 11:8
/// `r` kept beside the VMCB (`spec::attributes`).
pub fn attributes(v: u16, r: u8) -> (a: u64)
    ensures
        a == spec::attributes(v as u64, r as u64),
        a <= 0xffff,
    no_unwind
{
    let (v, r) = (v as u64, r as u64);
    let a = (v & 0xff) | ((v & 0xf00) << 4) | ((r & 0xf) << 8);
    assert(a <= 0xffff) by (bit_vector)
        requires
            a == (v & 0xff) | ((v & 0xf00) << 4) | ((r & 0xf) << 8),
    ;
    a
}

/// The attribute bits of segment register `n` that #VMEXIT and VMSAVE give back as the processor
/// holds them, for attributes `a` there (hv-hwspec's `state::compared`).
pub fn compared(n: Segment, a: u16) -> (m: u16)
    ensures
        m == hv_hwspec::svm::state::compared(spec::segment_reg(n), a),
{
    match n {
        Segment::Cs => 0x602,
        Segment::Tr => 0x18,
        Segment::Ss => if a & 0x80 == 0 {
            0x80
        } else {
            0x48e
        },
        Segment::Ldtr => if a & 0x80 == 0 {
            0x80
        } else {
            0x9f
        },
        _ => if a & 0x80 == 0 {
            0x80
        } else {
            0x4ee
        },
    }
}

/// The attributes that the backend gives segment register `n` in the bits that #VMEXIT and VMSAVE
/// don't give back (`spec::form`).
pub fn form(n: Segment, a: u16, limit: u32, cpl: u8, v86: bool) -> (f: u16)
    ensures
        f == spec::form(spec::segment_reg(n), a, limit, cpl, v86),
{
    let g: u16 = if limit > 0xf_ffff {
        0x800
    } else {
        0
    };
    let dpl = ((cpl & 3) as u16) << 5u16;
    let null = a & 0x80 == 0;
    match n {
        Segment::Cs => if v86 {
            0xf3
        } else {
            0x99 | dpl | g
        },
        Segment::Tr => 0x83 | g,
        Segment::Ldtr => if null {
            0
        } else {
            g
        },
        Segment::Ss => if v86 {
            0xf3
        } else if null {
            dpl
        } else {
            0x11 | dpl | g
        },
        _ => if v86 {
            0xf3
        } else if null {
            0
        } else {
            0x11 | g
        },
    }
}

/// Attributes `a` of segment register `n`, as #VMEXIT or VMSAVE wrote them, with the bits that they
/// don't give back in the backend's form (`spec::normalized`).
pub fn normalized(n: Segment, a: u16, limit: u32, cpl: u8, v86: bool) -> (r: u16)
    ensures
        r == spec::normalized(spec::segment_reg(n), a, limit, cpl, v86),
{
    let m = compared(n, a);
    (a & m) | (form(n, a, limit, cpl, v86) & !m)
}

/// The interrupt-state word (068h) of a guest in an interrupt shadow if `shadow`
/// (`spec::interrupt_state`): bit 0, with the others 0, since GUEST_INTERRUPT_MASK (bit 1) is
/// SEV-ES's and bits 63:2 should be zero. The entry writes the whole word, and the view reads
/// back only bit 0 (`spec::shadow`).
pub fn interrupt_state(shadow: bool) -> (w: u64)
    ensures
        w == spec::interrupt_state(shadow),
        spec::shadow(w) == shadow,
    no_unwind
{
    assert(1u64 & 1 != 0 && 0u64 & 1 == 0) by (bit_vector);
    if shadow {
        1
    } else {
        0
    }
}

/// Whether an owned bit of `o` reads, through its shadow, otherwise than the register, whose
/// value is `actual`, holds it (`spec::differs`).
fn differs(o: Owned, actual: u64) -> (r: bool)
    ensures
        r == spec::differs(o, actual),
    no_unwind
{
    (o.shadow ^ actual) & o.mask != 0
}

/// The intercepts that hv's ownership of CR0's bits `cr0` and CR4's bits `cr4` needs while the
/// guest's CR0 and CR4 hold `cr0_value` and `cr4_value` (`spec::cr_intercepts`): vector 0's bits
/// for CR0 and CR4, and vector 3's selective CR0 write intercept.
pub fn cr_intercepts(cr0: Owned, cr4: Owned, cr0_value: u64, cr4_value: u64) -> (r: (u32, u32))
    ensures
        r == spec::cr_intercepts(cr0, cr4, cr0_value, cr4_value),
    no_unwind
{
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
