// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the root's control-register ownership guarantees.

use vstd::prelude::*;

use hv_hwspec::bits::bit;
use hv_hwspec::cr::{CrState, cr0_after_mov, efer_after_mov_to_cr0, mov_to_cr0_faults};
use hv_virt::guest::Owned;

use super::spec::{
    actual_cr0, actual_cr4, cr0_lmsw, cr0_runs, cr0_shadow, cr0_write, cr4_mask, cr4_write_exits,
    visible_cr4,
};
use super::*;

verus! {

/// The root's MOV to CR0 exits exactly when it toggles PE or PG, or NE, which the root always runs
/// with, so that a write that clears NE exits on every backend, or changes NW from the one that it
/// reads: hv owns them, and their read shadow is the root's own value (hv-virt's
/// `Owned::write_exits`, the interface's condition, VMX's by hv-vmx's `lemma_cr_exits`).
pub proof fn lemma_cr0_write_exits(actual: u64, shadow: u64, value: u64)
    ensures
        (Owned { mask: CR0_OWNED, shadow: cr0_shadow(actual, shadow) }).write_exits(value) == (bit(
            value,
            0,
        ) != bit(actual, 0) || bit(value, 5) != bit(actual, 5) || bit(value, 31) != bit(actual, 31)
            || bit(value, 29) != bit(shadow, 29)),
{
    assert(CR0_OWNED == 0xa000_0021 && CR0_PE | CR0_NE | CR0_PG == 0x8000_0021 && CR0_NW
        == 0x2000_0000) by (compute);
    assert(((value ^ ((actual & 0x8000_0021u64) | (shadow & 0x2000_0000u64))) & 0xa000_0021u64 != 0)
        == ((value & (1u64 << 0u64) != 0) != (actual & (1u64 << 0u64) != 0) || (value & (1u64
        << 5u64) != 0) != (actual & (1u64 << 5u64) != 0) || (value & (1u64 << 31u64) != 0) != (
    actual & (1u64 << 31u64) != 0) || (value & (1u64 << 29u64) != 0) != (shadow & (1u64 << 29u64)
        != 0))) by (bit_vector);
}

/// The root's read shadow keeps its own NW, and takes PE, NE, and PG from the CR0 that it runs
/// with, which never has NW: the CPU's NW stays clear. After a MOV to CR0 that hv applies, the
/// root reads back the CR0 that it wrote.
pub proof fn lemma_cr0_nw(actual: u64, shadow: u64, cr0: u64)
    ensures
        cr0_shadow(actual, shadow) & CR0_NW == shadow & CR0_NW,
        cr0_shadow(actual, shadow) & (CR0_PE | CR0_NE | CR0_PG) == actual & (CR0_PE | CR0_NE
            | CR0_PG),
        cr0_shadow(actual, shadow) & !CR0_OWNED == 0,
        cr0_runs(cr0) & CR0_NW == 0,
        cr0_runs(cr0) & !CR0_NW == cr0 & !CR0_NW,
        (cr0_runs(cr0) & !CR0_OWNED) | (cr0_shadow(cr0, cr0) & CR0_OWNED) == cr0,
{
    assert(CR0_OWNED == 0xa000_0021 && CR0_PE | CR0_NE | CR0_PG == 0x8000_0021 && CR0_NW
        == 0x2000_0000) by (compute);
    assert(((actual & 0x8000_0021u64) | (shadow & 0x2000_0000u64)) & 0x2000_0000u64 == shadow
        & 0x2000_0000u64) by (bit_vector);
    assert(((actual & 0x8000_0021u64) | (shadow & 0x2000_0000u64)) & 0x8000_0021u64 == actual
        & 0x8000_0021u64) by (bit_vector);
    assert(((actual & 0x8000_0021u64) | (shadow & 0x2000_0000u64)) & !0xa000_0021u64 == 0)
        by (bit_vector);
    assert((cr0 & !0x2000_0000u64) & 0x2000_0000u64 == 0) by (bit_vector);
    assert((cr0 & !0x2000_0000u64) & !0x2000_0000u64 == cr0 & !0x2000_0000u64) by (bit_vector);
    assert(((cr0 & !0x2000_0000u64) & !0xa000_0021u64) | (((cr0 & 0x8000_0021u64) | (cr0
        & 0x2000_0000u64)) & 0xa000_0021u64) == cr0) by (bit_vector);
}

/// The root's LMSW exits exactly when it sets PE in real mode: LMSW never clears PE, and the bits
/// that it writes besides, MP, EM, and TS, are the root's own (hv-virt's `Owned::lmsw_exits`).
pub proof fn lemma_lmsw_exits(actual: u64, shadow: u64, source: u16)
    ensures
        (Owned { mask: CR0_OWNED, shadow: cr0_shadow(actual, shadow) }).lmsw_exits(source) == (bit(
            source as u64,
            0,
        ) && !bit(actual, 0)),
{
    assert(CR0_OWNED == 0xa000_0021 && CR0_PE | CR0_NE | CR0_PG == 0x8000_0021 && CR0_NW
        == 0x2000_0000) by (compute);
    let v = source as u64;
    let s = (actual & 0x8000_0021u64) | (shadow & 0x2000_0000u64);
    assert(((0xa000_0021u64 & 1 != 0 && v & 1 != 0 && s & 1 == 0) || (v ^ s) & 0xa000_0021u64 & 0xe
        != 0) == (v & (1u64 << 0u64) != 0 && !(actual & (1u64 << 0u64) != 0))) by (bit_vector)
        requires
            s == (actual & 0x8000_0021u64) | (shadow & 0x2000_0000u64),
    ;
}

/// A MOV to CR0 that hv applies leaves CR0 as VMX operation and the processor need it: NE and ET
/// set, PE with PG, CD with NW, and bits 63:32 clear. IA32_EFER.LMA is LME ANDed with the new PG,
/// and IA32_EFER keeps its other bits. PE and PG are what the root wrote, and the root isn't in
/// PAE paging after it: PG with CR4.PAE needs IA32_EFER.LME.
pub proof fn lemma_cr0_write(s: CrState, value: u64)
    ensures
        cr0_write(s, value) matches Cr0Write::Write { cr0, efer } ==> {
            &&& !mov_to_cr0_faults(s, value)
            &&& cr0 == cr0_after_mov(value)
            &&& efer == efer_after_mov_to_cr0(s, value)
            &&& bit(cr0, 5) && bit(cr0, 4)
            &&& cr0 >> 32 == 0
            &&& bit(cr0, 31) ==> bit(cr0, 0)
            &&& bit(cr0, 29) ==> bit(cr0, 30)
            &&& bit(cr0, 0) == bit(value, 0) && bit(cr0, 31) == bit(value, 31)
            &&& bit(efer, 10) == (bit(s.efer, 8) && bit(cr0, 31))
            &&& efer & !0x400u64 == s.efer & !0x400u64
            &&& bit(cr0, 31) && bit(s.cr4, 5) ==> bit(s.efer, 8)
        },
{
    if cr0_write(s, value) is Write {
        hv_hwspec::cr::proofs::lemma_mov_to_cr0_consistent(s, value);
        let cr0 = cr0_after_mov(value);
        assert(cr0 & (1u64 << 5u64) != 0 <==> value & (1u64 << 5u64) != 0) by (bit_vector)
            requires
                cr0 == (value & 0xe005_003f) | 0x10,
        ;
        assert(cr0 & (1u64 << 0u64) != 0 <==> value & (1u64 << 0u64) != 0) by (bit_vector)
            requires
                cr0 == (value & 0xe005_003f) | 0x10,
        ;
        assert(cr0 & (1u64 << 31u64) != 0 <==> value & (1u64 << 31u64) != 0) by (bit_vector)
            requires
                cr0 == (value & 0xe005_003f) | 0x10,
        ;
        let efer = s.efer;
        assert((efer | 0x400) & !0x400u64 == efer & !0x400u64) by (bit_vector);
        assert((efer & !0x400u64) & !0x400u64 == efer & !0x400u64) by (bit_vector);
    }
}

/// LMSW sets MP, EM, and TS from its source and PE where either had it, and leaves the rest of
/// CR0 alone.
pub proof fn lemma_cr0_lmsw(cr0: u64, source: u16)
    ensures
        cr0_lmsw(cr0, source) & !0xfu64 == cr0 & !0xfu64,
        cr0_lmsw(cr0, source) & 0xe == source as u64 & 0xe,
        bit(cr0_lmsw(cr0, source), 0) == (bit(cr0, 0) || bit(source as u64, 0)),
{
    assert(CR0_PE == 1) by (compute);
    let v = source as u64;
    assert(((cr0 & !0xfu64) | (v & 0xf) | (cr0 & 1)) & !0xfu64 == cr0 & !0xfu64) by (bit_vector);
    assert(((cr0 & !0xfu64) | (v & 0xf) | (cr0 & 1)) & 0xe == v & 0xe) by (bit_vector);
    assert((((cr0 & !0xfu64) | (v & 0xf) | (cr0 & 1)) & (1u64 << 0u64) != 0) == (cr0 & (1u64
        << 0u64) != 0 || v & (1u64 << 0u64) != 0)) by (bit_vector);
}

/// The root runs with CR0.NE set, as VMX operation needs, and otherwise with its own CR0.
pub proof fn lemma_cr0(visible: u64)
    ensures
        actual_cr0(visible) & CR0_NE == CR0_NE,
        actual_cr0(visible) & !CR0_NE == visible & !CR0_NE,
{
    lemma_or(visible, CR0_NE);
}

/// The root runs with the CR4 bits that its backend fixes, `fixed`, set, and with the other bits
/// that hv always owns clear: VMXE set and SMXE, UINTR, and FRED clear under VMX (`fixed` is
/// VMXE), and all four clear under SVM (`fixed` is 0). Otherwise it runs with its own CR4, which it
/// reads back unchanged, since it never has an owned bit set.
pub proof fn lemma_cr4(visible: u64, fixed: u64)
    requires
        fixed == CR4_VMXE || fixed == 0,
    ensures
        actual_cr4(visible, fixed) & fixed == fixed,
        actual_cr4(visible, fixed) & (CR4_OWNED & !fixed) == 0,
        visible_cr4(actual_cr4(visible, fixed)) == visible & !CR4_OWNED,
        visible & CR4_OWNED == 0 ==> visible_cr4(actual_cr4(visible, fixed)) == visible,
{
    assert(CR4_OWNED == 0x1_0200_6000 && CR4_VMXE == 0x2000) by (compute);
    assert(CR4_SHADOW & CR4_OWNED == 0) by (compute);
    assert(0x2000u64 & !0x1_0200_6000u64 == 0 && 0u64 & !0x1_0200_6000u64 == 0) by (bit_vector);
    lemma_cr4_bits(visible, CR4_OWNED, fixed);
}

/// A CR4 write exits exactly when it sets a bit that hv owns.
pub proof fn lemma_cr4_write(value: u64, hide_cet: bool)
    ensures
        cr4_write_exits(value, hide_cet) == (value & cr4_mask(hide_cet) != 0),
{
    assert(CR4_SHADOW == 0) by (compute);
    lemma_xor_zero(value, cr4_mask(hide_cet));
}

#[verifier::bit_vector]
proof fn lemma_or(x: u64, m: u64)
    ensures
        (x | m) & m == m,
        (x | m) & !m == x & !m,
{
}

/// Clearing the owned bits `owned` of `v` and setting `fixed`, none or one of them, gives a value
/// with `fixed` set and the other owned bits clear, which reads back as `v` without them.
#[verifier::bit_vector]
proof fn lemma_cr4_bits(v: u64, owned: u64, fixed: u64)
    requires
        fixed & !owned == 0,
    ensures
        ((v & !owned) | fixed) & fixed == fixed,
        ((v & !owned) | fixed) & (owned & !fixed) == 0,
        (((v & !owned) | fixed) & !owned) | 0u64 == v & !owned,
        v & owned == 0 ==> (((v & !owned) | fixed) & !owned) | 0u64 == v,
{
}

#[verifier::bit_vector]
proof fn lemma_xor_zero(x: u64, m: u64)
    ensures
        (x ^ 0u64) & m == x & m,
{
}

} // verus!
