// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_abi_verus::register::interrupt_state;
use hv_hypercall::page::spec::le_bytes;
use hv_partition::root::cr::{CR0_NE, CR4_VMXE};
use hv_spec::abi::decode::{le_u16, le_u32, le_u64, le_u128};
use hv_spec::abi::xsave::mxcsr_byte;
use hv_virt::block::ControlBlock;
use hv_virt::guest::{CHILD_CR0, CHILD_CR4, Owned};

use super::super::xsave::spec::mxcsr_loaded;
use super::Loc;
use super::spec::*;
use crate::exits::{OWNED_CR0, OWNED_CR4};
use crate::record::Record;

verus! {

/// Equal bytes give equal little-endian `u64`s.
pub proof fn lemma_le_u64_frame(s1: Seq<u8>, s2: Seq<u8>, off: int)
    requires
        forall|i: int| off <= i < off + 8 ==> s1[i] == s2[i],
    ensures
        le_u64(s1, off) == le_u64(s2, off),
{
    assert(s1[off] == s2[off] && s1[off + 1] == s2[off + 1]);
    assert(s1[off + 2] == s2[off + 2] && s1[off + 3] == s2[off + 3]);
    assert(s1[off + 4] == s2[off + 4] && s1[off + 5] == s2[off + 5]);
    assert(s1[off + 6] == s2[off + 6] && s1[off + 7] == s2[off + 7]);
}

/// Equal bytes give equal little-endian `u128`s.
pub proof fn lemma_le_u128_frame(s1: Seq<u8>, s2: Seq<u8>, off: int)
    requires
        forall|i: int| off <= i < off + 16 ==> s1[i] == s2[i],
    ensures
        le_u128(s1, off) == le_u128(s2, off),
{
    lemma_le_u64_frame(s1, s2, off);
    lemma_le_u64_frame(s1, s2, off + 8);
}

/// Sixteen zero bytes are a zero `u128`.
pub proof fn lemma_zero_u128(s: Seq<u8>, off: int)
    requires
        forall|i: int| off <= i < off + 16 ==> s[i] == 0,
    ensures
        le_u128(s, off) == 0,
{
    assert(((0u8 as u16) | ((0u8 as u16) << 8u16)) == 0) by (bit_vector);
    assert(((0u16 as u32) | ((0u16 as u32) << 16u32)) == 0) by (bit_vector);
    assert(((0u32 as u64) | ((0u32 as u64) << 32u64)) == 0) by (bit_vector);
    assert(((0u64 as u128) | ((0u64 as u128) << 64u128)) == 0) by (bit_vector);
    let words = seq![0int, 2, 4, 6, 8, 10, 12, 14];
    assert forall|k: int| 0 <= k < 8 implies #[trigger] le_u16(s, off + words[k]) == 0 by {
        assert(s[off + words[k]] == 0 && s[off + words[k] + 1] == 0);
    }
    assert(le_u16(s, off) == 0 && le_u16(s, off + 2) == 0 && le_u16(s, off + 4) == 0);
    assert(le_u16(s, off + 6) == 0 && le_u16(s, off + 8) == 0 && le_u16(s, off + 10) == 0);
    assert(le_u16(s, off + 12) == 0 && le_u16(s, off + 14) == 0);
}

/// Bit 1 of a little-endian `u64` is bit 1 of its first byte.
pub proof fn lemma_sse_bit(s: Seq<u8>, off: int)
    ensures
        (le_u64(s, off) & 2 != 0) == (s[off] & 2 != 0),
{
    let (b0, b1) = (s[off], s[off + 1]);
    let (w0, w1) = (le_u16(s, off), le_u16(s, off + 2));
    let (d0, d1) = (le_u32(s, off), le_u32(s, off + 4));
    assert(w0 == (b0 as u16) | ((b1 as u16) << 8u16));
    assert(((b0 as u16) | ((b1 as u16) << 8u16)) & 2 == (b0 as u16) & 2) by (bit_vector);
    assert(((b0 as u16) & 2 != 0) == (b0 & 2 != 0)) by (bit_vector);
    assert(d0 == (w0 as u32) | ((w1 as u32) << 16u32));
    assert(((w0 as u32) | ((w1 as u32) << 16u32)) & 2 == (w0 as u32) & 2) by (bit_vector);
    assert(((w0 as u32) & 2 != 0) == (w0 & 2 != 0)) by (bit_vector);
    assert(le_u64(s, off) == (d0 as u64) | ((d1 as u64) << 32u64));
    assert(((d0 as u64) | ((d1 as u64) << 32u64)) & 2 == (d0 as u64) & 2) by (bit_vector);
    assert(((d0 as u64) & 2 != 0) == (d0 & 2 != 0)) by (bit_vector);
}

/// Writing XMM register `k`'s bytes, as `regs::write_xmm` does, from area `before`: `cleared` is
/// `before` with SSE's bit of XSTATE_BV set, and the XMM registers zeroed if it was clear; `mid`
/// and `after` write the value's halves.
pub proof fn lemma_xmm_written(
    before: Seq<u8>,
    cleared: Seq<u8>,
    mid: Seq<u8>,
    after: Seq<u8>,
    k: int,
    value: u128,
)
    requires
        0 <= k < 16,
        before.len() == 4096,
        sse_held(before, cleared),
        mid == cleared.take(160 + 16 * k) + le_bytes(value as u64) + cleared.skip(160 + 16 * k + 8),
        after == mid.take(160 + 16 * k + 8) + le_bytes((value >> 64u128) as u64) + mid.skip(
            160 + 16 * k + 16,
        ),
        le_u64(mid, 160 + 16 * k) == value as u64,
        le_u64(after, 160 + 16 * k + 8) == (value >> 64u128) as u64,
    ensures
        after.len() == 4096,
        xmm_bits(after, k) == value,
        forall|j: int|
            0 <= j < 16 && j != k ==> #[trigger] xmm_bits(after, j) == xmm_bits(before, j),
        forall|i: int|
            0 <= i < 4096 && !(160 <= i < 416) && i != 512 && !mxcsr_byte(i) ==> #[trigger] after[i]
                == before[i],
        forall|i: int|
            24 <= i < 28 ==> #[trigger] mxcsr_loaded(after, i) == mxcsr_loaded(before, i),
        after[512] & 0xfd == before[512] & 0xfd,
        le_u64(after, 512) & 2 != 0,
{
    let off = 160 + 16 * k;
    assert(mid.len() == 4096);
    assert(after.len() == 4096);
    assert forall|i: int| 0 <= i < 4096 && !(off <= i < off + 16) implies after[i]
        == cleared[i] by {
        if i < off {
            assert(mid[i] == cleared[i]);
        } else {
            assert(mid[i] == cleared[i]);
        }
    }
    assert forall|i: int| off <= i < off + 8 implies after[i] == mid[i] by {}
    lemma_le_u64_frame(after, mid, off);
    lemma_le_u64_frame(after, cleared, 512);
    let (lo, hi) = (value as u64, (value >> 64u128) as u64);
    assert(((lo as u128) | ((hi as u128) << 64u128)) == value) by (bit_vector)
        requires
            lo == value as u64,
            hi == (value >> 64u128) as u64,
    ;
    assert(le_u128(after, off) == value);
    assert forall|j: int| 0 <= j < 16 && j != k implies #[trigger] xmm_bits(after, j) == xmm_bits(
        before,
        j,
    ) by {
        let o = 160 + 16 * j;
        assert forall|i: int| o <= i < o + 16 implies after[i] == cleared[i] by {}
        lemma_le_u128_frame(after, cleared, o);
        if le_u64(before, 512) & 2 == 0 {
            lemma_zero_u128(cleared, o);
        } else {
            lemma_le_u64_frame(after, before, 512);
        }
    }
    assert forall|i: int| 24 <= i < 28 implies #[trigger] mxcsr_loaded(after, i) == mxcsr_loaded(
        before,
        i,
    ) by {
        assert(after[i] == cleared[i]);
        if le_u64(before, 512) & 2 != 0 {
            assert(cleared == before);
        }
    }
}

/// A record whose XSAVE area alone changed, as `regs::write_xmm` changes it, with XMM register `k`
/// at `value`, every other XMM register and byte as before, and MXCSR's bytes and SSE's bit as
/// XSAVE_REST reads them, moved XMM register `k` to `value`.
pub proof fn lemma_xmm_moved<B: ControlBlock>(old: Record<B>, new: Record<B>, k: usize, value: u128)
    requires
        k < 16,
        new == (Record { xsave_perm: new.xsave_perm, ..old }),
        new.keeps_areas(old),
        area(old).len() == 4096,
        area(new).len() == 4096,
        xmm_bits(area(new), k as int) == value,
        forall|j: int|
            0 <= j < 16 && j != k ==> #[trigger] xmm_bits(area(new), j) == xmm_bits(area(old), j),
        forall|i: int|
            0 <= i < 4096 && !(160 <= i < 416) && i != 512 && !mxcsr_byte(i) ==> #[trigger] area(
                new,
            )[i] == area(old)[i],
        forall|i: int|
            24 <= i < 28 ==> #[trigger] mxcsr_loaded(area(new), i) == mxcsr_loaded(area(old), i),
        area(new)[512] & 0xfd == area(old)[512] & 0xfd,
    ensures
        moved(old, new, Loc::Xmm(k), value as int),
{
    assert forall|m: Loc| #![trigger at(new, m)] placed(m) && m != Loc::Xmm(k) implies at(new, m)
        == at(old, m) by {
        if let Loc::Xmm(j) = m {
            assert(xmm_bits(area(new), j as int) == xmm_bits(area(old), j as int));
        }
    }
}

/// Writing `v` to CR0, as `regs::write` does, makes CR0 read as `v`, and hv still owns the bits
/// that a child must not change.
pub proof fn lemma_cr0_written(v: u64)
    ensures
        (Owned { mask: OWNED_CR0, shadow: v & OWNED_CR0 }).visible((v & !CHILD_CR0) | CR0_NE) == v,
        OWNED_CR0 & CHILD_CR0 == CHILD_CR0,
{
    assert(CHILD_CR0 == 0x6000_0000 && CR0_NE == 0x20 && OWNED_CR0 == 0x6000_0020)
        by (compute_only);
    assert((((v & !0x6000_0000u64) | 0x20u64) & !0x6000_0020u64) | ((v & 0x6000_0020u64)
        & 0x6000_0020u64) == v) by (bit_vector);
    assert(0x6000_0020u64 & 0x6000_0000u64 == 0x6000_0000u64) by (bit_vector);
}

/// Writing `v`, which sets no bit that hv owns, to CR4, as `regs::write` does, makes CR4 read as
/// `v`, and hv still owns the bits that a child must not change.
pub proof fn lemma_cr4_written(v: u64)
    requires
        v & OWNED_CR4 == 0,
    ensures
        (Owned { mask: OWNED_CR4, shadow: 0 }).visible((v & !OWNED_CR4) | CR4_VMXE) == v,
        OWNED_CR4 & CHILD_CR4 == CHILD_CR4,
{
    assert(CR4_VMXE == 0x2000 && OWNED_CR4 == 0x1_0388_6000 && CHILD_CR4 == 0x1_0388_0000)
        by (compute_only);
    assert((((v & !0x1_0388_6000u64) | 0x2000u64) & !0x1_0388_6000u64) | (0u64 & 0x1_0388_6000u64)
        == v) by (bit_vector)
        requires
            v & 0x1_0388_6000u64 == 0,
    ;
    assert(0x1_0388_6000u64 & 0x1_0388_0000u64 == 0x1_0388_0000u64) by (bit_vector);
}

/// A segment register's TLFS value is its fields, as `regs::write` sets them.
pub proof fn lemma_segment_written(value: u128)
    ensures
        segment_bits(
            value as u64,
            (value >> 64u128) as u32 as u64,
            (value >> 96u128) as u16 as u64,
            (value >> 112u128) as u16 as u64,
        ) == value,
{
    assert(((value as u64) as u128) | ((((value >> 64u128) as u32 as u64) as u128) << 64u128) | ((((
    value >> 96u128) as u16 as u64) as u128) << 96u128) | ((((value
        >> 112u128) as u16 as u64) as u128) << 112u128) == value) by (bit_vector);
}

/// A table register's TLFS value whose padding is zero is its fields, as `regs::write` sets them.
pub proof fn lemma_table_written(value: u128)
    requires
        value % 0x1_0000_0000_0000 == 0,
    ensures
        table_bits((value >> 64u128) as u64, (value >> 48u128) as u16 as u64) == value,
{
    assert(value % 0x1_0000_0000_0000 == value & 0xffff_ffff_ffffu128) by (bit_vector);
    assert(((((value >> 48u128) as u16 as u64) as u128) << 48u128) | ((((value
        >> 64u128) as u64) as u128) << 64u128) == value) by (bit_vector)
        requires
            value & 0xffff_ffff_ffffu128 == 0,
    ;
}

/// An interrupt state below 4 is its interrupt shadow and NMI blocking, as `regs::write` sets
/// them.
pub proof fn lemma_interrupt_written(v: u64)
    requires
        v < 4,
    ensures
        interrupt_bits(
            v & interrupt_state::INTERRUPT_SHADOW != 0,
            v & interrupt_state::NMI_MASKED != 0,
        ) == v,
{
    assert(interrupt_state::INTERRUPT_SHADOW == 1 && interrupt_state::NMI_MASKED == 2)
        by (compute_only);
    assert((if v & 1 != 0 {
        1u64
    } else {
        0u64
    }) | (if v & 2 != 0 {
        2u64
    } else {
        0u64
    }) == v) by (bit_vector)
        requires
            v < 4,
    ;
}

/// A pending-interruption value that a delivery gives is that of the delivery it asks for.
pub proof fn lemma_pending_round_trip(v: u64)
    requires
        pending_wf(v),
    ensures
        interruption(delivery(v)) == v,
{
    if v & 1 != 0 {
        let kind = (v >> 1u64) & 7;
        let vector = (v >> 16u64) as u8;
        let len = ((v >> 5u64) & 0xf) as u8;
        let e = event_bits(kind, vector, len);
        assert(e == 1u64 | (kind << 1u64) | (((len & 0xf) as u64) << 5u64) | ((vector as u64)
            << 16u64));
        assert((vector as u64) == (v >> 16u64) & 0xff && (len as u64) == (v >> 5u64) & 0xf && kind
            < 8) by (bit_vector)
            requires
                kind == (v >> 1u64) & 7,
                vector == (v >> 16u64) as u8,
                len == ((v >> 5u64) & 0xf) as u8,
        ;
        if v & 0x10 != 0 {
            let code = (v >> 32u64) as u32;
            assert(e | 0x10u64 | ((code as u64) << 32u64) == v) by (bit_vector)
                requires
                    v & 1 != 0,
                    v & 0x10 != 0,
                    kind == (v >> 1u64) & 7,
                    (vector as u64) == (v >> 16u64) & 0xff,
                    (len as u64) == (v >> 5u64) & 0xf,
                    code == (v >> 32u64) as u32,
                    (v >> 9u64) & 0x7f == 0,
                    (v >> 24u64) & 0xff == 0,
                    e == 1u64 | (kind << 1u64) | (((len & 0xf) as u64) << 5u64) | ((vector as u64)
                        << 16u64),
            ;
            assert(interruption(delivery(v)) == pending_bits(3, vector, Some(code), 0));
        } else {
            assert(e == v) by (bit_vector)
                requires
                    v & 1 != 0,
                    v & 0x10 == 0,
                    v >> 32u64 == 0,
                    kind == (v >> 1u64) & 7,
                    (vector as u64) == (v >> 16u64) & 0xff,
                    (len as u64) == (v >> 5u64) & 0xf,
                    (v >> 9u64) & 0x7f == 0,
                    (v >> 24u64) & 0xff == 0,
                    e == 1u64 | (kind << 1u64) | (((len & 0xf) as u64) << 5u64) | ((vector as u64)
                        << 16u64),
            ;
            if kind == 0 {
                assert(interruption(delivery(v)) == event_bits(0, vector, 0));
            } else if kind == 2 {
                assert(interruption(delivery(v)) == event_bits(2, 2, 0));
            } else if kind == 3 {
                assert(interruption(delivery(v)) == event_bits(3, vector, 0));
            } else if kind == 4 {
                assert(interruption(delivery(v)) == event_bits(4, vector, len));
            } else if kind == 5 {
                assert(interruption(delivery(v)) == event_bits(5, vector, len));
            } else {
                assert(interruption(delivery(v)) == event_bits(6, vector, len));
            }
        }
    }
}

} // verus!
