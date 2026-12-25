// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_abi_verus::register::interrupt_state;
use hv_abi_verus::register::pending_interruption as pending;
use hv_abi_verus::register::register_name as name;
use hv_hypercall::page::spec::le_bytes;
use hv_partition::ports::spec::marked;
use hv_partition::ports::vps::TSC;
use hv_spec::abi::decode::vp::known_register;
use hv_spec::abi::decode::{le_u16, le_u32, le_u64, le_u128};
use hv_spec::abi::registers::{
    EAX, EBX, ECX, Table, cr4_allowed, gate, interruption_valid, pending_external, reports,
};
use hv_spec::abi::xsave::{XSAVE_REST, area_size, mxcsr_byte};
use hv_spec::abi::{reg_value, register_value_valid, reset_value, segment, table};
use hv_spec::prim::Regs;
use hv_virt::block::ControlBlock;
use hv_virt::block::spec::controls_wf;
use hv_virt::caps::Caps;
use hv_virt::event::Injection;
use hv_virt::guest::spec::{Guest, child_fixed, real_mode};
use hv_virt::guest::{Activity, CHILD_CR0, CHILD_CR4, CHILD_MCE, Owned, Reg, Segment};

use super::super::blocks::RESET_CR0;
use super::super::policy::value_valid;
use super::super::xsave::RESET_FEATURES;
use super::super::xsave::proofs::{lemma_reset_rest, lemma_rest_kept};
use super::super::xsave::spec::{mxcsr_loaded, reset_bytes};
use super::Loc;
use super::spec::*;
use crate::exits::{HIDDEN_CR4, OWNED_CR0, OWNED_CR4, cr4_run};
use crate::record::Record;
use crate::record::spec::ready;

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
/// and `after` write the value's halves. It has a solver of its own: in the module's, its cost
/// moved with the other lemmas', past rlimit 10 under some seeds.
#[verifier::spinoff_prover]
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

/// A record whose XSAVE area alone changed, as `regs::write_xmm` changes it, in the same frame, with
/// XMM register `k` at `value`, every other XMM register and byte as before, and MXCSR's bytes and
/// SSE's bit as XSAVE_REST reads them, moved XMM register `k` to `value`.
pub proof fn lemma_xmm_moved<B: ControlBlock>(old: Record<B>, new: Record<B>, k: usize, value: u128)
    requires
        k < 16,
        new == (Record { xsave_perm: new.xsave_perm, ..old }),
        new.xsave_perm@.ptr() == old.xsave_perm@.ptr(),
        new.xsave_perm@.is_init() == old.xsave_perm@.is_init(),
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

/// Writing `v` to CR0, as `regs::write` does, with the backend's fixed bits `f`, at most NE, makes
/// CR0 read as `v`, and hv still owns the bits that a child must not change.
pub proof fn lemma_cr0_written(v: u64, f: u64)
    requires
        f & !0x20u64 == 0,
    ensures
        (Owned { mask: OWNED_CR0, shadow: v & OWNED_CR0 }).visible((v & !CHILD_CR0) | f) == v,
        OWNED_CR0 & CHILD_CR0 == CHILD_CR0,
{
    assert(CHILD_CR0 == 0x6000_0000 && OWNED_CR0 == 0xe000_0020) by (compute_only);
    assert((((v & !0x6000_0000u64) | f) & !0xe000_0020u64) | ((v & 0xe000_0020u64) & 0xe000_0020u64)
        == v) by (bit_vector)
        requires
            f & !0x20u64 == 0,
    ;
    assert(0xe000_0020u64 & 0x6000_0000u64 == 0x6000_0000u64) by (bit_vector);
}

/// Writing `v` to CR4, as `regs::write` and a child's own MOV do, with the bits that hv owns in
/// their shadow and the backend's fixed bits `f`, at most VMXE, makes CR4 read as `v`. hv still
/// owns the bits that a child must not change, and MCE is set. The shadow holds no other bit where
/// `v` sets none that hv refuses.
pub proof fn lemma_cr4_written(v: u64, f: u64)
    requires
        f & !0x2000u64 == 0,
    ensures
        (Owned { mask: OWNED_CR4, shadow: v & OWNED_CR4 }).visible(cr4_run(v, f)) == v,
        OWNED_CR4 & CHILD_CR4 == CHILD_CR4 && OWNED_CR4 & CHILD_MCE == CHILD_MCE,
        cr4_run(v, f) & CHILD_MCE == CHILD_MCE,
        v & HIDDEN_CR4 == 0 ==> (v & OWNED_CR4) & !CHILD_MCE == 0,
{
    assert(OWNED_CR4 == 0x1_0388_6040 && HIDDEN_CR4 == 0x1_0388_6000) by (compute_only);
    assert(CHILD_CR4 == 0x1_0388_0000 && CHILD_MCE == 0x40) by (compute_only);
    let run = (v & !0x1_0388_6040u64) | 0x40 | f;
    assert((run & !0x1_0388_6040u64) | ((v & 0x1_0388_6040u64) & 0x1_0388_6040u64) == v && run
        & 0x40 == 0x40 && (v & 0x1_0388_6000u64 == 0 ==> (v & 0x1_0388_6040u64) & !0x40u64 == 0))
        by (bit_vector)
        requires
            run == (v & !0x1_0388_6040u64) | 0x40 | f,
            f & !0x2000u64 == 0,
    ;
    assert(0x1_0388_6040u64 & 0x1_0388_0000u64 == 0x1_0388_0000u64 && 0x1_0388_6040u64 & 0x40u64
        == 0x40u64) by (bit_vector);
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

/// Every register's place is one that `loc` uses, and only that register's but for the registers
/// that v0 holds at zero, which are nowhere.
pub proof fn lemma_loc(n: nat)
    ensures
        placed(loc(n)),
        !(loc(n) is Zero) ==> name_of(loc(n)) == n,
{
}

/// Two registers in the same place, somewhere, are the same register.
pub proof fn lemma_loc_injective(m: nat, n: nat)
    requires
        loc(m) == loc(n),
        !(loc(m) is Zero),
    ensures
        m == n,
{
    lemma_loc(m);
    lemma_loc(n);
}

/// The TLFS name by which hv answers a child's access to the MTRR at slot `k` in the run
/// (`child::mtrr::spec::tlfs_name`) is the name of the register at that slot, which GetVpRegisters
/// and SetVpRegisters read and write.
pub proof fn lemma_mtrr_name(k: usize)
    requires
        k < 28,
    ensures
        crate::child::mtrr::spec::tlfs_name(k as int) == name_of(Loc::Mtrr(k)),
{
}

/// A feature gate within `mask` stays within it.
proof fn lemma_gate(on: bool, bits: u64, mask: u64)
    requires
        bits & !mask == 0,
    ensures
        gate(on, bits) & !mask == 0,
{
    if !on {
        assert(0u64 & !mask == 0) by (bit_vector);
    }
}

/// CR4's bits that a VP's CPUID table can allow are none that hv refuses.
pub proof fn lemma_cr4_allowed(t: Table)
    ensures
        cr4_allowed(t) & HIDDEN_CR4 == 0,
{
    let m: u64 = 0x1877_1fff;
    assert(HIDDEN_CR4 == 0x1_0388_6000) by (compute_only);
    assert(0x800u64 & !m == 0 && 0x1000u64 & !m == 0 && 0x1_0000u64 & !m == 0) by (bit_vector)
        requires
            m == 0x1877_1fff,
    ;
    assert(0x2_0000u64 & !m == 0 && 0x4_0000u64 & !m == 0 && 0x10_0000u64 & !m == 0) by (bit_vector)
        requires
            m == 0x1877_1fff,
    ;
    assert(0x20_0000u64 & !m == 0 && 0x40_0000u64 & !m == 0 && 0x800_0000u64 & !m == 0)
        by (bit_vector)
        requires
            m == 0x1877_1fff,
    ;
    assert(0x1000_0000u64 & !m == 0) by (bit_vector)
        requires
            m == 0x1877_1fff,
    ;
    let g1 = gate(reports(t, 7, 0, ECX, 2), 0x800);
    let g2 = gate(reports(t, 7, 0, ECX, 16), 0x1000);
    let g3 = gate(reports(t, 7, 0, EBX, 0), 0x1_0000);
    let g4 = gate(reports(t, 1, 0, ECX, 17), 0x2_0000);
    let g5 = gate(reports(t, 1, 0, ECX, 26), 0x4_0000);
    let g6 = gate(reports(t, 7, 0, EBX, 7), 0x10_0000);
    let g7 = gate(reports(t, 7, 0, EBX, 20), 0x20_0000);
    let g8 = gate(reports(t, 7, 0, ECX, 3), 0x40_0000);
    let g9 = gate(reports(t, 7, 1, EAX, 6), 0x800_0000);
    let g10 = gate(reports(t, 7, 1, EAX, 26), 0x1000_0000);
    lemma_gate(reports(t, 7, 0, ECX, 2), 0x800, m);
    lemma_gate(reports(t, 7, 0, ECX, 16), 0x1000, m);
    lemma_gate(reports(t, 7, 0, EBX, 0), 0x1_0000, m);
    lemma_gate(reports(t, 1, 0, ECX, 17), 0x2_0000, m);
    lemma_gate(reports(t, 1, 0, ECX, 26), 0x4_0000, m);
    lemma_gate(reports(t, 7, 0, EBX, 7), 0x10_0000, m);
    lemma_gate(reports(t, 7, 0, EBX, 20), 0x20_0000, m);
    lemma_gate(reports(t, 7, 0, ECX, 3), 0x40_0000, m);
    lemma_gate(reports(t, 7, 1, EAX, 6), 0x800_0000, m);
    lemma_gate(reports(t, 7, 1, EAX, 26), 0x1000_0000, m);
    assert(cr4_allowed(t) == 0x7ff | g1 | g2 | g3 | g4 | g5 | g6 | g7 | g8 | g9 | g10);
    assert((0x7ffu64 | g1 | g2 | g3 | g4 | g5 | g6 | g7 | g8 | g9 | g10) & 0x1_0388_6000u64 == 0)
        by (bit_vector)
        requires
            m == 0x1877_1fff,
            g1 & !m == 0,
            g2 & !m == 0,
            g3 & !m == 0,
            g4 & !m == 0,
            g5 & !m == 0,
            g6 & !m == 0,
            g7 & !m == 0,
            g8 & !m == 0,
            g9 & !m == 0,
            g10 & !m == 0,
    ;
}

/// A pending interruption that VM entry can inject (`registers::interruption_valid`) is one that a
/// delivery gives.
pub proof fn lemma_interruption_wf(value: int)
    requires
        0 <= value < 0x1_0000_0000_0000_0000,
        interruption_valid(value),
    ensures
        pending_wf(value as u64),
{
    let v = value as u64;
    assert(pending::NMI == 2 && pending::EXCEPTION == 3 && pending::SOFTWARE_INTERRUPT == 4);
    assert(pending::PRIVILEGED_SOFTWARE_EXCEPTION == 5 && pending::SOFTWARE_EXCEPTION == 6);
    assert((v / 2) % 8 == (v >> 1u64) & 7 && (v / 0x10) % 2 == (v >> 4u64) & 1 && (v / 0x20) % 0x10
        == (v >> 5u64) & 0xf && v % 2 == v & 1 && (v / 0x200) % 0x80 == (v >> 9u64) & 0x7f && v
        / 0x1_0000_0000 == v >> 32u64) by (bit_vector);
    assert((v / 0x1_0000) % 0x1_0000 < 0x100 ==> (v >> 24u64) & 0xff == 0 && (v >> 16u64) & 0xff
        == (v / 0x1_0000) % 0x1_0000) by (bit_vector);
    assert(((v >> 4u64) & 1 == 1) == (v & 0x10 != 0)) by (bit_vector);
}

/// `lemma_valid_fits` for the names below the XMM registers': the activity state, the pending
/// events and debug exceptions, the interrupt state, and the general registers.
proof fn lemma_fits_events(t: Table, n: nat, value: int)
    requires
        known_register(n),
        n < name::XMM0.0,
        value_valid(t, n, value),
        0 <= value < 0x1_0000_0000_0000_0000_0000_0000_0000_0000,
    ensures
        fits(loc(n), value),
{
    reveal(register_value_valid);
    if n == name::PENDING_INTERRUPTION.0 {
        lemma_interruption_wf(value);
    }
}

/// `lemma_valid_fits` for the XMM, control, and debug registers.
proof fn lemma_fits_controls(t: Table, n: nat, value: int)
    requires
        known_register(n),
        name::XMM0.0 <= n < name::ES.0,
        value_valid(t, n, value),
        0 <= value < 0x1_0000_0000_0000_0000_0000_0000_0000_0000,
    ensures
        fits(loc(n), value),
{
    reveal(register_value_valid);
    if n == name::CR4.0 {
        let (v, a) = (value as u64, cr4_allowed(t));
        lemma_cr4_allowed(t);
        assert(HIDDEN_CR4 == 0x1_0388_6000) by (compute_only);
        assert(v & 0x1_0388_6000u64 == 0) by (bit_vector)
            requires
                v & !a == 0,
                a & 0x1_0388_6000u64 == 0,
        ;
    }
}

/// `lemma_valid_fits` for the segment and table registers.
proof fn lemma_fits_segments(t: Table, n: nat, value: int)
    requires
        known_register(n),
        name::ES.0 <= n < name::TSC.0,
        value_valid(t, n, value),
        0 <= value < 0x1_0000_0000_0000_0000_0000_0000_0000_0000,
    ensures
        fits(loc(n), value),
{
    reveal(register_value_valid);
}

/// `lemma_valid_fits` for the MSRs up to SFMASK.
proof fn lemma_fits_msrs(t: Table, n: nat, value: int)
    requires
        known_register(n),
        name::TSC.0 < n <= name::SFMASK.0,
        value_valid(t, n, value),
        0 <= value < 0x1_0000_0000_0000_0000_0000_0000_0000_0000,
    ensures
        fits(loc(n), value),
{
    reveal(register_value_valid);
}

/// `lemma_valid_fits` for the MTRRs and the MSRs after them.
proof fn lemma_fits_mtrrs(t: Table, n: nat, value: int)
    requires
        known_register(n),
        name::SFMASK.0 < n,
        value_valid(t, n, value),
        0 <= value < 0x1_0000_0000_0000_0000_0000_0000_0000_0000,
    ensures
        fits(loc(n), value),
{
    reveal(register_value_valid);
}

/// A value that register `n` of a VP with CPUID table `t` may hold fits the register's place.
pub proof fn lemma_valid_fits(t: Table, n: nat, value: int)
    requires
        known_register(n),
        n != TSC,
        value_valid(t, n, value),
        0 <= value < 0x1_0000_0000_0000_0000_0000_0000_0000_0000,
    ensures
        fits(loc(n), value),
{
    if n < name::XMM0.0 {
        lemma_fits_events(t, n, value);
    } else if n < name::ES.0 {
        lemma_fits_controls(t, n, value);
    } else if n < name::TSC.0 {
        lemma_fits_segments(t, n, value);
    } else if n <= name::SFMASK.0 {
        lemma_fits_msrs(t, n, value);
    } else {
        lemma_fits_mtrrs(t, n, value);
    }
}

/// Setting register `n` to `x` in a record that holds `regs` gives one that holds `regs` with `n`
/// at `x`, whatever the CPU that ran it last. A write of a stage B VP's pending interruption also
/// clears the record's mark of the PIC's delivery (`regs::write`), and so its PIC origin, as the VP
/// port's writes leave the VP (hv-partition's `ports::spec::set_regs`).
pub proof fn lemma_set<B: ControlBlock>(
    old: Record<B>,
    mid: Record<B>,
    new: Record<B>,
    features: u64,
    regs: Regs,
    n: nat,
    x: int,
)
    requires
        holds(old, features, regs),
        written(old, mid, n, x),
        mid.redo_pic == (old.redo_pic && loc(n) != Loc::Pending),
        new == (Record { last_cpu: new.last_cpu, ..mid }),
        known_register(n),
        n != TSC,
        area_size(features) <= 4096,
    ensures
        holds(
            new,
            features,
            if old.apic && n == name::PENDING_INTERRUPTION.0 {
                regs.insert(n, x).insert(name::PENDING_INTERRUPTION_ORIGIN.0 as nat, 0)
            } else {
                regs.insert(n, x)
            },
        ),
{
    let o = name::PENDING_INTERRUPTION_ORIGIN.0 as nat;
    let after = if old.apic && n == name::PENDING_INTERRUPTION.0 {
        regs.insert(n, x).insert(o, 0)
    } else {
        regs.insert(n, x)
    };
    assert forall|m: nat|
        known_register(m) && m != TSC && !(new.apic && m
            == name::TSC_DEADLINE.0) implies #[trigger] value(new, m) == reg_value(after, m) by {
        assert(value(new, m) == value(mid, m));
        assert(m != o);
        if m != n {
            lemma_loc(m);
            if !(loc(m) is Zero) && loc(m) == loc(n) {
                lemma_loc_injective(m, n);
            }
            assert(value(mid, m) == value(old, m));
            assert(value(old, m) == reg_value(regs, m));
        }
    }
    lemma_rest_kept(features, area(old), area(mid));
    assert(n != XSAVE_REST && o != XSAVE_REST);
    // The origin reads the pending interruption, which only its own write changes.
    let pi = name::PENDING_INTERRUPTION.0 as nat;
    lemma_loc(n);
    lemma_loc(pi);
    if loc(n) == Loc::Pending {
        lemma_loc_injective(n, pi);
    } else {
        assert(at(mid, Loc::Pending) == at(old, Loc::Pending));
    }
    assert(n != o);
}

/// Setting a stage B VP's PIC origin to `x` in a record that holds `regs` gives one that holds
/// `regs` with the origin that the write marks (hv-partition's `ports::spec::marked`): the record
/// marks its delivery to redo the PIC's if `x` is 1 (`regs::write_origin`), which the origin reads
/// as 1 only over an external interrupt from vector 16.
pub proof fn lemma_origin_set<B: ControlBlock>(
    old: Record<B>,
    new: Record<B>,
    features: u64,
    regs: Regs,
    x: int,
)
    requires
        holds(old, features, regs),
        old.apic,
        new == (Record { redo_pic: x == 1, ..old }),
    ensures
        holds(
            new,
            features,
            regs.insert(name::PENDING_INTERRUPTION_ORIGIN.0 as nat, marked(regs, x)),
        ),
{
    let (o, pi) = (name::PENDING_INTERRUPTION_ORIGIN.0 as nat, name::PENDING_INTERRUPTION.0 as nat);
    let after = regs.insert(o, marked(regs, x));
    assert forall|m: nat|
        known_register(m) && m != TSC && !(new.apic && m
            == name::TSC_DEADLINE.0) implies #[trigger] value(new, m) == reg_value(after, m) by {
        assert(value(new, m) == value(old, m));
        assert(m != o);
    }
    lemma_loc(pi);
    assert(known_register(pi));
    assert(value(old, pi) == reg_value(regs, pi));
    assert(o != XSAVE_REST);
}

/// A record's PIC origin reads 1 (`spec::origin`) exactly when it's a stage B VP's that owes the
/// PIC's external interrupt from vector 16: its delivery to redo is one, which the record marks the
/// PIC's (`Record::redo_pic`), as the run tests it (`child::pic_of`). Otherwise it reads 0.
pub proof fn lemma_origin_pic<B: ControlBlock>(rec: Record<B>)
    ensures
        origin(rec) == 0 || origin(rec) == 1,
        origin(rec) == 1 <==> rec.apic && rec.redo_pic && (rec.redo matches Some(
            Injection::Interrupt { vector },
        ) && vector >= 16),
{
    lemma_origin_delivery(rec.redo);
}

/// Delivery `redo` is an external interrupt from vector 16 exactly when its pending-interruption
/// value is one (hv-spec's `registers::pending_external`), as the PIC origin reads it
/// (`spec::origin`, `regs::origin_of`).
pub proof fn lemma_origin_delivery(redo: Option<Injection>)
    ensures
        pending_external(interruption(redo) as int) == (redo matches Some(
            Injection::Interrupt { vector },
        ) && vector >= 16),
{
    reveal(pending_external);
    let v = interruption(redo);
    assert(v % 2 == v & 1 && (v / 2) % 8 == (v >> 1u64) & 7 && (v / 0x1_0000) % 0x1_0000 == (v
        >> 16u64) & 0xffff) by (bit_vector);
    if let Some(e) = redo {
        let (kind, vector, code, len) = match e {
            Injection::Interrupt { vector } => (0u64, vector, None, 0u8),
            Injection::Nmi => (2u64, 2u8, None, 0u8),
            Injection::Exception { vector, error_code } => (3u64, vector, error_code, 0u8),
            Injection::Software { vector, insn_len, exception } => (
                if !exception {
                    4u64
                } else if vector == 1 {
                    5u64
                } else {
                    6u64
                },
                vector,
                None,
                insn_len,
            ),
        };
        assert(v == pending_bits(kind, vector, code, len));
        let b = event_bits(kind, vector, len);
        assert(b & 1 == 1 && (b >> 1u64) & 7 == kind && (b >> 16u64) & 0xffff == vector as u64)
            by (bit_vector)
            requires
                kind < 8,
                b == 1u64 | (kind << 1u64) | (((len & 0xf) as u64) << 5u64) | ((vector as u64)
                    << 16u64),
        ;
        if let Some(c) = code {
            let w = b | 0x10u64 | ((c as u64) << 32u64);
            assert(w & 1 == b & 1 && (w >> 1u64) & 7 == (b >> 1u64) & 7 && (w >> 16u64) & 0xffff
                == (b >> 16u64) & 0xffff) by (bit_vector)
                requires
                    w == b | 0x10u64 | ((c as u64) << 32u64),
            ;
        }
    }
}

/// A record that differs from `old` only in its activity and the CPU that ran it last holds the
/// same registers.
pub proof fn lemma_activated<B: ControlBlock>(
    old: Record<B>,
    new: Record<B>,
    features: u64,
    regs: hv_spec::prim::Regs,
)
    requires
        holds(old, features, regs),
        new.block.guest() == (hv_virt::guest::spec::Guest {
            activity: new.block.guest().activity,
            ..old.block.guest()
        }),
        new == (Record { block: new.block, last_cpu: new.last_cpu, ..old }),
    ensures
        holds(new, features, regs),
{
    assert forall|n: nat|
        hv_spec::abi::decode::vp::known_register(n) && n != hv_partition::ports::vps::TSC && !(
        new.apic && n == name::TSC_DEADLINE.0) implies #[trigger] value(new, n)
        == hv_spec::abi::reg_value(regs, n) by {
        assert(value(new, n) == value(old, n));
    }
}

/// The segment registers are the first eight after ES, each in its place.
pub proof fn lemma_segment_at(k: int)
    requires
        0 <= k < 8,
    ensures
        segment_index(segment_at(k)) == k,
        forall|j: int| 0 <= j < k ==> #[trigger] segment_at(j) != segment_at(k),
{
}

/// A guest whose first eight segment registers after ES are in their reset state has all its
/// segment registers so.
pub proof fn lemma_segments_reset(g: Guest)
    requires
        forall|j: int| 0 <= j < 8 ==> #[trigger] segment_reset(g, segment_at(j)),
    ensures
        forall|s: Segment| #[trigger] segment_reset(g, s),
{
    assert forall|s: Segment| #[trigger] segment_reset(g, s) by {
        assert(segment_at(segment_index(s) as int) == s);
    }
}

/// What a new VP's record holds, as `regs::build` makes it: among the rest, CR0 and CR4 hold their
/// reset values with the bits that the backend keeps set (`ControlBlock::fixed`), and CR4 with MCE
/// too (`exits::cr4_run`), and the VP is active with nothing to inject.
pub open spec fn reset_record<B: ControlBlock>(r: Record<B>) -> bool {
    let g = r.block.guest();
    &&& forall|x: Reg| #[trigger] resettable(x) ==> g.reg(x) == reset_reg(x)
    &&& g.cr0_owned.visible(g.reg(Reg::Cr0)) == RESET_CR0
    &&& g.cr4_owned.visible(g.reg(Reg::Cr4)) == 0
    &&& g.reg(Reg::Cr0) == 0x10 | B::spec_fixed().cr0
    &&& g.reg(Reg::Cr4) == cr4_run(0, B::spec_fixed().cr4)
    &&& g.activity == hv_virt::guest::Activity::Active && g.injection is None
    &&& !g.shadow && !g.nmi_blocked
    &&& r.redo is None && r.event0 == 0 && r.cr8 == 0 && r.xcr0 == 1
    &&& forall|k: int| 0 <= k < 7 ==> #[trigger] r.msrs[k] == 0
    &&& forall|k: int| 0 <= k < 28 ==> #[trigger] r.mtrrs[k] == 0
    &&& reset_bytes(RESET_FEATURES, area(r))
}

/// `lemma_reset_record` for the names below the XMM registers': the activity state, the pending
/// events and debug exceptions, the interrupt state, and the general registers.
proof fn lemma_reset_events<B: ControlBlock>(r: Record<B>, n: nat)
    requires
        reset_record(r),
        known_register(n),
        n < name::XMM0.0,
    ensures
        value(r, n) == reset_value(n),
{
    assert(0u64 | 0u64 == 0u64) by (bit_vector);
    assert(resettable(Reg::Rip) && resettable(Reg::Rflags) && resettable(Reg::PendingDebug));
    if name::RAX.0 <= n <= name::R15.0 {
        assert(resettable(Reg::Gpr((n - name::RAX.0) as u8)));
    }
}

/// `lemma_reset_record` for the XMM, control, and debug registers.
proof fn lemma_reset_controls<B: ControlBlock>(r: Record<B>, n: nat)
    requires
        reset_record(r),
        known_register(n),
        name::XMM0.0 <= n < name::ES.0,
    ensures
        value(r, n) == reset_value(n),
{
    if n <= name::XMM0.0 + 15 {
        lemma_zero_u128(area(r), 160 + 16 * (n - name::XMM0.0));
    } else if name::DR0.0 <= n <= name::DR3.0 {
        assert(resettable(Reg::Dr((n - name::DR0.0) as u8)));
    } else {
        assert(resettable(Reg::Cr2) && resettable(Reg::Cr3) && resettable(Reg::Dr6) && resettable(
            Reg::Dr7,
        ));
    }
}

/// `lemma_reset_record` for the segment and table registers.
proof fn lemma_reset_segments<B: ControlBlock>(r: Record<B>, n: nat)
    requires
        reset_record(r),
        known_register(n),
        name::ES.0 <= n < name::TSC.0,
    ensures
        value(r, n) == reset_value(n),
{
    if n <= name::TR.0 {
        let s = segment_at(n - name::ES.0);
        assert(resettable(Reg::Base(s)) && resettable(Reg::Limit(s)));
        assert(resettable(Reg::Selector(s)) && resettable(Reg::Attributes(s)));
        assert(segment_bits(0xffff_0000, 0xffff, 0xf000, 0x9b) as int == segment(
            0xFFFF_0000,
            0xFFFF,
            0xF000,
            0x9B,
        )) by (compute_only);
        assert(segment_bits(0, 0xffff, 0, 0x93) as int == segment(0, 0xFFFF, 0, 0x93))
            by (compute_only);
        assert(segment_bits(0, 0xffff, 0, 0x82) as int == segment(0, 0xFFFF, 0, 0x82))
            by (compute_only);
        assert(segment_bits(0, 0xffff, 0, 0x8b) as int == segment(0, 0xFFFF, 0, 0x8B))
            by (compute_only);
    } else {
        assert(resettable(Reg::GdtrBase) && resettable(Reg::GdtrLimit));
        assert(resettable(Reg::IdtrBase) && resettable(Reg::IdtrLimit));
        assert(table_bits(0, 0xffff) as int == table(0, 0xFFFF)) by (compute_only);
    }
}

/// `lemma_reset_record` for the MSRs and the MTRRs.
proof fn lemma_reset_msrs<B: ControlBlock>(r: Record<B>, n: nat)
    requires
        reset_record(r),
        known_register(n),
        name::TSC.0 < n,
    ensures
        value(r, n) == reset_value(n),
{
    assert(resettable(Reg::Efer) && resettable(Reg::Pat) && resettable(Reg::SysenterCs));
    assert(resettable(Reg::SysenterEip) && resettable(Reg::SysenterEsp));
}

/// A new VP's record holds the reset state: each register of v0's but the TSC, and the rest of the
/// XSAVE state, reads as its reset value, and nothing pending marks a PIC origin.
pub proof fn lemma_reset_record<B: ControlBlock>(r: Record<B>)
    requires
        reset_record(r),
    ensures
        holds(r, RESET_FEATURES, Map::empty()),
{
    assert forall|n: nat| known_register(n) && n != TSC implies #[trigger] value(r, n) == reg_value(
        Map::empty(),
        n,
    ) by {
        if n < name::XMM0.0 {
            lemma_reset_events(r, n);
        } else if n < name::ES.0 {
            lemma_reset_controls(r, n);
        } else if n < name::TSC.0 {
            lemma_reset_segments(r, n);
        } else {
            lemma_reset_msrs(r, n);
        }
    }
    lemma_reset_rest(area(r));
    hv_spec::abi::registers::proofs::lemma_none_external();
}

/// Segment register `s` of a new VP's control block is in its reset state.
proof fn lemma_reset_segment<B: ControlBlock>(r: Record<B>, s: Segment)
    requires
        reset_record(r),
    ensures
        segment_reset(r.block.guest(), s),
{
    assert(resettable(Reg::Base(s)) && resettable(Reg::Limit(s)));
    assert(resettable(Reg::Selector(s)) && resettable(Reg::Attributes(s)));
}

/// A new VP's control block is in real mode as RESET leaves a processor (hv-virt's `real_mode`),
/// with the bits that stay set in a child (`child_fixed`). That's only the producer's premise:
/// before VM entry accepts the block, hv-vmx's bridge (`block::proofs::lemma_view_passes`) also
/// needs valid IA32_PAT, SYSENTER MSRs, and IA32_DEBUGCTL, the block's state beyond the view, and
/// the entry's controls.
pub proof fn lemma_reset_real_mode<B: ControlBlock>(r: Record<B>)
    requires
        reset_record(r),
    ensures
        real_mode(r.block.guest(), child_fixed(B::spec_fixed())),
{
    assert(resettable(Reg::Rip) && resettable(Reg::Rflags) && resettable(Reg::Cr3));
    assert(resettable(Reg::Dr7) && resettable(Reg::Efer) && resettable(Reg::PendingDebug));
    assert(resettable(Reg::GdtrBase) && resettable(Reg::GdtrLimit));
    assert(resettable(Reg::IdtrBase) && resettable(Reg::IdtrLimit));
    lemma_reset_segment(r, Segment::Cs);
    lemma_reset_segment(r, Segment::Ss);
    lemma_reset_segment(r, Segment::Ds);
    lemma_reset_segment(r, Segment::Es);
    lemma_reset_segment(r, Segment::Fs);
    lemma_reset_segment(r, Segment::Gs);
    lemma_reset_segment(r, Segment::Ldtr);
    lemma_reset_segment(r, Segment::Tr);
    let (f, f4) = (B::spec_fixed().cr0, B::spec_fixed().cr4);
    B::lemma_fixed();
    assert((0x10u64 | f) & !0x6000_0000u64 == 0x10u64 | f) by (bit_vector)
        requires
            f & !0x20u64 == 0,
    ;
    assert(OWNED_CR4 == 0x1_0388_6040 && CHILD_MCE == 0x40) by (compute_only);
    assert((0u64 & !0x1_0388_6040u64) | 0x40 | f4 == f4 | 0x40) by (bit_vector);
}

/// A new VP's control block as `build` makes it (`block`), from `child_block`'s (`made`), then the
/// reset state and IA32_DEBUGCTL clear: canonical, with controls that every CPU with capabilities
/// `caps` accepts, CR0's and CR4's bits that hv owns as hv sets them, with no bit but MCE in CR4's
/// shadow (`record::spec::child_exits`), and nothing to inject, so DispatchVp can check it
/// (`record::spec::ready`, T7).
pub proof fn lemma_built_ready<B: ControlBlock>(made: B, block: B, caps: Caps)
    requires
        made.canonical(),
        controls_wf(&made, caps),
        made.guest().cr0_owned == (Owned { mask: OWNED_CR0, shadow: RESET_CR0 & OWNED_CR0 }),
        made.guest().cr4_owned == (Owned { mask: OWNED_CR4, shadow: 0 }),
        made.guest().reg(Reg::Cr0) == 0x10 | B::spec_fixed().cr0,
        made.guest().reg(Reg::Cr4) == cr4_run(0, B::spec_fixed().cr4),
        made.guest().injection is None,
        block.canonical(),
        block.filter_ok(caps) == made.filter_ok(caps),
        block.guest() == (Guest {
            regs: block.guest().regs,
            activity: Activity::Active,
            shadow: false,
            nmi_blocked: false,
            ..made.guest()
        }),
        block.guest().reg(Reg::Cr0) == made.guest().reg(Reg::Cr0),
        block.guest().reg(Reg::Cr4) == made.guest().reg(Reg::Cr4),
        block.guest().reg(Reg::DebugCtl) == 0,
    ensures
        ready(block, caps),
        block.guest().cr4_owned.shadow & !CHILD_MCE == 0,
{
    reveal(ready);
    let (f0, f4) = (B::spec_fixed().cr0, B::spec_fixed().cr4);
    B::lemma_fixed();
    assert(OWNED_CR0 == 0xe000_0020) by (compute_only);
    assert(RESET_CR0 == 0x6000_0010 && CHILD_CR0 == 0x6000_0000) by (compute_only);
    assert(((((0x10u64 | f0) & !0xe000_0020u64) | ((0x6000_0010u64 & 0xe000_0020u64)
        & 0xe000_0020u64)) & !0x6000_0000u64) | f0 == 0x10u64 | f0) by (bit_vector)
        requires
            f0 & !0x20u64 == 0,
    ;
    lemma_cr4_written(0, f4);
    assert(0u64 & OWNED_CR4 == 0 && 0u64 & !CHILD_MCE == 0) by (bit_vector);
}

} // verus!
