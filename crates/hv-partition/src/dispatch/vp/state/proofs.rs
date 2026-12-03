// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The state calls' decoding once their header and pages pass their checks, and a copy of the
//! XSAVE state that every VP can take, which the decoding of a SET_VP_STATE that fails before the
//! call copies the root's pages reads: such a call fails as its validity says, whatever the pages
//! hold.

use hv_abi_verus::hypercall::status;
use hv_abi_verus::vp::call_code::{GET_VP_STATE, SET_VP_STATE};
use hv_abi_verus::vp::{VP_STATE_MAX_PAGES, state_type};
use hv_hypercall::page::spec::le_bytes;
use hv_spec::abi::code;
use hv_spec::abi::decode::vp::{
    dirty_wf, has_run_page, merged, vp_dirty, vp_taken, xsave_call, xsave_ids, xsave_regs,
    xsave_size,
};
use hv_spec::abi::decode::{
    self, Inputs, header_vp, invalid, le_u16, le_u32, le_u64, malformed, root_ram, simple, value,
};
use hv_spec::abi::xsave;
use hv_spec::hypercall::vp::idle_child_vp;
use hv_spec::hypercall::{Call, Hypercall};
use hv_spec::state::{State, Vp};
use vstd::prelude::*;

verus! {

/// The decoding of state call `i` in `s` once its header and pages pass their checks (hv-spec's
/// `decode::vp::xsave_call`): the pages' size for an idle VP of a child, the register page, and
/// then the call, with the state's copy for SET_VP_STATE.
pub open spec fn state_call(s: State, i: Inputs) -> Hypercall {
    let v = header_vp(i.page);
    let pages = le_u32(i.page, 16) as nat;
    if idle_child_vp(s, v) && pages * 4096 < xsave_size(s.vp(v)) {
        malformed(i.rcx, status::INSUFFICIENT_BUFFER)
    } else if has_run_page(s, v) && !dirty_wf(i.registers) {
        invalid(i)
    } else if code(i.rcx) == value(GET_VP_STATE) {
        simple(Call::GetVpState { vp: v, ids: xsave_ids(s.vp(v)), dirty: vp_dirty(s, i, v) })
    } else if !idle_child_vp(s, v) {
        simple(Call::SetVpState { vp: v, regs: vp_taken(s, i, v), activity: s.vp(v).activity })
    } else {
        match xsave_regs(s.vp(v), i.state) {
            Some(regs) => simple(
                Call::SetVpState {
                    vp: v,
                    regs: merged(s.vp(v), vp_taken(s, i, v), regs),
                    activity: s.vp(v).activity,
                },
            ),
            None => invalid(i),
        }
    }
}

/// A state call's decoding is the state calls'.
pub proof fn lemma_xsave_decode(s: State, i: Inputs)
    requires
        code(i.rcx) == value(GET_VP_STATE) || code(i.rcx) == value(SET_VP_STATE),
    ensures
        decode::vp::decode(s, i) == xsave_call(s, i),
{
}

/// The decoding in `s` of state call `i`, whose header and pages pass their checks in `pre`, which
/// has `s`'s frames, is `state_call`.
pub proof fn lemma_state_call(pre: State, s: State, i: Inputs)
    requires
        s.frames == pre.frames,
        code(i.rcx) == value(GET_VP_STATE) || code(i.rcx) == value(SET_VP_STATE),
        le_u32(i.page, 16) <= VP_STATE_MAX_PAGES,
        le_u32(i.page, 20) == 0,
        le_u32(i.page, 12) == state_type::XSAVE.0,
        forall|k: int|
            0 <= k < le_u32(i.page, 16) ==> root_ram(
                pre,
                #[trigger] le_u64(i.page, 24 + 8 * k) as nat,
            ),
    ensures
        decode::vp::decode(s, i) == state_call(s, i),
{
    assert forall|k: int| 0 <= k < le_u32(i.page, 16) implies root_ram(
        s,
        #[trigger] le_u64(i.page, 24 + 8 * k) as nat,
    ) by {
        assert(root_ram(pre, le_u64(i.page, 24 + 8 * k) as nat));
    }
}

/// An XSAVE area of no component in use for VP `vp`: zeros, at least the area's size of them, but
/// XCOMP_BV, which names the components that the VP's CPUID table enables.
pub open spec fn empty_area(vp: Vp) -> Seq<u8> {
    let e = xsave::features(vp.cpuid);
    let n = if xsave::area_size(e) >= xsave::HEADER_END {
        xsave::area_size(e)
    } else {
        xsave::HEADER_END
    };
    let zeros = Seq::new(n, |k: int| 0u8);
    zeros.take(520) + le_bytes(xsave::xcomp_bv(e)) + zeros.skip(528)
}

/// Eight zero bytes at `off` read as zero.
proof fn lemma_zeros(s: Seq<u8>, off: int)
    requires
        0 <= off,
        off + 8 <= s.len(),
        forall|k: int| off <= k < off + 8 ==> s[k] == 0,
    ensures
        le_u32(s, off) == 0,
        le_u64(s, off) == 0,
{
    assert(s[off] == 0 && s[off + 1] == 0 && s[off + 2] == 0 && s[off + 3] == 0);
    assert(s[off + 4] == 0 && s[off + 5] == 0 && s[off + 6] == 0 && s[off + 7] == 0);
    assert(((0u8 as u16) | ((0u8 as u16) << 8)) == 0) by (bit_vector);
    assert(le_u16(s, off) == 0 && le_u16(s, off + 2) == 0);
    assert(le_u16(s, off + 4) == 0 && le_u16(s, off + 6) == 0);
    assert(((0u16 as u32) | ((0u16 as u32) << 16)) == 0) by (bit_vector);
    assert(le_u32(s, off) == 0 && le_u32(s, off + 4) == 0);
    assert(((0u32 as u64) | ((0u32 as u64) << 32)) == 0) by (bit_vector);
}

/// Every VP can take `empty_area`.
pub proof fn lemma_empty_area(vp: Vp)
    ensures
        xsave_regs(vp, empty_area(vp)) is Some,
{
    reveal(xsave_regs);
    let e = xsave::features(vp.cpuid);
    let x = xsave::xcomp_bv(e);
    let w = empty_area(vp);
    assert(w.len() >= xsave::area_size(e));
    let (b0, b1, b2, b3) = (w[520], w[521], w[522], w[523]);
    let (b4, b5, b6, b7) = (w[524], w[525], w[526], w[527]);
    assert(le_u64(w, 520) == (((b0 as u16 | (b1 as u16) << 8) as u32 | ((b2 as u16 | (b3 as u16)
        << 8) as u32) << 16) as u64 | (((b4 as u16 | (b5 as u16) << 8) as u32 | ((b6 as u16 | (
    b7 as u16) << 8) as u32) << 16) as u64) << 32));
    assert((((b0 as u16 | (b1 as u16) << 8) as u32 | ((b2 as u16 | (b3 as u16) << 8) as u32)
        << 16) as u64 | (((b4 as u16 | (b5 as u16) << 8) as u32 | ((b6 as u16 | (b7 as u16)
        << 8) as u32) << 16) as u64) << 32) == x) by (bit_vector)
        requires
            b0 == x as u8,
            b1 == (x >> 8u64) as u8,
            b2 == (x >> 16u64) as u8,
            b3 == (x >> 24u64) as u8,
            b4 == (x >> 32u64) as u8,
            b5 == (x >> 40u64) as u8,
            b6 == (x >> 48u64) as u8,
            b7 == (x >> 56u64) as u8,
    ;
    lemma_zeros(w, 512);
    lemma_zeros(w, 24);
    assert(0u64 & !e == 0) by (bit_vector);
    assert(0u32 & 0xFFFF_0000 == 0) by (bit_vector);
    assert(xsave::area_valid(e, w));
}

} // verus!
