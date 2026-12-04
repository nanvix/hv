// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The state calls' decoding once their header and pages pass their checks.

use hv_abi_verus::hypercall::status;
use hv_abi_verus::vp::call_code::{GET_VP_STATE, SET_VP_STATE};
use hv_abi_verus::vp::{VP_STATE_MAX_PAGES, state_type};
use hv_spec::abi::code;
use hv_spec::abi::decode::vp::{
    dirty_wf, has_run_page, merged, vp_dirty, vp_taken, xsave_call, xsave_ids, xsave_regs,
    xsave_size,
};
use hv_spec::abi::decode::{
    self, Inputs, header_vp, invalid, le_u32, le_u64, malformed, root_ram, simple, value,
};
use hv_spec::hypercall::vp::idle_child_vp;
use hv_spec::hypercall::{Call, Hypercall};
use hv_spec::state::State;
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

} // verus!
