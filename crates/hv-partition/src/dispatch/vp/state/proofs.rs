// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The state calls' decoding once their header and pages pass their checks, and how they ran, by
//! outcome. As in `registers::proofs`, the calls keep the hides and the lemmas the unfolding.
//! Each outcome lemma takes its arm of `Partitions::get_vp_state` or `Partitions::set_vp_state`,
//! or, for a stage B child's VP's `APIC` state (`apic_call`), of `Partitions::get_vp_apic_state`
//! or `Partitions::set_vp_apic_state`.

use hv_abi_verus::hypercall::{PAGE_SIZE, Status, status};
use hv_abi_verus::vp::call_code::{GET_VP_STATE, SET_VP_STATE};
use hv_abi_verus::vp::{VP_STATE_MAX_PAGES, state_type};
use hv_hypercall::call::spec::{simple_ran, simple_wrote};
use hv_hypercall::page::spec::le_bytes;
use hv_spec::abi::apic::state::{state_ids, state_of, state_regs, state_valid};
use hv_spec::abi::apic::{checked, folded_name};
use hv_spec::abi::code;
use hv_spec::abi::decode::vp::{
    apic_partition, apic_state_size, apic_words, dirty, dirty_wf, has_run_page, merged, vp_dirty,
    vp_taken, xsave_call, xsave_ids, xsave_regs, xsave_size,
};
use hv_spec::abi::decode::{
    self, Inputs, header_vp, invalid, le_u32, le_u64, malformed, root_ram, simple, value,
};
use hv_spec::abi::encode::{dwords, state_pages, xsave_state};
use hv_spec::abi::reset_value;
use hv_spec::env::proofs::lemma_pool_moves_refl;
use hv_spec::env::vps_run;
use hv_spec::hypercall::vp::{idle_child_vp, set_state, values_valid};
use hv_spec::hypercall::{Call, Hypercall, Output, output, valid};
use hv_spec::invariant::inv;
use hv_spec::prim::{CpuId, RegId, Regs};
use hv_spec::state::{State, Vp};
use hv_spec::system::lock::runs_settle;
use vstd::prelude::*;

use super::super::proofs as vp_proofs;
use super::{StateRan, got, got_pages, set_ran};
use crate::dispatch::spec::{idle_refused, result_status};
use crate::partition::vp::spec::{hold_failed, refreshed, taken, valid_all};
use crate::partition::{Error, Reason};
use crate::ports::Vps;
use crate::ports::fold::lemma_state_folded;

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

/// GET_VP_STATE from input page `input`, which failed with status `r.0` and wrote nothing into
/// the pages, `r.7`, wrote the pages as `r` says (`got_pages`).
pub proof fn lemma_got_no_pages(input: Seq<u8>, r: StateRan)
    requires
        r.0 != status::SUCCESS,
        r.7@ == Seq::<u8>::empty(),
    ensures
        got_pages(input, r),
{
}

/// GET_VP_STATE from input page `input`, whose header or pages fail their checks in `pre` with
/// status `r.0` (`state_pages`), ran as `r` says (`got`): it changes nothing and writes no output.
pub proof fn lemma_got_refused(pre: State, input: Seq<u8>, out_page: Seq<u8>, r: StateRan)
    requires
        r.0 != status::SUCCESS && r.0 != status::INSUFFICIENT_MEMORY,
        r.0 != status::INSUFFICIENT_BUFFER,
        forall|i: Inputs|
            i.page == input ==> #[trigger] xsave_call(pre, i) == malformed(i.rcx, r.0),
        r.1 == 0,
        r.3@ == Output::None,
        r.4@ == pre,
        r.5@ == pre,
    ensures
        got(input, out_page, r),
{
    assert forall|i: Inputs|
        i.page == input && i.registers == r.6@ && i.state == r.7@ && code(i.rcx) == value(
            GET_VP_STATE,
        ) implies {
        &&& simple_ran(r.4@, r.5@, #[trigger] decode::vp::decode(r.4@, i), r.0, r.3@)
        &&& simple_wrote(r.4@, i, decode::vp::decode(r.4@, i), r.0, r.3@, out_page, r.1 as nat)
    } by {
        lemma_xsave_decode(pre, i);
    }
}

/// A state call from input page `input`, whose header and pages pass their checks in `pre`
/// (`state_pages`), decodes as `state_call` says in `lin`, `pre` once other CPUs than `me` ran.
pub(super) proof fn lemma_state_decode(pre: State, lin: State, me: CpuId, input: Seq<u8>, op: nat)
    requires
        op == value(GET_VP_STATE) || op == value(SET_VP_STATE),
        runs_settle(pre, lin, me),
        le_u32(input, 16) <= VP_STATE_MAX_PAGES,
        le_u32(input, 20) == 0,
        le_u32(input, 12) == state_type::XSAVE.0,
        forall|k: int|
            0 <= k < le_u32(input, 16) ==> root_ram(
                pre,
                #[trigger] le_u64(input, 24 + 8 * k) as nat,
            ),
    ensures
        forall|i: Inputs|
            i.page == input && code(i.rcx) == op ==> #[trigger] decode::vp::decode(lin, i)
                == state_call(lin, i),
{
    assert forall|i: Inputs|
        i.page == input && code(i.rcx) == op implies #[trigger] decode::vp::decode(lin, i)
        == state_call(lin, i) by {
        lemma_state_call(pre, lin, i);
    }
}

/// GET_VP_STATE from input page `input`, which read the XSAVE state of VP `header_vp(input)` as
/// the table's call does when it succeeds (`Partitions::get_vp_state`'s `Ok` arm), in `lin`, with
/// register page `page` and output `regs`, wrote the state into the first page as `r.7`, and then
/// wrote the state's size, `size`, at the start of the output buffer, from `before` to `out_page`,
/// ran as `r` says (`got`), and wrote the pages as it says (`got_pages`).
pub proof fn lemma_got_read(
    pre: State,
    lin: State,
    input: Seq<u8>,
    page: Seq<u8>,
    regs: Regs,
    size: u64,
    before: Seq<u8>,
    out_page: Seq<u8>,
    r: StateRan,
)
    requires
        forall|i: Inputs|
            i.page == input && code(i.rcx) == value(GET_VP_STATE) ==> #[trigger] decode::vp::decode(
                lin,
                i,
            ) == state_call(lin, i),
        le_u32(input, 12) == state_type::XSAVE.0,
        ({
            let v = header_vp(input);
            let call = Call::GetVpState { vp: v, ids: xsave_ids(lin.vp(v)), dirty: dirty(page) };
            &&& dirty_wf(page)
            &&& refreshed(pre, lin, v)
            &&& valid(lin, call)
            &&& output(lin, call, Output::State { regs })
            &&& size as nat == xsave_size(lin.vp(v))
            &&& le_u32(input, 16) * PAGE_SIZE >= size
        }),
        before.len() == PAGE_SIZE,
        out_page == before.take(0) + le_bytes(size) + before.skip(8),
        r.0 == status::SUCCESS,
        r.1 == 8,
        r.3@ == (Output::State { regs }),
        r.4@ == lin,
        r.5@ == lin,
        r.6@ == page,
        r.7@ == xsave_state(lin.vp(header_vp(input)), regs),
    ensures
        got(input, out_page, r),
        got_pages(input, r),
{
    let v = header_vp(input);
    let call = Call::GetVpState { vp: v, ids: xsave_ids(lin.vp(v)), dirty: dirty(page) };
    hv_hypercall::page::proofs::lemma_le_bytes(size);
    lemma_pool_moves_refl(lin);
    assert(lin.has_vp(v));
    assert(out_page.take(8) =~= le_bytes(size));
    assert forall|i: Inputs|
        i.page == input && i.registers == r.6@ && code(i.rcx) == value(GET_VP_STATE) implies {
        &&& simple_ran(r.4@, r.5@, #[trigger] decode::vp::decode(r.4@, i), r.0, r.3@)
        &&& simple_wrote(r.4@, i, decode::vp::decode(r.4@, i), r.0, r.3@, out_page, r.1 as nat)
        &&& decode::vp::decode(r.4@, i) is Simple
        &&& r.7@ == state_pages(r.4@, i, decode::vp::decode(r.4@, i)->call, r.3@)
    } by {
        assert(decode::vp::decode(lin, i) == simple(call));
    }
}

/// GET_VP_STATE from input page `input`, whose pages can't hold the XSAVE state of VP
/// `header_vp(input)`, an idle VP of a child in `lin` (`Partitions::get_vp_state`'s
/// `Reason::Buffer` arm), and which then wrote the state's size, `size`, at the start of the
/// output buffer, from `before` to `out_page`, ran as `r` says (`got`).
pub proof fn lemma_got_short(
    lin: State,
    input: Seq<u8>,
    size: u64,
    before: Seq<u8>,
    out_page: Seq<u8>,
    r: StateRan,
)
    requires
        forall|i: Inputs|
            i.page == input && code(i.rcx) == value(GET_VP_STATE) ==> #[trigger] decode::vp::decode(
                lin,
                i,
            ) == state_call(lin, i),
        le_u32(input, 12) == state_type::XSAVE.0,
        idle_child_vp(lin, header_vp(input)),
        size as nat == xsave_size(lin.vp(header_vp(input))),
        le_u32(input, 16) * PAGE_SIZE < size,
        before.len() == PAGE_SIZE,
        out_page == before.take(0) + le_bytes(size) + before.skip(8),
        r.0 == status::INSUFFICIENT_BUFFER,
        r.1 == 8,
        r.3@ == Output::None,
        r.4@ == lin,
        r.5@ == lin,
    ensures
        got(input, out_page, r),
{
    hv_hypercall::page::proofs::lemma_le_bytes(size);
    assert(out_page.take(8) =~= le_bytes(size));
}

/// GET_VP_STATE from input page `input` whose table call failed with `e`, as that call says
/// (`Partitions::get_vp_state`'s other `Err` arms), in `lin`, from `pre`, on CPU `me`, with
/// register page `page`, ending in `post`, ran as `r` says (`got`): a VP that a dispatch runs fails
/// in `lin`, a malformed register page fails the decoding, and a partition or VP that doesn't exist
/// fails in `pre`.
pub proof fn lemma_got_failed(
    pre: State,
    lin: State,
    post: State,
    me: CpuId,
    e: Error,
    input: Seq<u8>,
    page: Seq<u8>,
    out_page: Seq<u8>,
    r: StateRan,
)
    requires
        forall|i: Inputs|
            i.page == input && code(i.rcx) == value(GET_VP_STATE) ==> #[trigger] decode::vp::decode(
                lin,
                i,
            ) == state_call(lin, i),
        ({
            let v = header_vp(input);
            match e {
                Error::Invalid(Reason::Parameter) => {
                    &&& lin == post
                    &&& !dirty_wf(page)
                    &&& idle_child_vp(lin, v)
                    &&& le_u32(input, 16) * PAGE_SIZE >= xsave_size(lin.vp(v))
                },
                _ => {
                    &&& post == pre
                    &&& dirty_wf(page)
                    &&& match e {
                        Error::Invalid(Reason::Partition) => lin == pre && !pre.is_child(
                            v.partition,
                        ),
                        Error::Invalid(Reason::VpIndex) => lin == pre && pre.is_child(v.partition)
                            && !pre.has_vp(v),
                        Error::Invalid(Reason::VpState) => hold_failed(pre, lin, v, me),
                        _ => false,
                    }
                },
            }
        }),
        r.0 == result_status(Err(e)),
        r.1 == 0,
        r.3@ == Output::None,
        r.4@ == lin,
        r.5@ == if e == Error::Invalid(Reason::VpState) {
            lin
        } else {
            post
        },
        r.6@ == page,
    ensures
        got(input, out_page, r),
{
    let v = header_vp(input);
    let call = Call::GetVpState {
        vp: v,
        ids: xsave_ids(lin.vp(v)),
        dirty: if has_run_page(lin, v) {
            dirty(page)
        } else {
            Map::empty()
        },
    };
    if e == Error::Invalid(Reason::VpState) {
        assert(lin.has_vp(v) && dirty_wf(page));
        vp_proofs::lemma_ran(lin, lin, call, Err(e));
    } else if e != Error::Invalid(Reason::Parameter) {
        vp_proofs::lemma_ran(pre, post, call, Err(e));
    }
}

/// `state_pages` rejected the header or a page before the table saw SET_VP_STATE.
pub(super) proof fn lemma_set_refused(input: Seq<u8>, r: StateRan)
    requires
        r.0 != status::SUCCESS && r.0 != status::INSUFFICIENT_MEMORY,
        r.5@ == r.4@,
        forall|i: Inputs|
            i.page == input ==> #[trigger] xsave_call(r.4@, i) == malformed(i.rcx, r.0),
    ensures
        set_ran(input, r),
{
    assert forall|i: Inputs|
        i.page == input && code(i.rcx) == value(SET_VP_STATE) implies simple_ran(
        r.4@,
        r.5@,
        #[trigger] decode::vp::decode(r.4@, i),
        r.0,
        r.3@,
    ) by {
        lemma_xsave_decode(r.4@, i);
    }
}

/// `set_vp_state`'s success: the XSAVE registers override the valid dirty fields of the register page.
pub(super) proof fn lemma_set_ok<V: Vps>(input: Seq<u8>, r: StateRan)
    requires
        forall|i: Inputs|
            i.page == input && code(i.rcx) == value(SET_VP_STATE) ==> #[trigger] decode::vp::decode(
                r.4@,
                i,
            ) == state_call(r.4@, i),
        forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
        forall|vp: Vp, regs: Regs| #[trigger]
            values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        ({
            let lin = r.4@;
            let v = header_vp(input);
            let vp = lin.vp(v);
            let low = taken::<V>(dirty(r.6@), vp);
            let regs = low.union_prefer_right(xsave_regs(vp, r.7@)->Some_0);
            let call = Call::SetVpState { vp: v, regs, activity: vp.activity };
            &&& dirty_wf(r.6@)
            &&& le_u32(input, 16) * PAGE_SIZE >= xsave_size(vp)
            &&& xsave_regs(vp, r.7@) is Some
            &&& valid_all::<V>(vp.cpuid, low)
            &&& valid(lin, call)
            &&& output(lin, call, Output::None)
            &&& r.5@ == set_state(lin, v, regs, vp.activity, 0)
        }),
        r.0 == status::SUCCESS,
        r.3@ == Output::None,
    ensures
        set_ran(input, r),
{
    let v = header_vp(input);
    let vp = r.4@.vp(v);
    let low = decode::vp::taken(r.6@, vp);
    assert(low == taken::<V>(dirty(r.6@), vp));
    decode::vp::lemma_merged(vp, low, xsave_regs(vp, r.7@)->Some_0);
    lemma_pool_moves_refl(r.5@);
}

/// `set_vp_state`'s `RegisterValue`: an invalid dirty or XSAVE register rejects the decoded call,
/// in either stage: its registers hold no name that stage B's decoding folds, so a stage B call's
/// validity checks them all one by one (`abi::apic::checked`).
pub(super) proof fn lemma_set_value<V: Vps>(input: Seq<u8>, r: StateRan)
    requires
        forall|i: Inputs|
            i.page == input && code(i.rcx) == value(SET_VP_STATE) ==> #[trigger] decode::vp::decode(
                r.4@,
                i,
            ) == state_call(r.4@, i),
        forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
        forall|vp: Vp, regs: Regs| #[trigger]
            values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        ({
            let v = header_vp(input);
            let vp = r.4@.vp(v);
            let low = taken::<V>(dirty(r.6@), vp);
            let regs = low.union_prefer_right(xsave_regs(vp, r.7@)->Some_0);
            &&& dirty_wf(r.6@)
            &&& idle_child_vp(r.4@, v)
            &&& le_u32(input, 16) * PAGE_SIZE >= xsave_size(vp)
            &&& xsave_regs(vp, r.7@) is Some
            &&& !(valid_all::<V>(vp.cpuid, low) && values_valid(vp, regs))
        }),
        r.0 == status::INVALID_REGISTER_VALUE,
        r.3@ == Output::None,
        r.5@ == r.4@,
    ensures
        set_ran(input, r),
{
    let lin = r.4@;
    let v = header_vp(input);
    let vp = lin.vp(v);
    let low = decode::vp::taken(r.6@, vp);
    let xregs = xsave_regs(vp, r.7@)->Some_0;
    assert(low == taken::<V>(dirty(r.6@), vp));
    decode::vp::lemma_merged(vp, low, xregs);
    vp_proofs::lemma_page_unfolded(r.6@, vp);
    lemma_xsave_unfolded(vp, r.7@);
    let regs = merged(vp, low, xregs);
    assert(checked(lin.partitions[v.partition].apic, regs) =~= regs);
    let call = Call::SetVpState { vp: v, regs, activity: vp.activity };
    vp_proofs::lemma_ran(lin, lin, call, Err(Error::Invalid(Reason::RegisterValue)));
}

/// The registers that XSAVE state `state` gives VP `vp` (`decode::vp::xsave_regs`), XMM0 to XMM15
/// and `XSAVE_REST`, are no name that stage B's decoding folds (`abi::apic::folded_name`).
proof fn lemma_xsave_unfolded(vp: Vp, state: Seq<u8>)
    requires
        xsave_regs(vp, state) is Some,
    ensures
        forall|n: RegId| #[trigger]
            xsave_regs(vp, state)->Some_0.contains_key(n) ==> !folded_name(n),
{
    reveal(xsave_regs);
}

/// `set_vp_state`'s `Parameter`: the register page or the XSAVE copy fails decoding.
pub(super) proof fn lemma_set_malformed(input: Seq<u8>, r: StateRan)
    requires
        forall|i: Inputs|
            i.page == input && code(i.rcx) == value(SET_VP_STATE) ==> #[trigger] decode::vp::decode(
                r.4@,
                i,
            ) == state_call(r.4@, i),
        idle_child_vp(r.4@, header_vp(input)),
        le_u32(input, 16) * PAGE_SIZE >= xsave_size(r.4@.vp(header_vp(input))),
        !dirty_wf(r.6@) || xsave_regs(r.4@.vp(header_vp(input)), r.7@) is None,
        r.0 == status::INVALID_PARAMETER,
        r.5@ == r.4@,
    ensures
        set_ran(input, r),
{
}

/// `set_vp_state`'s `Buffer`: the pages are too small before decoding either copy.
pub(super) proof fn lemma_set_short(input: Seq<u8>, r: StateRan)
    requires
        forall|i: Inputs|
            i.page == input && code(i.rcx) == value(SET_VP_STATE) ==> #[trigger] decode::vp::decode(
                r.4@,
                i,
            ) == state_call(r.4@, i),
        idle_child_vp(r.4@, header_vp(input)),
        le_u32(input, 16) * PAGE_SIZE < xsave_size(r.4@.vp(header_vp(input))),
        r.0 == status::INSUFFICIENT_BUFFER,
        r.5@ == r.4@,
    ensures
        set_ran(input, r),
{
}

/// `set_vp_state`'s other failures: the child or VP is absent, or its VP is already running.
pub(super) proof fn lemma_set_failed(e: Error, input: Seq<u8>, r: StateRan)
    requires
        forall|i: Inputs|
            i.page == input && code(i.rcx) == value(SET_VP_STATE) ==> #[trigger] decode::vp::decode(
                r.4@,
                i,
            ) == state_call(r.4@, i),
        match e {
            Error::Invalid(reason) => idle_refused(r.4@, header_vp(input), reason),
            _ => false,
        },
        dirty_wf(r.6@),
        r.0 == result_status(Err(e)),
        r.3@ == Output::None,
        r.5@ == r.4@,
    ensures
        set_ran(input, r),
{
    let lin = r.4@;
    let v = header_vp(input);
    let vp = lin.vp(v);
    let low = if has_run_page(lin, v) {
        decode::vp::taken(r.6@, vp)
    } else {
        Map::empty()
    };
    let call = Call::SetVpState { vp: v, regs: low, activity: vp.activity };
    vp_proofs::lemma_ran(lin, lin, call, Err(e));
}

/// The decoding of `APIC` state call `i` in `s` once its header and pages pass their checks, for a
/// VP of a stage B partition (hv-spec's `decode::vp::apic_state_call`): the pages' size for an
/// idle VP of a child, the register page, and then the call, with the state's copy for
/// SET_VP_STATE.
pub open spec fn apic_call(s: State, i: Inputs) -> Hypercall {
    let v = header_vp(i.page);
    let pages = le_u32(i.page, 16) as nat;
    let words = apic_words(i.state);
    if idle_child_vp(s, v) && pages * 4096 < apic_state_size() {
        malformed(i.rcx, status::INSUFFICIENT_BUFFER)
    } else if has_run_page(s, v) && !dirty_wf(i.registers) {
        invalid(i)
    } else if code(i.rcx) == value(GET_VP_STATE) {
        simple(Call::GetVpState { vp: v, ids: state_ids(), dirty: vp_dirty(s, i, v) })
    } else if !idle_child_vp(s, v) {
        simple(Call::SetVpState { vp: v, regs: vp_taken(s, i, v), activity: s.vp(v).activity })
    } else if state_valid(s.vp(v), words, i.tsc) {
        simple(
            Call::SetVpState {
                vp: v,
                regs: merged(s.vp(v), vp_taken(s, i, v), state_regs(s.vp(v), words, i.tsc)),
                activity: s.vp(v).activity,
            },
        )
    } else {
        invalid(i)
    }
}

/// A partition whose VP's `APIC` state a state call names is a stage B one exactly when it's a
/// stage B child, as hv-spec's invariant keeps the root a stage A partition, and the `APIC` state's
/// type of any other partition's VP fails with FEATURE_UNAVAILABLE, whatever else the VMCALL
/// reads.
pub(super) proof fn lemma_apic_partition(s: State, input: Seq<u8>)
    requires
        inv(s),
        le_u32(input, 20) == 0,
        le_u32(input, 16) <= VP_STATE_MAX_PAGES,
        le_u32(input, 12) == state_type::APIC.0,
    ensures
        ({
            let p = header_vp(input).partition;
            apic_partition(s, header_vp(input)) == (s.is_child(p) && s.partitions[p].apic)
        }),
        !apic_partition(s, header_vp(input)) ==> forall|i: Inputs|
            i.page == input ==> #[trigger] xsave_call(s, i) == malformed(
                i.rcx,
                status::FEATURE_UNAVAILABLE,
            ),
{
}

/// An `APIC` state call from input page `input`, whose header and pages pass their checks in
/// `pre` (`state_pages`), for a VP of a stage B partition there, decodes as `apic_call` says in
/// `lin`, `pre` once other CPUs than `me` ran: runs change neither the frames nor a partition's
/// stage.
pub(super) proof fn lemma_apic_decode(pre: State, lin: State, me: CpuId, input: Seq<u8>, op: nat)
    requires
        op == value(GET_VP_STATE) || op == value(SET_VP_STATE),
        runs_settle(pre, lin, me),
        le_u32(input, 16) <= VP_STATE_MAX_PAGES,
        le_u32(input, 20) == 0,
        le_u32(input, 12) == state_type::APIC.0,
        apic_partition(pre, header_vp(input)),
        forall|k: int|
            0 <= k < le_u32(input, 16) ==> root_ram(
                pre,
                #[trigger] le_u64(input, 24 + 8 * k) as nat,
            ),
    ensures
        forall|i: Inputs|
            i.page == input && code(i.rcx) == op ==> #[trigger] decode::vp::decode(lin, i)
                == apic_call(lin, i),
{
    let p = header_vp(input).partition;
    assert(vps_run(pre.partitions[p], lin.partitions[p]));
    assert forall|i: Inputs|
        i.page == input && code(i.rcx) == op implies #[trigger] decode::vp::decode(lin, i)
        == apic_call(lin, i) by {
        assert forall|k: int| 0 <= k < le_u32(i.page, 16) implies root_ram(
            lin,
            #[trigger] le_u64(i.page, 24 + 8 * k) as nat,
        ) by {
            assert(root_ram(pre, le_u64(i.page, 24 + 8 * k) as nat));
        }
    }
}

/// GET_VP_STATE from input page `input`, which read the `APIC` state of VP `header_vp(input)` as
/// the table's call does when it succeeds (`Partitions::get_vp_apic_state`'s `Ok` arm), in `lin`,
/// with register page `page` and output `regs`, wrote the state into the first page as `r.7`, and
/// then wrote the state's size, `size`, at the start of the output buffer, from `before` to
/// `out_page`, ran as `r` says (`got`), and wrote the pages as it says (`got_pages`).
pub(super) proof fn lemma_apic_got_read(
    lin: State,
    input: Seq<u8>,
    page: Seq<u8>,
    regs: Regs,
    size: u64,
    before: Seq<u8>,
    out_page: Seq<u8>,
    r: StateRan,
)
    requires
        forall|i: Inputs|
            i.page == input && code(i.rcx) == value(GET_VP_STATE) ==> #[trigger] decode::vp::decode(
                lin,
                i,
            ) == apic_call(lin, i),
        le_u32(input, 12) == state_type::APIC.0,
        ({
            let v = header_vp(input);
            let call = Call::GetVpState { vp: v, ids: state_ids(), dirty: dirty(page) };
            &&& dirty_wf(page)
            &&& valid(lin, call)
            &&& output(lin, call, Output::State { regs })
            &&& size as nat == apic_state_size()
            &&& le_u32(input, 16) * PAGE_SIZE >= size
        }),
        before.len() == PAGE_SIZE,
        out_page == before.take(0) + le_bytes(size) + before.skip(8),
        r.0 == status::SUCCESS,
        r.1 == 8,
        r.3@ == (Output::State { regs }),
        r.4@ == lin,
        r.5@ == lin,
        r.6@ == page,
        r.7@ == dwords(state_of(lin.vp(header_vp(input)), r.8@)),
    ensures
        got(input, out_page, r),
        got_pages(input, r),
{
    let v = header_vp(input);
    let call = Call::GetVpState { vp: v, ids: state_ids(), dirty: dirty(page) };
    hv_hypercall::page::proofs::lemma_le_bytes(size);
    lemma_pool_moves_refl(lin);
    assert(out_page.take(8) =~= le_bytes(size));
    assert forall|i: Inputs|
        i.page == input && i.registers == r.6@ && code(i.rcx) == value(GET_VP_STATE) implies {
        &&& simple_ran(r.4@, r.5@, #[trigger] decode::vp::decode(r.4@, i), r.0, r.3@)
        &&& simple_wrote(r.4@, i, decode::vp::decode(r.4@, i), r.0, r.3@, out_page, r.1 as nat)
        &&& decode::vp::decode(r.4@, i) is Simple
        &&& i.tsc == r.8@ ==> r.7@ == state_pages(r.4@, i, decode::vp::decode(r.4@, i)->call, r.3@)
    } by {
        assert(decode::vp::decode(lin, i) == simple(call));
    }
}

/// GET_VP_STATE from input page `input`, with no pages, so that they can't hold the `APIC` state
/// of VP `header_vp(input)`, an idle VP of a child in `lin` (`Partitions::get_vp_apic_state`'s
/// `Reason::Buffer` arm), and which then wrote the state's size, `size`, at the start of the output
/// buffer, from `before` to `out_page`, ran as `r` says (`got`).
pub(super) proof fn lemma_apic_got_short(
    lin: State,
    input: Seq<u8>,
    size: u64,
    before: Seq<u8>,
    out_page: Seq<u8>,
    r: StateRan,
)
    requires
        forall|i: Inputs|
            i.page == input && code(i.rcx) == value(GET_VP_STATE) ==> #[trigger] decode::vp::decode(
                lin,
                i,
            ) == apic_call(lin, i),
        le_u32(input, 12) == state_type::APIC.0,
        idle_child_vp(lin, header_vp(input)),
        size as nat == apic_state_size(),
        le_u32(input, 16) * PAGE_SIZE < size,
        before.len() == PAGE_SIZE,
        out_page == before.take(0) + le_bytes(size) + before.skip(8),
        r.0 == status::INSUFFICIENT_BUFFER,
        r.1 == 8,
        r.3@ == Output::None,
        r.4@ == lin,
        r.5@ == lin,
    ensures
        got(input, out_page, r),
{
    hv_hypercall::page::proofs::lemma_le_bytes(size);
    assert(out_page.take(8) =~= le_bytes(size));
}

/// GET_VP_STATE of the `APIC` state from input page `input`, whose table call failed with `e`, as
/// that call says (`Partitions::get_vp_apic_state`'s non-buffer `Err` arms), in `lin`,
/// from `pre`, on CPU `me`, with register page `page`, ending in `post`, ran as `r` says (`got`): a
/// VP that a dispatch runs fails in `lin`, a malformed register page fails the decoding, and a VP
/// that doesn't exist fails in `pre`.
pub(super) proof fn lemma_apic_got_failed(
    pre: State,
    lin: State,
    post: State,
    me: CpuId,
    e: Error,
    input: Seq<u8>,
    page: Seq<u8>,
    out_page: Seq<u8>,
    r: StateRan,
)
    requires
        forall|i: Inputs|
            i.page == input && code(i.rcx) == value(GET_VP_STATE) ==> #[trigger] decode::vp::decode(
                lin,
                i,
            ) == apic_call(lin, i),
        ({
            let v = header_vp(input);
            match e {
                Error::Invalid(Reason::Parameter) => {
                    &&& lin == post
                    &&& !dirty_wf(page)
                    &&& idle_child_vp(lin, v)
                    &&& le_u32(input, 16) * PAGE_SIZE >= apic_state_size()
                },
                _ => {
                    &&& post == pre
                    &&& dirty_wf(page)
                    &&& match e {
                        Error::Invalid(Reason::VpIndex) => lin == pre && pre.is_child(v.partition)
                            && !pre.has_vp(v),
                        Error::Invalid(Reason::VpState) => hold_failed(pre, lin, v, me),
                        _ => false,
                    }
                },
            }
        }),
        r.0 == result_status(Err(e)),
        r.1 == 0,
        r.3@ == Output::None,
        r.4@ == lin,
        r.5@ == if e == Error::Invalid(Reason::VpState) {
            lin
        } else {
            post
        },
        r.6@ == page,
    ensures
        got(input, out_page, r),
{
    let v = header_vp(input);
    let call = Call::GetVpState {
        vp: v,
        ids: state_ids(),
        dirty: if has_run_page(lin, v) {
            dirty(page)
        } else {
            Map::empty()
        },
    };
    if e == Error::Invalid(Reason::VpState) {
        assert(lin.has_vp(v) && dirty_wf(page));
        vp_proofs::lemma_ran(lin, lin, call, Err(e));
    } else if e != Error::Invalid(Reason::Parameter) {
        vp_proofs::lemma_ran(pre, post, call, Err(e));
    }
}

/// SET_VP_STATE of the `APIC` state from input page `input` that the table's call took
/// (`Partitions::set_vp_apic_state`'s `Ok` arm): the state's registers over the valid fields that
/// it takes from the register page.
pub(super) proof fn lemma_apic_set_ok<V: Vps>(input: Seq<u8>, r: StateRan)
    requires
        forall|i: Inputs|
            i.page == input && code(i.rcx) == value(SET_VP_STATE) ==> #[trigger] decode::vp::decode(
                r.4@,
                i,
            ) == apic_call(r.4@, i),
        forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
        forall|vp: Vp, regs: Regs| #[trigger]
            values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        ({
            let lin = r.4@;
            let v = header_vp(input);
            let vp = lin.vp(v);
            let low = taken::<V>(dirty(r.6@), vp);
            let words = apic_words(r.7@);
            let regs = low.union_prefer_right(state_regs(vp, words, r.8@));
            let call = Call::SetVpState { vp: v, regs, activity: vp.activity };
            &&& dirty_wf(r.6@)
            &&& le_u32(input, 16) * PAGE_SIZE >= apic_state_size()
            &&& state_valid(vp, words, r.8@)
            &&& valid_all::<V>(vp.cpuid, low)
            &&& valid(lin, call)
            &&& output(lin, call, Output::None)
            &&& r.5@ == set_state(lin, v, regs, vp.activity, 0)
        }),
        r.0 == status::SUCCESS,
        r.3@ == Output::None,
    ensures
        set_ran(input, r),
{
    let v = header_vp(input);
    let vp = r.4@.vp(v);
    let low = decode::vp::taken(r.6@, vp);
    assert(low == taken::<V>(dirty(r.6@), vp));
    decode::vp::lemma_merged(vp, low, state_regs(vp, apic_words(r.7@), r.8@));
    lemma_pool_moves_refl(r.5@);
}

/// SET_VP_STATE of the `APIC` state from input page `input` whose table call found a field that
/// the VP can't hold among those that it takes from the register page, once the state passed
/// (`Partitions::set_vp_apic_state`'s `Reason::RegisterValue` arm): the decoded call's validity
/// checks those fields alone, since the state's registers are names that stage B's decoding folds
/// (`abi::apic::checked`, `ports::fold::lemma_state_folded`).
pub(super) proof fn lemma_apic_set_value<V: Vps>(input: Seq<u8>, r: StateRan)
    requires
        forall|i: Inputs|
            i.page == input && code(i.rcx) == value(SET_VP_STATE) ==> #[trigger] decode::vp::decode(
                r.4@,
                i,
            ) == apic_call(r.4@, i),
        forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
        forall|vp: Vp, regs: Regs| #[trigger]
            values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        ({
            let v = header_vp(input);
            let vp = r.4@.vp(v);
            &&& dirty_wf(r.6@)
            &&& idle_child_vp(r.4@, v)
            &&& r.4@.partitions[v.partition].apic
            &&& le_u32(input, 16) * PAGE_SIZE >= apic_state_size()
            &&& state_valid(vp, apic_words(r.7@), r.8@)
            &&& !valid_all::<V>(vp.cpuid, taken::<V>(dirty(r.6@), vp))
        }),
        r.0 == status::INVALID_REGISTER_VALUE,
        r.3@ == Output::None,
        r.5@ == r.4@,
    ensures
        set_ran(input, r),
{
    let lin = r.4@;
    let v = header_vp(input);
    let vp = lin.vp(v);
    let low = decode::vp::taken(r.6@, vp);
    let w = state_regs(vp, apic_words(r.7@), r.8@);
    assert(low == taken::<V>(dirty(r.6@), vp));
    vp_proofs::lemma_page_unfolded(r.6@, vp);
    lemma_state_folded(vp, apic_words(r.7@), r.8@);
    let regs = merged(vp, low, w);
    assert(checked(true, regs) =~= low);
    let call = Call::SetVpState { vp: v, regs, activity: vp.activity };
    vp_proofs::lemma_ran(lin, lin, call, Err(Error::Invalid(Reason::RegisterValue)));
}

/// SET_VP_STATE of the `APIC` state from input page `input` whose register page or state fails
/// the decoding (`Partitions::set_vp_apic_state`'s `Reason::Parameter` arm).
pub(super) proof fn lemma_apic_set_malformed(input: Seq<u8>, r: StateRan)
    requires
        forall|i: Inputs|
            i.page == input && code(i.rcx) == value(SET_VP_STATE) ==> #[trigger] decode::vp::decode(
                r.4@,
                i,
            ) == apic_call(r.4@, i),
        idle_child_vp(r.4@, header_vp(input)),
        le_u32(input, 16) * PAGE_SIZE >= apic_state_size(),
        !dirty_wf(r.6@) || !state_valid(r.4@.vp(header_vp(input)), apic_words(r.7@), r.8@),
        r.0 == status::INVALID_PARAMETER,
        r.5@ == r.4@,
    ensures
        set_ran(input, r),
{
}

/// SET_VP_STATE of the `APIC` state from input page `input` with no pages
/// (`Partitions::set_vp_apic_state`'s `Reason::Buffer` arm).
pub(super) proof fn lemma_apic_set_short(input: Seq<u8>, r: StateRan)
    requires
        forall|i: Inputs|
            i.page == input && code(i.rcx) == value(SET_VP_STATE) ==> #[trigger] decode::vp::decode(
                r.4@,
                i,
            ) == apic_call(r.4@, i),
        idle_child_vp(r.4@, header_vp(input)),
        le_u32(input, 16) * PAGE_SIZE < apic_state_size(),
        r.0 == status::INSUFFICIENT_BUFFER,
        r.5@ == r.4@,
    ensures
        set_ran(input, r),
{
}

/// SET_VP_STATE of the `APIC` state from input page `input` whose VP doesn't exist or runs
/// (`Partitions::set_vp_apic_state`'s other `Err` arms but the setup one).
pub(super) proof fn lemma_apic_set_failed(e: Error, input: Seq<u8>, r: StateRan)
    requires
        forall|i: Inputs|
            i.page == input && code(i.rcx) == value(SET_VP_STATE) ==> #[trigger] decode::vp::decode(
                r.4@,
                i,
            ) == apic_call(r.4@, i),
        match e {
            Error::Invalid(reason) => idle_refused(r.4@, header_vp(input), reason),
            _ => false,
        },
        dirty_wf(r.6@),
        r.0 == result_status(Err(e)),
        r.3@ == Output::None,
        r.5@ == r.4@,
    ensures
        set_ran(input, r),
{
    let lin = r.4@;
    let v = header_vp(input);
    let vp = lin.vp(v);
    let low = if has_run_page(lin, v) {
        decode::vp::taken(r.6@, vp)
    } else {
        Map::empty()
    };
    let call = Call::SetVpState { vp: v, regs: low, activity: vp.activity };
    vp_proofs::lemma_ran(lin, lin, call, Err(e));
}

} // verus!
