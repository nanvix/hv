// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How the register calls ran, by outcome: each outcome's proof is a lemma of its own, which keeps
//! `get_vp_registers_call`, `set_vp_registers_call`, and `set_apic_registers_call` within the
//! rlimit.
//! - The calls hide the decoding and the predicates that they only hand over, and the lemmas
//!   unfold them. Each `hide` adds a case for every spec function that the call reaches to its
//!   fuel axiom, so new reasoning belongs in a lemma here rather than in more hides.
//! - Each outcome lemma's requires restate that outcome's arm of the table call's ensures
//!   (`Partitions::get_vp_registers`, `Partitions::set_vp_registers`, or
//!   `Partitions::set_apic_registers`), and change with them.

use hv_abi_verus::hypercall::{Status, status as code};
use hv_abi_verus::register::register_name;
use hv_abi_verus::vp::call_code::{GET_VP_REGISTERS, SET_VP_REGISTERS};
use hv_abi_verus::vp::{GET_REGISTERS_MAX, SET_REGISTERS_MAX};
use hv_hypercall::call::spec::{simple_ran, simple_wrote};
use hv_spec::abi::apic::{self, checked, folded_name};
use hv_spec::abi::code as call_code;
use hv_spec::abi::decode::vp::{
    apic_partition, assoc_reserved_zero, assocs, decode as decode_vp, dirty, dirty_wf, folded,
    has_run_page, invalid_in, known_register, merged, names as decode_names, names_initial_id,
    page_regs, vp_register, written, xmm,
};
use hv_spec::abi::decode::{self, Inputs, header_vp, le_u32, malformed, value};
use hv_spec::abi::encode::register_values;
use hv_spec::abi::{reg, register_value_valid, reset_value, value_valid as abi_value_valid};
use hv_spec::env::proofs::lemma_pool_moves_refl;
use hv_spec::env::{runs_settle, vps_run};
use hv_spec::exit::keeps_page;
use hv_spec::hypercall::partition::{in_setup, tsc_offset_property};
use hv_spec::hypercall::vp::{
    page_registers, page_regs_valid, set_state, tsc_register, values_valid,
};
use hv_spec::hypercall::{Call, Output, output, valid};
use hv_spec::invariant::inv;
use hv_spec::prim::{CpuId, RegId, Regs};
use hv_spec::state::{Activity, State, Vp};
use vstd::prelude::*;

use super::super::proofs::{
    self as vp_proofs, apic_set_call, get_registers_call, set_registers_call,
};
use crate::dispatch::spec::{assoc_at, status};
use crate::partition::vp::page::dirty_name;
use crate::partition::vp::spec::{
    apic_checks, apic_lists, apic_registers, hold_failed, lists, names_of, pairs_valid, refreshed,
    regs_of, set_registers, taken, valid_all,
};
use crate::partition::{Error, Reason, TSC_OFFSET};
use crate::ports::Vps;
use crate::ports::fold::lemma_folded;
use crate::ports::spec::{apic_fold, record_regs, stage_b_name};
use crate::ports::vps::{INTERNAL_ACTIVITY_STATE, INTERRUPT_STATE, TSC};

verus! {

/// GET_VP_REGISTERS from input page `p` that doesn't decode in `pre`, with status `st`, as its
/// count or one of its names says, ran so with register page `page`: it changes nothing, and it
/// writes nothing into output buffer `out_page`.
pub(super) proof fn lemma_get_registers_refused(
    pre: State,
    p: Seq<u8>,
    page: Seq<u8>,
    out_page: Seq<u8>,
    st: Status,
)
    requires
        st == code::INVALID_PARAMETER || st == code::UNKNOWN_REGISTER_NAME,
        forall|i: Inputs|
            i.page == p && call_code(i.rcx) == value(GET_VP_REGISTERS) ==> #[trigger] decode_vp(
                pre,
                i,
            ) == malformed(i.rcx, st),
    ensures
        forall|i: Inputs|
            i.page == p && i.registers == page && call_code(i.rcx) == value(GET_VP_REGISTERS) ==> {
                &&& simple_ran(pre, pre, #[trigger] decode_vp(pre, i), st, Output::None)
                &&& simple_wrote(pre, i, decode_vp(pre, i), st, Output::None, out_page, 0)
            },
{
}

/// GET_VP_REGISTERS from input page `p`, whose names are its VP's registers in `pre`, decodes as
/// `get_registers_call` says in `lin`, `pre` once other CPUs than `me` ran.
pub(super) proof fn lemma_get_registers_decode(pre: State, lin: State, me: CpuId, p: Seq<u8>)
    requires
        runs_settle(pre, lin, me),
        le_u32(p, 12) <= GET_REGISTERS_MAX,
        forall|j: int|
            0 <= j < le_u32(p, 12) ==> vp_register(
                pre,
                header_vp(p),
                #[trigger] le_u32(p, 16 + 4 * j) as nat,
            ),
    ensures
        forall|i: Inputs|
            i.page == p && call_code(i.rcx) == value(GET_VP_REGISTERS) ==> #[trigger] decode_vp(
                lin,
                i,
            ) == get_registers_call(lin, i),
{
    vp_proofs::lemma_vp_registers_settle(pre, lin, header_vp(p), me);
    assert forall|i: Inputs|
        i.page == p && call_code(i.rcx) == value(GET_VP_REGISTERS) implies #[trigger] decode_vp(
        lin,
        i,
    ) == get_registers_call(lin, i) by {
        vp_proofs::lemma_get_registers_known(lin, i);
    }
}

/// GET_VP_REGISTERS from input page `p`, which read registers `names`, the page's, of VP
/// `header_vp(p)` as the table's call does when it succeeds (`Partitions::get_vp_registers`' `Ok`
/// arm), in `lin`, `pre` once the call refreshed the VP, with register page `page` and output
/// `regs`, and which then wrote their values into output buffer `out_page`, ran as hv-spec decodes
/// it there.
pub(super) proof fn lemma_get_registers_ok(
    pre: State,
    lin: State,
    p: Seq<u8>,
    names: Seq<u32>,
    page: Seq<u8>,
    regs: Regs,
    out_page: Seq<u8>,
)
    requires
        forall|i: Inputs|
            i.page == p && call_code(i.rcx) == value(GET_VP_REGISTERS) ==> #[trigger] decode_vp(
                lin,
                i,
            ) == get_registers_call(lin, i),
        names.len() == le_u32(p, 12),
        names_of(names) == decode_names(p, names.len()),
        ({
            let v = header_vp(p);
            let call = Call::GetVpState { vp: v, ids: names_of(names), dirty: dirty(page) };
            &&& dirty_wf(page)
            &&& refreshed(pre, lin, v)
            &&& valid(lin, call)
            &&& output(lin, call, Output::State { regs })
        }),
        out_page.take(16 * names.len() as int) == register_values(p, regs, names.len()),
    ensures
        forall|i: Inputs|
            i.page == p && i.registers == page && call_code(i.rcx) == value(GET_VP_REGISTERS) ==> {
                &&& simple_ran(
                    lin,
                    lin,
                    #[trigger] decode_vp(lin, i),
                    code::SUCCESS,
                    Output::State { regs },
                )
                &&& simple_wrote(
                    lin,
                    i,
                    decode_vp(lin, i),
                    code::SUCCESS,
                    Output::State { regs },
                    out_page,
                    16 * names.len(),
                )
            },
{
    lemma_pool_moves_refl(lin);
    vp_proofs::lemma_register_values_len(p, regs, names.len());
    assert(lin.has_vp(header_vp(p)));
}

/// GET_VP_REGISTERS from input page `p` whose table call failed with `e`, as that call says
/// (`Partitions::get_vp_registers`' `Err` arms), in `lin`, from `pre`, on CPU `me`, with register
/// page `page`, ending in `post`, ran as hv-spec decodes it there, and it wrote nothing into output
/// buffer `out_page`: a VP that a dispatch runs fails in `lin`, a malformed register page fails the
/// decoding, and a partition or VP that doesn't exist fails in `pre`.
pub(super) proof fn lemma_get_registers_failed(
    pre: State,
    lin: State,
    post: State,
    me: CpuId,
    e: Error,
    p: Seq<u8>,
    page: Seq<u8>,
    out_page: Seq<u8>,
)
    requires
        forall|i: Inputs|
            i.page == p && call_code(i.rcx) == value(GET_VP_REGISTERS) ==> #[trigger] decode_vp(
                lin,
                i,
            ) == get_registers_call(lin, i),
        ({
            let v = header_vp(p);
            match e {
                Error::Invalid(Reason::Parameter) => {
                    &&& lin == post
                    &&& !dirty_wf(page)
                    &&& refreshed(pre, post, v)
                    &&& post.is_child(v.partition)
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
    ensures
        forall|i: Inputs|
            i.page == p && i.registers == page && call_code(i.rcx) == value(GET_VP_REGISTERS) ==> {
                &&& simple_ran(
                    lin,
                    if e == Error::Invalid(Reason::VpState) {
                        lin
                    } else {
                        post
                    },
                    #[trigger] decode_vp(lin, i),
                    status(e),
                    Output::None,
                )
                &&& simple_wrote(lin, i, decode_vp(lin, i), status(e), Output::None, out_page, 0)
            },
{
    let v = header_vp(p);
    let call = Call::GetVpState {
        vp: v,
        ids: decode_names(p, le_u32(p, 12) as nat),
        dirty: if has_run_page(lin, v) {
            dirty(page)
        } else {
            Map::empty()
        },
    };
    if e == Error::Invalid(Reason::VpState) {
        assert(lin.has_vp(v) && dirty_wf(page));
        vp_proofs::lemma_ran(lin, lin, call, Err(e));
    } else if e == Error::Invalid(Reason::Parameter) {
        assert(lin.has_vp(v));
    } else {
        vp_proofs::lemma_ran(pre, post, call, Err(e));
    }
}

/// The `pairs` that `set_registers_pairs` read from input page `p` in `pre` for a VP of a stage A
/// partition, the first ones of `all`, which name the VP's registers there, are what the table's
/// `set_vp_registers` takes (`lists`), and they give the page's `RegisterAssoc`s.
pub(super) proof fn lemma_set_registers_lists<V: Vps>(
    pre: State,
    p: Seq<u8>,
    all: Seq<(u32, u128)>,
    kept: bool,
)
    requires
        inv(pre),
        !(pre.is_child(header_vp(p).partition) && pre.partitions[header_vp(p).partition].apic),
        kept == (pre.is_child(header_vp(p).partition) && keeps_page(
            pre.partitions[header_vp(p).partition],
        )),
        forall|n: nat| known_register(n) ==> #[trigger] V::known(n),
        le_u32(p, 12) <= all.len(),
        forall|j: int| 0 <= j < le_u32(p, 12) ==> #[trigger] all[j] == assoc_at(p, j),
        forall|j: int|
            0 <= j < le_u32(p, 12) ==> vp_register(
                pre,
                header_vp(p),
                #[trigger] le_u32(p, 16 + 32 * j) as nat,
            ),
    ensures
        !apic_partition(pre, header_vp(p)),
        ({
            let pairs = all.take(le_u32(p, 12) as int);
            &&& tsc_register() == TSC as nat
            &&& tsc_offset_property() == TSC_OFFSET as nat
            &&& lists::<V>(pairs, Seq::empty())
            &&& forall|n: nat| dirty_name(n) ==> #[trigger] V::known(n)
            &&& pairs.len() == le_u32(p, 12)
            &&& forall|j: int| 0 <= j < pairs.len() ==> #[trigger] pairs[j] == assoc_at(p, j)
            &&& regs_of(pairs) == assocs(p, pairs.len())
        }),
{
    let pairs = all.take(le_u32(p, 12) as int);
    reveal(tsc_register);
    reveal(tsc_offset_property);
    vp_proofs::lemma_assocs(p, all, le_u32(p, 12) as nat);
    vp_proofs::lemma_vp_registers_named(pre, header_vp(p), kept, false);
    assert forall|k: int| 0 <= k < pairs.len() implies V::known(#[trigger] pairs[k].0 as nat)
        || page_registers().contains(pairs[k].0 as nat) by {
        assert(pairs[k] == assoc_at(p, k));
    }
    assert forall|n: nat| dirty_name(n) implies #[trigger] V::known(n) by {
        assert(known_register(n));
    }
    assert(V::known(INTERRUPT_STATE as nat)) by {
        assert(known_register(INTERRUPT_STATE as nat));
    }
}

/// SET_VP_REGISTERS from input page `p`, whose `RegisterAssoc`s passed `set_registers_pairs`'
/// checks in `pre`, for a VP of a stage A partition, decodes as `set_registers_call` says in
/// `lin`, `pre` once other CPUs than `me` ran.
pub(super) proof fn lemma_set_registers_decode(pre: State, lin: State, me: CpuId, p: Seq<u8>)
    requires
        !apic_partition(pre, header_vp(p)),
        runs_settle(pre, lin, me),
        le_u32(p, 12) <= SET_REGISTERS_MAX,
        forall|j: int| 0 <= j < le_u32(p, 12) ==> #[trigger] assoc_reserved_zero(p, 16 + 32 * j),
        forall|j: int|
            0 <= j < le_u32(p, 12) ==> vp_register(
                pre,
                header_vp(p),
                #[trigger] le_u32(p, 16 + 32 * j) as nat,
            ),
    ensures
        forall|i: Inputs|
            i.page == p && call_code(i.rcx) == value(SET_VP_REGISTERS) ==> #[trigger] decode_vp(
                lin,
                i,
            ) == set_registers_call(lin, i),
{
    vp_proofs::lemma_vp_stage_a(pre, lin, header_vp(p), me);
    vp_proofs::lemma_vp_registers_settle(pre, lin, header_vp(p), me);
    assert forall|i: Inputs|
        i.page == p && call_code(i.rcx) == value(SET_VP_REGISTERS) implies #[trigger] decode_vp(
        lin,
        i,
    ) == set_registers_call(lin, i) by {
        vp_proofs::lemma_set_registers_known(lin, i);
    }
}

/// SET_VP_REGISTERS from input page `p`, which set registers of VP `header_vp(p)` as the table's
/// call does when it succeeds (`Partitions::set_vp_registers`' `Ok` arm), in `lin`, `pre` once the
/// call refreshed the VP, from `pairs`, the page's `RegisterAssoc`s, and register page `page`,
/// ending in `post` with output `out`, ran as hv-spec decodes it there.
pub(super) proof fn lemma_set_registers_ok<V: Vps>(
    pre: State,
    lin: State,
    post: State,
    out: Output,
    p: Seq<u8>,
    pairs: Seq<(u32, u128)>,
    page: Seq<u8>,
)
    requires
        forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
        forall|vp: Vp, regs: Regs| #[trigger]
            values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        forall|i: Inputs|
            i.page == p && call_code(i.rcx) == value(SET_VP_REGISTERS) ==> #[trigger] decode_vp(
                lin,
                i,
            ) == set_registers_call(lin, i),
        pairs.len() == le_u32(p, 12),
        forall|j: int| 0 <= j < pairs.len() ==> #[trigger] pairs[j] == assoc_at(p, j),
        regs_of(pairs) == assocs(p, pairs.len()),
        ({
            let v = header_vp(p);
            let call = set_registers::<V>(lin, v, regs_of(pairs), dirty(page));
            &&& dirty_wf(page)
            &&& refreshed(pre, lin, v)
            &&& pairs_valid::<V>(lin.vp(v).cpuid, pairs)
            &&& valid_all::<V>(lin.vp(v).cpuid, taken::<V>(dirty(page), lin.vp(v)))
            &&& valid(lin, call)
            &&& output(lin, call, out)
            &&& post == set_state(lin, v, call->regs, call->activity, out->value)
        }),
    ensures
        forall|i: Inputs|
            i.page == p && i.registers == page && call_code(i.rcx) == value(SET_VP_REGISTERS)
                ==> simple_ran(lin, post, #[trigger] decode_vp(lin, i), code::SUCCESS, out),
{
    let v = header_vp(p);
    let count = pairs.len();
    let regs = written(lin.vp(v), p, count);
    let low = if has_run_page(lin, v) {
        decode::vp::taken(page, lin.vp(v))
    } else {
        Map::empty()
    };
    let call = Call::SetVpState {
        vp: v,
        regs: merged(lin.vp(v), low, regs),
        activity: if regs.contains_key(INTERNAL_ACTIVITY_STATE as nat) {
            Activity::Active
        } else {
            lin.vp(v).activity
        },
    };
    vp_proofs::lemma_pairs_valid::<V>(lin.vp(v), p, pairs, count);
    decode::vp::lemma_written(lin.vp(v), p, count);
    decode::vp::lemma_merged(lin.vp(v), low, regs);
    assert(lin.has_vp(v));
    assert(low == taken::<V>(dirty(page), lin.vp(v)));
    assert(regs == assocs(p, count));
    assert(call == set_registers::<V>(lin, v, regs_of(pairs), dirty(page)));
    lemma_pool_moves_refl(post);
}

/// SET_VP_REGISTERS from input page `p` whose table call refused a value or a hypercall MSR
/// (`Reason::RegisterValue`), as that call says (`Partitions::set_vp_registers`' arm for it), for
/// a VP of a stage A partition, in `lin`, `pre` once other CPUs than `me` ran and the call
/// refreshed the VP, from `pairs`, the page's `RegisterAssoc`s, and register page `page`, ran as
/// hv-spec decodes it there: it changes nothing.
pub(super) proof fn lemma_set_registers_refused_ran<V: Vps>(
    pre: State,
    lin: State,
    me: CpuId,
    p: Seq<u8>,
    pairs: Seq<(u32, u128)>,
    page: Seq<u8>,
)
    requires
        !apic_partition(pre, header_vp(p)),
        runs_settle(pre, lin, me),
        forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
        forall|vp: Vp, regs: Regs| #[trigger]
            values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        forall|i: Inputs|
            i.page == p && call_code(i.rcx) == value(SET_VP_REGISTERS) ==> #[trigger] decode_vp(
                lin,
                i,
            ) == set_registers_call(lin, i),
        pairs.len() == le_u32(p, 12),
        forall|j: int| 0 <= j < pairs.len() ==> #[trigger] pairs[j] == assoc_at(p, j),
        regs_of(pairs) == assocs(p, pairs.len()),
        ({
            let v = header_vp(p);
            let call = set_registers::<V>(lin, v, regs_of(pairs), dirty(page));
            &&& dirty_wf(page)
            &&& refreshed(pre, lin, v)
            &&& !(pairs_valid::<V>(lin.vp(v).cpuid, pairs) && valid_all::<V>(
                lin.vp(v).cpuid,
                taken::<V>(dirty(page), lin.vp(v)),
            ) && values_valid(lin.vp(v), call->regs) && page_regs_valid(
                lin.partitions[v.partition],
                call->regs,
            ))
            &&& lin.is_child(v.partition)
        }),
    ensures
        forall|i: Inputs|
            i.page == p && i.registers == page && call_code(i.rcx) == value(SET_VP_REGISTERS)
                ==> simple_ran(
                lin,
                lin,
                #[trigger] decode_vp(lin, i),
                status(Error::Invalid(Reason::RegisterValue)),
                Output::None,
            ),
{
    let v = header_vp(p);
    let count = pairs.len();
    let regs = written(lin.vp(v), p, count);
    let low = if has_run_page(lin, v) {
        decode::vp::taken(page, lin.vp(v))
    } else {
        Map::empty()
    };
    let call = Call::SetVpState {
        vp: v,
        regs: merged(lin.vp(v), low, regs),
        activity: if regs.contains_key(INTERNAL_ACTIVITY_STATE as nat) {
            Activity::Active
        } else {
            lin.vp(v).activity
        },
    };
    vp_proofs::lemma_vp_stage_a(pre, lin, v, me);
    assert(lin.has_vp(v));
    assert(low == taken::<V>(dirty(page), lin.vp(v)));
    vp_proofs::lemma_set_registers_refused::<V>(lin, v, p, count, pairs, page, low, call);
    vp_proofs::lemma_ran(lin, lin, call, Err(Error::Invalid(Reason::RegisterValue)));
}

/// SET_VP_REGISTERS from input page `p` whose table call failed with `e`, other than
/// `Reason::RegisterValue`, as that call says (`Partitions::set_vp_registers`' other `Err`
/// arms), in `lin`, from `pre`, on CPU `me`, with register page `page`, ending in `post`, ran as
/// hv-spec decodes it there: a VP that a dispatch runs fails in `lin`, a malformed register page
/// fails the decoding, and a partition or VP that doesn't exist fails in `pre`.
pub(super) proof fn lemma_set_registers_failed(
    pre: State,
    lin: State,
    post: State,
    me: CpuId,
    e: Error,
    p: Seq<u8>,
    page: Seq<u8>,
)
    requires
        forall|i: Inputs|
            i.page == p && call_code(i.rcx) == value(SET_VP_REGISTERS) ==> #[trigger] decode_vp(
                lin,
                i,
            ) == set_registers_call(lin, i),
        ({
            let v = header_vp(p);
            match e {
                Error::Invalid(Reason::Parameter) => {
                    &&& !dirty_wf(page)
                    &&& refreshed(pre, lin, v)
                    &&& lin.is_child(v.partition)
                    &&& post == lin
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
    ensures
        forall|i: Inputs|
            i.page == p && i.registers == page && call_code(i.rcx) == value(SET_VP_REGISTERS)
                ==> simple_ran(
                lin,
                if e == Error::Invalid(Reason::VpState) || e == Error::Invalid(
                    Reason::RegisterValue,
                ) || e == Error::Invalid(Reason::Parameter) {
                    lin
                } else {
                    post
                },
                #[trigger] decode_vp(lin, i),
                status(e),
                Output::None,
            ),
{
    let v = header_vp(p);
    let regs = written(lin.vp(v), p, le_u32(p, 12) as nat);
    let low = if has_run_page(lin, v) {
        decode::vp::taken(page, lin.vp(v))
    } else {
        Map::empty()
    };
    let call = Call::SetVpState {
        vp: v,
        regs: merged(lin.vp(v), low, regs),
        activity: if regs.contains_key(INTERNAL_ACTIVITY_STATE as nat) {
            Activity::Active
        } else {
            lin.vp(v).activity
        },
    };
    if e == Error::Invalid(Reason::VpState) {
        assert(lin.has_vp(v) && dirty_wf(page));
        vp_proofs::lemma_ran(lin, lin, call, Err(e));
    } else if e == Error::Invalid(Reason::Parameter) {
        assert(lin.has_vp(v));
    } else {
        vp_proofs::lemma_ran(pre, post, call, Err(e));
    }
}

/// The `pairs` that `set_registers_pairs` read from input page `p` in `pre` for a VP of a stage B
/// partition, the first ones of `all`, which name the VP's registers there, are what the table's
/// `set_apic_registers` takes (`apic_lists`), each names one of a stage B VP's registers
/// (`stage_b_name`), and they give the page's `RegisterAssoc`s.
pub(super) proof fn lemma_apic_set_lists<V: Vps>(pre: State, p: Seq<u8>, all: Seq<(u32, u128)>)
    requires
        apic_partition(pre, header_vp(p)),
        forall|n: nat| known_register(n) ==> #[trigger] V::known(n),
        le_u32(p, 12) <= all.len(),
        forall|j: int| 0 <= j < le_u32(p, 12) ==> #[trigger] all[j] == assoc_at(p, j),
        forall|j: int|
            0 <= j < le_u32(p, 12) ==> vp_register(
                pre,
                header_vp(p),
                #[trigger] le_u32(p, 16 + 32 * j) as nat,
            ),
    ensures
        ({
            let pairs = all.take(le_u32(p, 12) as int);
            &&& tsc_register() == TSC as nat
            &&& tsc_offset_property() == TSC_OFFSET as nat
            &&& apic_lists::<V>(pairs)
            &&& forall|n: nat| dirty_name(n) ==> #[trigger] V::known(n)
            &&& pairs.len() == le_u32(p, 12)
            &&& forall|j: int| 0 <= j < pairs.len() ==> #[trigger] pairs[j] == assoc_at(p, j)
            &&& forall|j: int| 0 <= j < pairs.len() ==> stage_b_name(#[trigger] pairs[j].0 as nat)
            &&& regs_of(pairs) == assocs(p, pairs.len())
        }),
{
    let pairs = all.take(le_u32(p, 12) as int);
    reveal(tsc_register);
    reveal(tsc_offset_property);
    vp_proofs::lemma_assocs(p, all, le_u32(p, 12) as nat);
    assert forall|k: int| 0 <= k < pairs.len() implies stage_b_name(#[trigger] pairs[k].0 as nat)
        && (V::known(pairs[k].0 as nat) || page_registers().contains(pairs[k].0 as nat)
        || pairs[k].0 == register_name::APIC_BASE.0 || pairs[k].0
        == register_name::INITIAL_APIC_ID.0) by {
        assert(pairs[k] == assoc_at(p, k));
    }
    assert forall|n: nat| dirty_name(n) implies #[trigger] V::known(n) by {
        assert(known_register(n));
    }
    assert(V::known(INTERRUPT_STATE as nat)) by {
        assert(known_register(INTERRUPT_STATE as nat));
    }
}

/// SET_VP_REGISTERS from input page `p`, whose `RegisterAssoc`s passed `set_registers_pairs`'
/// checks in `pre`, for a VP of a stage B partition, decodes as `apic_set_call` says in `lin`,
/// `pre` once other CPUs than `me` ran.
pub(super) proof fn lemma_apic_set_decode(pre: State, lin: State, me: CpuId, p: Seq<u8>)
    requires
        apic_partition(pre, header_vp(p)),
        runs_settle(pre, lin, me),
        le_u32(p, 12) <= SET_REGISTERS_MAX,
        forall|j: int| 0 <= j < le_u32(p, 12) ==> #[trigger] assoc_reserved_zero(p, 16 + 32 * j),
        forall|j: int|
            0 <= j < le_u32(p, 12) ==> vp_register(
                pre,
                header_vp(p),
                #[trigger] le_u32(p, 16 + 32 * j) as nat,
            ),
    ensures
        forall|i: Inputs|
            i.page == p && call_code(i.rcx) == value(SET_VP_REGISTERS) ==> #[trigger] decode_vp(
                lin,
                i,
            ) == apic_set_call(lin, i),
{
    let v = header_vp(p);
    assert(vps_run(pre.partitions[v.partition], lin.partitions[v.partition]));
    vp_proofs::lemma_vp_registers_settle(pre, lin, v, me);
    assert forall|i: Inputs|
        i.page == p && call_code(i.rcx) == value(SET_VP_REGISTERS) implies #[trigger] decode_vp(
        lin,
        i,
    ) == apic_set_call(lin, i) by {
        vp_proofs::lemma_apic_set_known(lin, i);
    }
}

/// The first `n` `RegisterAssoc`s after a 16-byte header of page `p` set the register that entry
/// `k` names (`assocs`).
proof fn lemma_assocs_named(p: Seq<u8>, n: nat, k: int)
    requires
        0 <= k < n,
    ensures
        assocs(p, n).contains_key(le_u32(p, 16 + 32 * k) as nat),
    decreases n,
{
    if k < n - 1 {
        lemma_assocs_named(p, (n - 1) as nat, k);
    }
}

/// Stage B SET_VP_REGISTERS from input page `p`, whose `pairs`, its `RegisterAssoc`s, give no
/// `InitialApicId` if the child of its VP is finalized in `pre`, doesn't fail for a finalized
/// child in `lin`, `pre` once the call refreshed the VP, which keeps the child's phase.
proof fn lemma_initial_allowed(pre: State, lin: State, p: Seq<u8>, pairs: Seq<(u32, u128)>)
    requires
        pre.is_child(header_vp(p).partition),
        refreshed(pre, lin, header_vp(p)),
        pairs.len() == le_u32(p, 12),
        regs_of(pairs) == assocs(p, pairs.len()),
        pre.partitions[header_vp(p).partition].phase is Finalized ==> !regs_of(pairs).contains_key(
            register_name::INITIAL_APIC_ID.0 as nat,
        ),
    ensures
        !(names_initial_id(p, pairs.len()) && !in_setup(lin, header_vp(p).partition)),
{
    let v = header_vp(p);
    if names_initial_id(p, pairs.len()) && !in_setup(lin, v.partition) {
        let k = choose|k: int|
            0 <= k < pairs.len() && #[trigger] le_u32(p, 16 + 32 * k)
                == register_name::INITIAL_APIC_ID.0;
        lemma_assocs_named(p, pairs.len(), k);
        assert(lin.partitions[v.partition].phase == pre.partitions[v.partition].phase);
    }
}

/// Registers `first` to `first + n - 1` are the ones that `page_regs` gives.
proof fn lemma_page_regs_names(p: Seq<u8>, first: RegId, n: nat, off: int, width: int)
    ensures
        forall|k: RegId| #[trigger]
            page_regs(p, first, n, off, width).contains_key(k) ==> first <= k < first + n,
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_page_regs_names(p, first, m, off, width);
        assert(page_regs(p, first, n, off, width).dom() =~= page_regs(
            p,
            first,
            m,
            off,
            width,
        ).dom().insert(first + m));
    }
}

/// The registers that a call takes from register page `p` for VP `vp` (`decode::vp::taken`), the
/// page's fields and the interrupt state that a dirty RIP takes, are none that stage B's decoding
/// folds (`abi::apic::folded_name`).
proof fn lemma_page_unfolded(p: Seq<u8>, vp: Vp)
    ensures
        forall|n: RegId| #[trigger] decode::vp::taken(p, vp).contains_key(n) ==> !folded_name(n),
{
    lemma_page_regs_names(p, reg(register_name::RAX), 16, 8, 8);
    lemma_page_regs_names(p, reg(register_name::RIP), 1, 136, 8);
    lemma_page_regs_names(p, reg(register_name::RFLAGS), 1, 144, 8);
    lemma_page_regs_names(p, xmm(0), 6, 160, 16);
    lemma_page_regs_names(p, reg(register_name::ES), 6, 256, 16);
}

/// A stage B call that keeps a value of `low`, what it takes from the register page, that VP `vp`
/// can't hold, of a name that the decoding doesn't fold, fails its validity's check of the
/// values (`abi::apic::checked`), whatever else it writes (`high`).
proof fn lemma_low_refused(vp: Vp, low: Regs, high: Regs)
    requires
        !values_valid(vp, low),
        forall|n: RegId| #[trigger] low.contains_key(n) ==> !folded_name(n),
    ensures
        !values_valid(vp, checked(true, merged(vp, low, high))),
{
    reveal(values_valid);
    let n = choose|n: RegId| #[trigger] low.contains_key(n) && !abi_value_valid(vp, n, low[n]);
    let m = merged(vp, low, high);
    assert(invalid_in(vp, low).contains(n));
    assert(m.contains_key(n) && m[n] == low[n]);
    assert(checked(true, m).contains_key(n) && checked(true, m)[n] == low[n]);
}

/// A stage B call whose fold failed writes `apic::INVALID`, which no VP can hold, so it fails its
/// validity's check of the values, whatever it takes from the register page (`low`).
proof fn lemma_invalid_refused(vp: Vp, low: Regs)
    ensures
        !values_valid(vp, checked(true, merged(vp, low, map![apic::INVALID => 0]))),
{
    reveal(values_valid);
    reveal(register_value_valid);
    let high = map![apic::INVALID => 0];
    let m = merged(vp, low, high);
    let id = apic::INVALID;
    assert(!abi_value_valid(vp, id, 0));
    if invalid_in(vp, low).contains(id) {
        assert(m.contains_key(id) && !abi_value_valid(vp, id, m[id]));
    } else {
        assert(high.remove_keys(invalid_in(vp, low)).contains_key(id));
        assert(m.contains_key(id) && m[id] == 0);
    }
    assert(checked(true, m).contains_key(id));
}

/// Stage B SET_VP_REGISTERS from input page `p`, which set registers of VP `header_vp(p)` as the
/// table's call does when it succeeds (`Partitions::set_apic_registers`' `Ok` arm), in `lin`,
/// `pre` once the call refreshed the VP, from `pairs`, the page's `RegisterAssoc`s, and register
/// page `page`, ending in `post` with output `out`, ran as hv-spec decodes it there: the APIC
/// side's fold and the record's registers are hv-spec's fold (`ports::fold::lemma_folded`).
pub(super) proof fn lemma_apic_set_ok<V: Vps>(
    pre: State,
    lin: State,
    post: State,
    out: Output,
    p: Seq<u8>,
    pairs: Seq<(u32, u128)>,
    page: Seq<u8>,
)
    requires
        forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
        forall|vp: Vp, regs: Regs| #[trigger]
            values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        forall|i: Inputs|
            i.page == p && call_code(i.rcx) == value(SET_VP_REGISTERS) ==> #[trigger] decode_vp(
                lin,
                i,
            ) == apic_set_call(lin, i),
        pre.is_child(header_vp(p).partition),
        pairs.len() == le_u32(p, 12),
        forall|j: int| 0 <= j < pairs.len() ==> #[trigger] pairs[j] == assoc_at(p, j),
        forall|j: int| 0 <= j < pairs.len() ==> stage_b_name(#[trigger] pairs[j].0 as nat),
        regs_of(pairs) == assocs(p, pairs.len()),
        ({
            let v = header_vp(p);
            let call = apic_registers::<V>(lin, v, pairs, dirty(page));
            &&& dirty_wf(page)
            &&& refreshed(pre, lin, v)
            &&& apic_checks::<V>(lin, v, pairs, dirty(page))
            &&& valid(lin, call)
            &&& output(lin, call, out)
            &&& post == set_state(lin, v, call->regs, call->activity, out->value)
            &&& pre.partitions[v.partition].phase is Finalized ==> !regs_of(pairs).contains_key(
                register_name::INITIAL_APIC_ID.0 as nat,
            )
        }),
    ensures
        forall|i: Inputs|
            i.page == p && i.registers == page && call_code(i.rcx) == value(SET_VP_REGISTERS)
                ==> simple_ran(lin, post, #[trigger] decode_vp(lin, i), code::SUCCESS, out),
{
    let v = header_vp(p);
    let vp = lin.vp(v);
    let low = decode::vp::taken(page, vp);
    lemma_folded(vp, p, pairs, pairs.len());
    let (w, act) = apic_fold(vp, pairs, pairs.len())->Some_0;
    decode::vp::lemma_merged(vp, low, w.union_prefer_right(record_regs(pairs, pairs.len())));
    lemma_initial_allowed(pre, lin, p, pairs);
    assert(low == taken::<V>(dirty(page), vp));
    lemma_pool_moves_refl(post);
}

/// Stage B SET_VP_REGISTERS from input page `p` whose table call refused a value
/// (`Reason::RegisterValue`), as that call says (`Partitions::set_apic_registers`' arm for it), in
/// `lin`, `pre` once the call refreshed the VP, from `pairs`, the page's `RegisterAssoc`s, and
/// register page `page`, ran as hv-spec decodes it there: it changes nothing. The decoded call's
/// checked values hold what the table's checks refused: `apic::INVALID` once the fold fails, or a
/// field of the register page that the VP can't hold.
pub(super) proof fn lemma_apic_set_refused<V: Vps>(
    pre: State,
    lin: State,
    p: Seq<u8>,
    pairs: Seq<(u32, u128)>,
    page: Seq<u8>,
)
    requires
        forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
        forall|vp: Vp, regs: Regs| #[trigger]
            values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        forall|i: Inputs|
            i.page == p && call_code(i.rcx) == value(SET_VP_REGISTERS) ==> #[trigger] decode_vp(
                lin,
                i,
            ) == apic_set_call(lin, i),
        pre.is_child(header_vp(p).partition),
        pre.partitions[header_vp(p).partition].apic,
        pairs.len() == le_u32(p, 12),
        forall|j: int| 0 <= j < pairs.len() ==> #[trigger] pairs[j] == assoc_at(p, j),
        forall|j: int| 0 <= j < pairs.len() ==> stage_b_name(#[trigger] pairs[j].0 as nat),
        regs_of(pairs) == assocs(p, pairs.len()),
        ({
            let v = header_vp(p);
            let call = apic_registers::<V>(lin, v, pairs, dirty(page));
            &&& dirty_wf(page)
            &&& refreshed(pre, lin, v)
            &&& !(apic_checks::<V>(lin, v, pairs, dirty(page)) && values_valid(
                lin.vp(v),
                checked(true, call->regs),
            ) && page_regs_valid(lin.partitions[v.partition], call->regs))
            &&& lin.vp(v).run is Idle
            &&& pre.partitions[v.partition].phase is Finalized ==> !regs_of(pairs).contains_key(
                register_name::INITIAL_APIC_ID.0 as nat,
            )
        }),
    ensures
        forall|i: Inputs|
            i.page == p && i.registers == page && call_code(i.rcx) == value(SET_VP_REGISTERS)
                ==> simple_ran(
                lin,
                lin,
                #[trigger] decode_vp(lin, i),
                status(Error::Invalid(Reason::RegisterValue)),
                Output::None,
            ),
{
    let v = header_vp(p);
    let vp = lin.vp(v);
    let low = decode::vp::taken(page, vp);
    let call = match folded(vp, p, pairs.len()) {
        Some((w, activity)) => Call::SetVpState { vp: v, regs: merged(vp, low, w), activity },
        None => Call::SetVpState {
            vp: v,
            regs: merged(vp, low, map![apic::INVALID => 0]),
            activity: vp.activity,
        },
    };
    lemma_folded(vp, p, pairs, pairs.len());
    lemma_initial_allowed(pre, lin, p, pairs);
    assert(low == taken::<V>(dirty(page), vp));
    assert(lin.has_vp(v) && lin.partitions[v.partition].apic);
    match folded(vp, p, pairs.len()) {
        Some((w, _)) => {
            decode::vp::lemma_merged(vp, low, w);
            if !values_valid(vp, low) {
                lemma_page_unfolded(page, vp);
                lemma_low_refused(vp, low, w);
            }
        },
        None => lemma_invalid_refused(vp, low),
    }
    vp_proofs::lemma_ran(lin, lin, call, Err(Error::Invalid(Reason::RegisterValue)));
}

/// Stage B SET_VP_REGISTERS from input page `p` whose table call failed with `e`, other than
/// `Reason::RegisterValue`, as that call says (`Partitions::set_apic_registers`' other `Err`
/// arms), in `lin`, from `pre`, on CPU `me`, with `pairs`, the page's `RegisterAssoc`s, and
/// register page `page`, ending in `post`, ran as hv-spec decodes it there: a malformed register
/// page, and a pair that names `InitialApicId` once the child is finalized, fail the decoding, a
/// VP that a dispatch runs fails in `lin`, and a VP that doesn't exist fails in `pre`.
pub(super) proof fn lemma_apic_set_failed(
    pre: State,
    lin: State,
    post: State,
    me: CpuId,
    e: Error,
    p: Seq<u8>,
    pairs: Seq<(u32, u128)>,
    page: Seq<u8>,
)
    requires
        forall|i: Inputs|
            i.page == p && call_code(i.rcx) == value(SET_VP_REGISTERS) ==> #[trigger] decode_vp(
                lin,
                i,
            ) == apic_set_call(lin, i),
        pre.is_child(header_vp(p).partition),
        pairs.len() == le_u32(p, 12),
        forall|j: int| 0 <= j < pairs.len() ==> #[trigger] pairs[j] == assoc_at(p, j),
        ({
            let v = header_vp(p);
            match e {
                Error::Invalid(Reason::Parameter) => {
                    &&& !dirty_wf(page)
                    &&& refreshed(pre, lin, v)
                    &&& lin.is_child(v.partition)
                    &&& post == lin
                },
                Error::Invalid(Reason::State) => {
                    &&& dirty_wf(page)
                    &&& refreshed(pre, lin, v)
                    &&& lin.is_child(v.partition)
                    &&& lin.partitions[v.partition].phase is Finalized
                    &&& lin.vp(v).run is Idle
                    &&& exists|k: int|
                        0 <= k < pairs.len() && #[trigger] pairs[k].0
                            == register_name::INITIAL_APIC_ID.0
                    &&& post == lin
                },
                _ => {
                    &&& post == pre
                    &&& dirty_wf(page)
                    &&& match e {
                        Error::Invalid(Reason::VpIndex) => lin == pre && !pre.has_vp(v),
                        Error::Invalid(Reason::VpState) => hold_failed(pre, lin, v, me),
                        _ => false,
                    }
                },
            }
        }),
    ensures
        forall|i: Inputs|
            i.page == p && i.registers == page && call_code(i.rcx) == value(SET_VP_REGISTERS)
                ==> simple_ran(lin, lin, #[trigger] decode_vp(lin, i), status(e), Output::None),
{
    let v = header_vp(p);
    let vp = lin.vp(v);
    let low = if has_run_page(lin, v) {
        decode::vp::taken(page, vp)
    } else {
        Map::empty()
    };
    let call = match folded(vp, p, pairs.len()) {
        Some((w, activity)) => Call::SetVpState { vp: v, regs: merged(vp, low, w), activity },
        None => Call::SetVpState {
            vp: v,
            regs: merged(vp, low, map![apic::INVALID => 0]),
            activity: vp.activity,
        },
    };
    if e == Error::Invalid(Reason::State) {
        let k = choose|k: int|
            0 <= k < pairs.len() && #[trigger] pairs[k].0 == register_name::INITIAL_APIC_ID.0;
        assert(pairs[k] == assoc_at(p, k));
        assert(lin.has_vp(v));
    } else if e == Error::Invalid(Reason::VpState) {
        assert(lin.has_vp(v) && dirty_wf(page));
        vp_proofs::lemma_ran(lin, lin, call, Err(e));
    } else if e == Error::Invalid(Reason::Parameter) {
        assert(lin.has_vp(v));
    } else {
        vp_proofs::lemma_ran(pre, post, call, Err(e));
    }
}

} // verus!
