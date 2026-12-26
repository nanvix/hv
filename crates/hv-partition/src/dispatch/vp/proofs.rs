// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::event::call_code::{ASSERT_INTERRUPT, ASSERT_VIRTUAL_INTERRUPT, TRANSLATE_GVA};
use hv_abi_verus::event::translate_flags;
use hv_abi_verus::hypercall::status::{INVALID_PARTITION_STATE, UNKNOWN_REGISTER_NAME};
use hv_abi_verus::hypercall::{PAGE_SIZE, Status};
use hv_abi_verus::policy::call_code::{
    GET_SUPPORTED_CPUID, SET_HYPERCALL_POLICY, SET_MSR_POLICY, SET_VP_CPUID,
};
use hv_abi_verus::register::register_name;
use hv_abi_verus::run_page::register_page::DIRTY_RESERVED;
use hv_abi_verus::vp::call_code::{
    CREATE_VP, DELETE_VP, DISPATCH_VP, GET_VP_REGISTERS, GET_VP_STATE, SET_VP_REGISTERS,
    SET_VP_STATE,
};
use hv_abi_verus::vp::{GET_REGISTERS_MAX, SET_REGISTERS_MAX};
use hv_hypercall::call::spec::{simple_ran, simple_wrote};
use hv_hypercall::handler::VpCallResult;
use hv_hypercall::handler::spec::{vp_scanned, vp_single};
use hv_hypercall::page::proofs::{lemma_le_bytes, lemma_le_bytes_mod};
use hv_hypercall::page::spec::le_bytes as page_le_bytes;
use hv_hypercall::vmcall::VmcallRegs;
use hv_spec::abi::code;
use hv_spec::abi::decode::event::decode as decode_event;
use hv_spec::abi::decode::policy::decode as decode_policy;
use hv_spec::abi::decode::policy::{
    cpuid_entries, cpuid_entry_wf, cpuid_key, msr_ranges, tlfs_codes,
};
use hv_spec::abi::decode::vp::{
    apic_partition, assoc_reserved_zero, assocs, decode as decode_vp, dirty, dirty_wf, entry_valid,
    folded, has_run_page, known_register, merged, names as decode_names, names_initial_id,
    page_regs, vp_dirty, vp_register, vp_taken, written as decode_written, xmm,
};
use hv_spec::abi::decode::{
    Inputs, decode as abi_decode, form, generic_failure, header_vp, invalid, le_u16, le_u32,
    le_u64, malformed, simple, value,
};
use hv_spec::abi::encode::proofs::lemma_le_bytes_len;
use hv_spec::abi::encode::{cpuid_results, le_bytes};
use hv_spec::abi::encode::{reg_bytes, register_values};
use hv_spec::abi::explain::in_use;
use hv_spec::abi::{U64_RANGE, apic, reg, reg_value, value_valid as abi_value_valid};
use hv_spec::env::proofs::lemma_pool_moves_refl;
use hv_spec::env::vps_run;
use hv_spec::exit::keeps_page;
use hv_spec::exit::time::keeps_tsc_page;
use hv_spec::hypercall::partition::in_setup;
use hv_spec::hypercall::vp::{
    cpuid_allowed_in, idle_child_vp, max_vps, page_regs_valid, pkru_saved, tsc_register,
    values_valid,
};
use hv_spec::hypercall::{Call, Hypercall, Output, effect, needs_memory, output, valid};
use hv_spec::invariant::inv;
use hv_spec::prim::Regs;
use hv_spec::prim::{CpuId, Frame, RegId, VpRef};
use hv_spec::state::{Activity, CpuidKey, State, Vp};
use hv_spec::system::lock::{runs_lag, runs_settle};
use vstd::arithmetic::div_mod::lemma_div_denominator;
use vstd::arithmetic::power::{lemma_pow_positive, pow};
use vstd::prelude::*;

use super::super::proofs::{lemma_fails, lemma_pool_moves};
use super::super::spec::{assoc_at, entry_at, range_at, refused, result_bytes, result_status};
use super::super::spec::{vp_checked, vp_ran};
use super::Translated;
use super::interrupt::spec::{asserted, asserted_ran};
use super::registers::Ran;
use super::state::{StateRan, got, set_ran};
use crate::partition::spec::{code_set, pool_moves, root_ram};
use crate::partition::vp::spec::in_use as vp_in_use;
use crate::partition::vp::spec::{
    hold_failed, names_of, page_named, pairs_valid, refreshed, regs_of, set_registers, taken,
    valid_all,
};
use crate::partition::{Error, Reason};
use crate::ports::Vps;
use crate::ports::spec::{cpuid_of, msr_set, stage_name};
use crate::ports::vps::{CpuidEntry, INTERNAL_ACTIVITY_STATE, MAX_VPS};

verus! {

/// hv-spec's most VPs that a child can have are the table's.
pub(super) proof fn lemma_max_vps()
    ensures
        max_vps() == MAX_VPS as nat,
{
    reveal(max_vps);
}

/// A call without an output that the table ran from `pre` to `post` with result `r`, as the
/// table's calls ensure, ran as hv-spec says, with `r`'s status.
pub(super) proof fn lemma_ran(pre: State, post: State, call: Call, r: Result<(), Error>)
    requires
        !(call is DispatchVp),
        match r {
            Ok(()) => {
                &&& valid(pre, call)
                &&& output(pre, call, Output::None)
                &&& pool_moves(effect(pre, 0, call, Output::None, 0), post)
            },
            Err(e) => post == pre && match e {
                Error::Invalid(reason) => !valid(pre, call) && refused(pre, call, reason),
                Error::InsufficientMemory => valid(pre, call) && needs_memory(call),
            },
        },
    ensures
        simple_ran(pre, post, Hypercall::Simple { call }, result_status(r), Output::None),
{
    match r {
        Ok(()) => lemma_pool_moves(effect(pre, 0, call, Output::None, 0), post),
        Err(e) => {
            lemma_fails(pre, call, e);
            lemma_pool_moves_refl(pre);
        },
    }
}

/// CreateVp's refusals, as the table reports them, are `refused`'s.
pub(super) proof fn lemma_create_refused(
    s: State,
    v: VpRef,
    pages: Set<Frame>,
    r: Result<(), Error>,
)
    requires
        r matches Err(Error::Invalid(reason)) ==> match reason {
            Reason::Partition => !s.is_child(v.partition),
            Reason::State => s.is_child(v.partition)
                && s.partitions[v.partition].phase is Finalized,
            Reason::VpIndex => v.index >= max_vps(),
            Reason::InUse => (s.is_child(v.partition) && s.has_vp(v)) || exists|f: Frame|
             #[trigger]
                pages.contains(f) && vp_in_use(s, f),
            Reason::Access => exists|f: Frame| #[trigger] pages.contains(f) && !root_ram(s, f),
            _ => false,
        },
    ensures
        r matches Err(Error::Invalid(reason)) ==> refused(
            s,
            Call::CreateVp { vp: v, run_page: pages },
            reason,
        ),
{
    if let Err(Error::Invalid(reason)) = r {
        let call = Call::CreateVp { vp: v, run_page: pages };
        match reason {
            Reason::InUse => {
                if !(s.is_child(v.partition) && s.has_vp(v)) {
                    let f = choose|f: Frame| #[trigger] pages.contains(f) && vp_in_use(s, f);
                    assert(call->run_page.contains(f) && in_use(s, f));
                }
                assert(refused(s, call, reason));
            },
            Reason::Access => {
                let f = choose|f: Frame| #[trigger] pages.contains(f) && !root_ram(s, f);
                assert(call->run_page.contains(f) && !root_ram(s, f));
                assert(refused(s, call, reason));
            },
            Reason::Partition => assert(refused(s, call, reason)),
            Reason::State => assert(refused(s, call, reason)),
            Reason::VpIndex => assert(refused(s, call, reason)),
            _ => {},
        }
    }
}

/// SetVpCpuid's refusals, as the table reports them, are `refused`'s.
pub(super) proof fn lemma_cpuid_refused(
    s: State,
    v: VpRef,
    table: Map<CpuidKey, (nat, nat, nat, nat)>,
    r: Result<(), Error>,
)
    requires
        r matches Err(Error::Invalid(reason)) ==> match reason {
            Reason::Partition => !s.is_child(v.partition),
            Reason::State => s.is_child(v.partition)
                && s.partitions[v.partition].phase is Finalized,
            Reason::VpIndex => in_setup(s, v.partition) && !s.has_vp(v),
            Reason::Cpuid => s.is_child(v.partition) && exists|key: CpuidKey| #[trigger]
                table.contains_key(key) && !cpuid_allowed_in(
                    s.partitions[v.partition].apic,
                    key,
                    table[key],
                ) && key.leaf != 0xd,
            Reason::CpuidXsave => (s.is_child(v.partition) && exists|key: CpuidKey| #[trigger]
                table.contains_key(key) && !cpuid_allowed_in(
                    s.partitions[v.partition].apic,
                    key,
                    table[key],
                ) && key.leaf == 0xd) || (s.has_vp(v) && !pkru_saved(
                s.vp(v).cpuid.union_prefer_right(table),
            )),
            _ => false,
        },
    ensures
        r matches Err(Error::Invalid(reason)) ==> refused(
            s,
            Call::SetVpCpuid { vp: v, entries: table },
            reason,
        ),
{
    if let Err(Error::Invalid(reason)) = r {
        let call = Call::SetVpCpuid { vp: v, entries: table };
        let apic = s.partitions[v.partition].apic;
        assert(call->entries == table);
        if (reason is Cpuid || reason is CpuidXsave) && exists|key: CpuidKey| #[trigger]
            table.contains_key(key) && !cpuid_allowed_in(apic, key, table[key]) && (key.leaf == 0xd
                <==> reason is CpuidXsave) {
            let key = choose|key: CpuidKey| #[trigger]
                table.contains_key(key) && !cpuid_allowed_in(apic, key, table[key]) && (key.leaf
                    == 0xd <==> reason is CpuidXsave);
            assert(call->entries.contains_key(key));
        }
        assert(refused(s, call, reason));
    }
}

/// The checks of a TRANSLATE_GVA that sets no reserved flag are its four defined flags.
pub(super) proof fn lemma_translate_flags(flags: u64)
    requires
        flags & translate_flags::RESERVED == 0,
    ensures
        flags < 16,
{
    assert(translate_flags::RESERVED == !15u64) by (compute_only);
    assert(flags < 16) by (bit_vector)
        requires
            flags & !15u64 == 0,
    ;
}

/// TRANSLATE_GVA's output page, `blank` before it, holds hv-spec's encoding of the translation
/// once the call writes the walk's result at 0 (`first`), a zero reserved field at 4 (`second`),
/// and the guest-physical page at 8 (`third`).
pub(super) proof fn lemma_translation_bytes(
    result: u32,
    page: u64,
    blank: Seq<u8>,
    first: Seq<u8>,
    second: Seq<u8>,
    third: Seq<u8>,
)
    requires
        blank.len() == PAGE_SIZE,
        first == blank.take(0) + le_bytes(result as nat, 4) + blank.skip(4),
        second == first.take(4) + le_bytes(0, 4) + first.skip(8),
        third == second.take(8) + page_le_bytes(page) + second.skip(16),
    ensures
        third.take(16) == le_bytes(result as nat, 4) + le_bytes(0, 4) + le_bytes(page as nat, 8),
{
    lemma_le_bytes_len(result as nat, 4);
    lemma_le_bytes_len(0, 4);
    lemma_le_bytes(page);
    assert(first.take(4) =~= le_bytes(result as nat, 4));
    assert(second.take(8) =~= le_bytes(result as nat, 4) + le_bytes(0, 4));
    assert(third.take(16) =~= le_bytes(result as nat, 4) + le_bytes(0, 4) + le_bytes(
        page as nat,
        8,
    ));
}

/// TRANSLATE_GVA from input page `p` that sets its reserved field or a reserved flag doesn't
/// decode in `s`: it fails there with INVALID_PARAMETER, changes nothing, and writes nothing into
/// output buffer `out_page`.
pub(super) proof fn lemma_translate_malformed(s: State, p: Seq<u8>, out_page: Seq<u8>)
    requires
        le_u32(p, 12) != 0 || le_u64(p, 16) & translate_flags::RESERVED != 0,
    ensures
        forall|i: Inputs|
            i.page == p && code(i.rcx) == value(TRANSLATE_GVA) ==> {
                &&& simple_ran(
                    s,
                    s,
                    #[trigger] decode_event(s, i),
                    hv_abi_verus::hypercall::status::INVALID_PARAMETER,
                    Output::None,
                )
                &&& simple_wrote(
                    s,
                    i,
                    decode_event(s, i),
                    hv_abi_verus::hypercall::status::INVALID_PARAMETER,
                    Output::None,
                    out_page,
                    0,
                )
            },
{
}

/// TRANSLATE_GVA from input page `p`, with no reserved field or flag set, which the table's
/// `translate_gva` ran as it does when it succeeds (its `Ok` arm), in `lin`, with register page
/// `page` and the child's memory as the walk read it, `memory`, giving the walk's `result` and
/// guest-physical page `gpa`, and which then wrote the translation into output buffer `out_page`,
/// ran as hv-spec decodes it there.
pub(super) proof fn lemma_translated(
    lin: State,
    p: Seq<u8>,
    page: Seq<u8>,
    memory: Map<nat, nat>,
    result: u32,
    gpa: u64,
    out_page: Seq<u8>,
)
    requires
        le_u32(p, 12) == 0,
        le_u64(p, 16) & translate_flags::RESERVED == 0,
        dirty_wf(page),
        ({
            let call = Call::TranslateGva {
                vp: header_vp(p),
                gva: le_u64(p, 24) as nat,
                flags: le_u64(p, 16) as nat,
                dirty: dirty(page),
                memory,
            };
            &&& valid(lin, call)
            &&& output(lin, call, Output::Translation { result: result as nat, page: gpa as nat })
        }),
        out_page.len() >= 16,
        out_page.take(16) == le_bytes(result as nat, 4) + le_bytes(0, 4) + le_bytes(gpa as nat, 8),
    ensures
        forall|i: Inputs|
            i.page == p && i.registers == page && i.guest == memory && code(i.rcx) == value(
                TRANSLATE_GVA,
            ) ==> {
                &&& simple_ran(
                    lin,
                    lin,
                    #[trigger] decode_event(lin, i),
                    hv_abi_verus::hypercall::status::SUCCESS,
                    Output::Translation { result: result as nat, page: gpa as nat },
                )
                &&& simple_wrote(
                    lin,
                    i,
                    decode_event(lin, i),
                    hv_abi_verus::hypercall::status::SUCCESS,
                    Output::Translation { result: result as nat, page: gpa as nat },
                    out_page,
                    16,
                )
            },
{
    lemma_pool_moves_refl(lin);
    assert(lin.has_vp(header_vp(p)));
}

/// TRANSLATE_GVA from input page `p`, with no reserved field or flag set, whose table call failed
/// with `e`, as the table's `translate_gva` says (its `Err` arms), in `lin`, from `pre`, on CPU
/// `me`, with register page `page` and the child's memory as the walk read it, `memory`, ending in
/// `post`, ran as hv-spec decodes it there, and it wrote nothing into output buffer `out_page`: a
/// VP that a dispatch runs fails in `lin`, a malformed register page fails the decoding, and a
/// partition or VP that doesn't exist fails in `pre`.
pub(super) proof fn lemma_translate_failed(
    pre: State,
    lin: State,
    post: State,
    me: CpuId,
    e: Error,
    p: Seq<u8>,
    page: Seq<u8>,
    memory: Map<nat, nat>,
    out_page: Seq<u8>,
)
    requires
        le_u32(p, 12) == 0,
        le_u64(p, 16) & translate_flags::RESERVED == 0,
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
            i.page == p && i.registers == page && i.guest == memory && code(i.rcx) == value(
                TRANSLATE_GVA,
            ) ==> {
                &&& simple_ran(
                    lin,
                    if e == Error::Invalid(Reason::VpState) {
                        lin
                    } else {
                        post
                    },
                    #[trigger] decode_event(lin, i),
                    crate::dispatch::spec::status(e),
                    Output::None,
                )
                &&& simple_wrote(
                    lin,
                    i,
                    decode_event(lin, i),
                    crate::dispatch::spec::status(e),
                    Output::None,
                    out_page,
                    0,
                )
            },
{
    let v = header_vp(p);
    let call = Call::TranslateGva {
        vp: v,
        gva: le_u64(p, 24) as nat,
        flags: le_u64(p, 16) as nat,
        dirty: if has_run_page(lin, v) {
            dirty(page)
        } else {
            Map::empty()
        },
        memory,
    };
    if e == Error::Invalid(Reason::VpState) {
        assert(lin.has_vp(v) && dirty_wf(page));
        lemma_ran(lin, lin, call, Err(e));
    } else if e == Error::Invalid(Reason::Parameter) {
        assert(lin.has_vp(v));
    } else {
        lemma_ran(pre, post, call, Err(e));
    }
}

/// The MSRs of the first `n` ranges of `ranges`, which are the first `n` ranges of policy input
/// page `p`, are the MSRs of the page's first `n` ranges.
pub(super) proof fn lemma_msr_ranges(p: Seq<u8>, ranges: Seq<(u32, u32)>, n: nat)
    requires
        n <= ranges.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] ranges[j] == range_at(p, j),
    ensures
        msr_set(ranges.take(n as int)) == msr_ranges(p, n),
    decreases n,
{
    if n > 0 {
        lemma_msr_ranges(p, ranges, (n - 1) as nat);
        assert(ranges.take(n as int).drop_last() =~= ranges.take(n - 1));
    }
}

/// The first `n` codes of `codes`, which are the first `n` codes of policy input page `p`, are the
/// page's first `n` TLFS call codes.
pub(super) proof fn lemma_tlfs_codes(p: Seq<u8>, codes: Seq<u16>, n: nat)
    requires
        n <= codes.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] codes[j] == le_u16(p, 16 + 2 * j),
    ensures
        code_set(codes.take(n as int)) == tlfs_codes(p, n),
    decreases n,
{
    if n > 0 {
        lemma_tlfs_codes(p, codes, (n - 1) as nat);
        assert(codes.take(n as int).drop_last() =~= codes.take(n - 1));
        assert(codes.take(n as int).last() == codes[n - 1]);
    }
}

/// The CPUID table of the first `n` entries of `entries`, which are the first `n` entries of
/// SET_VP_CPUID input page `p`, is the one that the page's first `n` entries give.
pub(super) proof fn lemma_cpuid_entries(p: Seq<u8>, entries: Seq<CpuidEntry>, n: nat)
    requires
        n <= entries.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] entries[j]@ == entry_at(p, j),
    ensures
        cpuid_of(entries.take(n as int)) == cpuid_entries(p, n),
    decreases n,
{
    if n > 0 {
        lemma_cpuid_entries(p, entries, (n - 1) as nat);
        assert(entries.take(n as int).drop_last() =~= entries.take(n - 1));
    }
}

/// GET_SUPPORTED_CPUID's results take 16 bytes each.
pub(super) proof fn lemma_cpuid_results_len(results: Seq<(nat, nat, nat, nat)>)
    ensures
        cpuid_results(results).len() == 16 * results.len(),
    decreases results.len(),
{
    if results.len() > 0 {
        let r = results.last();
        lemma_cpuid_results_len(results.drop_last());
        lemma_le_bytes_len(r.0, 4);
        lemma_le_bytes_len(r.1, 4);
        lemma_le_bytes_len(r.2, 4);
        lemma_le_bytes_len(r.3, 4);
    }
}

/// An output page that starts with the first `k` results, once the bytes of results `r`, which are
/// the next ones, are written after them, starts with the first `k + 1`.
pub(super) proof fn lemma_cpuid_results_step(
    results: Seq<(nat, nat, nat, nat)>,
    k: int,
    before: Seq<u8>,
    after: Seq<u8>,
    r: [u32; 4],
)
    requires
        0 <= k < results.len(),
        16 * k + 16 <= before.len(),
        before.take(16 * k) == cpuid_results(results.take(k)),
        after == before.take(16 * k) + result_bytes(r) + before.skip(16 * k + 16),
        results[k] == (r[0] as nat, r[1] as nat, r[2] as nat, r[3] as nat),
    ensures
        after.take(16 * (k + 1)) == cpuid_results(results.take(k + 1)),
{
    lemma_le_bytes_len(r[0] as nat, 4);
    lemma_le_bytes_len(r[1] as nat, 4);
    lemma_le_bytes_len(r[2] as nat, 4);
    lemma_le_bytes_len(r[3] as nat, 4);
    assert(results.take(k + 1).drop_last() =~= results.take(k));
    assert(after.take(16 * (k + 1)) =~= cpuid_results(results.take(k + 1)));
}

/// `le_bytes(x, a + b)` is `x`'s first `a` bytes and then the first `b` of what's above them.
pub(super) proof fn lemma_le_bytes_split(x: nat, a: nat, b: nat)
    ensures
        pow(256, a) > 0,
        le_bytes(x, a + b) == le_bytes(x, a) + le_bytes(x / pow(256, a) as nat, b),
    decreases a,
{
    lemma_pow_positive(256, a);
    if a == 0 {
        assert(pow(256, 0) == 1) by {
            reveal(pow);
        }
        // With the module's other facts in context, the division by one needs its own query.
        let p = pow(256, 0);
        assert(x / p as nat == x) by (nonlinear_arith)
            requires
                p == 1,
        ;
        assert(le_bytes(x, 0) =~= Seq::<u8>::empty());
        assert(le_bytes(x, 0) + le_bytes(x, b) =~= le_bytes(x, b));
    } else {
        let m = (a - 1) as nat;
        lemma_le_bytes_split(x / 256, m, b);
        lemma_pow_positive(256, m);
        assert(pow(256, a) == 256 * pow(256, m)) by {
            reveal(pow);
        }
        lemma_div_denominator(x as int, 256, pow(256, m));
        assert((x / 256) as int / pow(256, m) == x as int / pow(256, a));
        assert(le_bytes(x, a + b) =~= seq![(x % 256) as u8] + le_bytes(x / 256, (m + b) as nat));
        assert(le_bytes(x, a) =~= seq![(x % 256) as u8] + le_bytes(x / 256, m));
        assert(le_bytes(x, a + b) =~= le_bytes(x, a) + le_bytes(x / pow(256, a) as nat, b));
    }
}

/// A `u128`'s 16 little-endian bytes are its low half's 8, then its high half's.
pub(super) proof fn lemma_le_bytes_u128(v: u128)
    ensures
        le_bytes(v as nat, 16) == page_le_bytes(v as u64) + page_le_bytes((v >> 64u32) as u64),
{
    lemma_le_bytes_split(v as nat, 8, 8);
    lemma_le_bytes_mod(v as nat, 8);
    lemma_le_bytes(v as u64);
    lemma_le_bytes((v >> 64u32) as u64);
    assert(pow(256, 8) == 0x1_0000_0000_0000_0000) by (compute_only);
    assert((v as u64) as nat == v as nat % 0x1_0000_0000_0000_0000) by {
        assert(v as u64 == (v % 0x1_0000_0000_0000_0000) as u64) by (bit_vector);
    }
    assert(((v >> 64u32) as u64) as nat == v as nat / 0x1_0000_0000_0000_0000) by {
        assert((v >> 64u32) as u64 == (v / 0x1_0000_0000_0000_0000) as u64) by (bit_vector);
        assert(v / 0x1_0000_0000_0000_0000 < 0x1_0000_0000_0000_0000) by (bit_vector);
    }
}

/// A page of zeros sets no reserved dirty bit.
pub(super) proof fn lemma_zero_page(p: Seq<u8>)
    requires
        p.len() == PAGE_SIZE,
        forall|k: int| 0 <= k < p.len() ==> p[k] == 0,
    ensures
        dirty_wf(p),
{
    assert(p[4] == 0 && p[5] == 0 && p[6] == 0 && p[7] == 0);
    assert(((0u8 as u16) | ((0u8 as u16) << 8)) == 0) by (bit_vector);
    assert(le_u16(p, 4) == 0 && le_u16(p, 6) == 0);
    assert(((0u16 as u32) | ((0u16 as u32) << 16)) == 0) by (bit_vector);
    assert(le_u32(p, 4) == 0);
    assert(0u32 & DIRTY_RESERVED == 0) by (bit_vector);
}

/// The register names of the first `n` of `names`, which are the first `n` names of
/// GET_VP_REGISTERS' input page `p`, are the page's.
pub(super) proof fn lemma_names(p: Seq<u8>, names: Seq<u32>, n: nat)
    requires
        n <= names.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] names[j] == le_u32(p, 16 + 4 * j),
    ensures
        names_of(names.take(n as int)) == decode_names(p, n),
    decreases n,
{
    if n > 0 {
        lemma_names(p, names, (n - 1) as nat);
        assert(names.take(n as int).drop_last() =~= names.take(n - 1));
    }
}

/// VP `v`'s partition, a stage A one in `pre`, is still one in `lin`, `pre` once other CPUs ran,
/// since runs change only VPs, so the decoding's and the validity's stage B branches fall away.
pub(super) proof fn lemma_vp_stage_a(pre: State, lin: State, v: VpRef, me: CpuId)
    requires
        !apic_partition(pre, v),
        runs_settle(pre, lin, me),
    ensures
        !apic_partition(lin, v),
        lin.partitions.contains_key(v.partition) ==> !lin.partitions[v.partition].apic,
{
    if lin.partitions.contains_key(v.partition) {
        assert(vps_run(pre.partitions[v.partition], lin.partitions[v.partition]));
    }
}

/// The registers that the register calls name for VP `v` in `s`: v0's; those that only the VPs of
/// `v`'s stage have (`ports::spec::stage_name`), stage B if `v`'s partition is a stage B child, as
/// `apic` says; and the synthetic MSRs' of `v`'s partition, a child, while hv keeps their page, as
/// `kept` says of the hypercall page and the reference TSC page. The root is a stage A partition
/// (hv-spec's `inv_root`), so `apic` says whether `v`'s partition is a stage B one.
pub(super) proof fn lemma_vp_registers_named(s: State, v: VpRef, kept: (bool, bool), apic: bool)
    requires
        inv(s),
        kept == (
            s.is_child(v.partition) && keeps_page(s.partitions[v.partition]),
            s.is_child(v.partition) && keeps_tsc_page(s.partitions[v.partition]),
        ),
        apic == (s.is_child(v.partition) && s.partitions[v.partition].apic),
    ensures
        apic == apic_partition(s, v),
        forall|n: nat| #[trigger]
            vp_register(s, v, n) == (known_register(n) || stage_name(apic, n) || page_named(
                kept,
                n,
            )),
{
}

/// The registers that the register calls name for VP `v` stay the same while other CPUs run VPs:
/// runs change only VPs, not the partitions or their MSR policies.
pub(super) proof fn lemma_vp_registers_settle(pre: State, lin: State, v: VpRef, me: CpuId)
    requires
        runs_settle(pre, lin, me),
    ensures
        forall|n: nat| #[trigger] vp_register(lin, v, n) == vp_register(pre, v, n),
{
    if pre.partitions.contains_key(v.partition) {
        assert(vps_run(pre.partitions[v.partition], lin.partitions[v.partition]));
    }
}

/// GET_VP_REGISTERS' decoding in `s` of input `i`, whose count is at most `GET_REGISTERS_MAX` and
/// whose names are its VP's registers: invalid for a malformed register page of a VP with a run
/// page, and otherwise a read of the names' registers, with the register page's dirty ones.
pub open spec fn get_registers_call(s: State, i: Inputs) -> Hypercall {
    let v = header_vp(i.page);
    if has_run_page(s, v) && !dirty_wf(i.registers) {
        invalid(i)
    } else {
        Hypercall::Simple {
            call: Call::GetVpState {
                vp: v,
                ids: decode_names(i.page, le_u32(i.page, 12) as nat),
                dirty: vp_dirty(s, i, v),
            },
        }
    }
}

/// GET_VP_REGISTERS with more names than `GET_REGISTERS_MAX` doesn't decode.
pub(super) proof fn lemma_get_registers_count(s: State, i: Inputs)
    requires
        code(i.rcx) == value(GET_VP_REGISTERS),
        le_u32(i.page, 12) > GET_REGISTERS_MAX,
    ensures
        decode_vp(s, i) == invalid(i),
{
}

/// GET_VP_REGISTERS whose name `k` isn't one of its VP's registers fails with
/// `UNKNOWN_REGISTER_NAME`.
pub(super) proof fn lemma_get_registers_unknown(s: State, i: Inputs, k: int)
    requires
        code(i.rcx) == value(GET_VP_REGISTERS),
        0 <= k < le_u32(i.page, 12) <= GET_REGISTERS_MAX,
        !vp_register(s, header_vp(i.page), le_u32(i.page, 16 + 4 * k) as nat),
    ensures
        decode_vp(s, i) == malformed(i.rcx, UNKNOWN_REGISTER_NAME),
{
}

/// GET_VP_REGISTERS whose names are all its VP's registers decodes as `get_registers_call`.
pub(super) proof fn lemma_get_registers_known(s: State, i: Inputs)
    requires
        code(i.rcx) == value(GET_VP_REGISTERS),
        le_u32(i.page, 12) <= GET_REGISTERS_MAX,
        forall|k: int|
            0 <= k < le_u32(i.page, 12) ==> vp_register(
                s,
                header_vp(i.page),
                #[trigger] le_u32(i.page, 16 + 4 * k) as nat,
            ),
    ensures
        decode_vp(s, i) == get_registers_call(s, i),
{
}

/// SET_VP_REGISTERS' decoding in `s` of input `i`, whose count is at most `SET_REGISTERS_MAX`,
/// whose `RegisterAssoc`s have zero reserved fields, and whose names are its VP's registers:
/// invalid for a malformed register page of a VP with a run page, and otherwise a write of the
/// entries' registers (`written`) over the register page's dirty ones.
pub open spec fn set_registers_call(s: State, i: Inputs) -> Hypercall {
    let v = header_vp(i.page);
    let regs = decode_written(s.vp(v), i.page, le_u32(i.page, 12) as nat);
    if has_run_page(s, v) && !dirty_wf(i.registers) {
        invalid(i)
    } else {
        Hypercall::Simple {
            call: Call::SetVpState {
                vp: v,
                regs: merged(s.vp(v), vp_taken(s, i, v), regs),
                activity: if regs.contains_key(reg(register_name::INTERNAL_ACTIVITY_STATE)) {
                    Activity::Active
                } else {
                    s.vp(v).activity
                },
            },
        }
    }
}

/// SET_VP_REGISTERS with more entries than `SET_REGISTERS_MAX`, or whose entry `k` has a reserved
/// field that isn't zero, doesn't decode.
pub(super) proof fn lemma_set_registers_invalid(s: State, i: Inputs, k: int)
    requires
        code(i.rcx) == value(SET_VP_REGISTERS),
        le_u32(i.page, 12) > SET_REGISTERS_MAX || (0 <= k < le_u32(i.page, 12)
            && !assoc_reserved_zero(i.page, 16 + 32 * k)),
    ensures
        decode_vp(s, i) == invalid(i),
{
}

/// SET_VP_REGISTERS whose entries are well formed but whose entry `k` doesn't name one of its VP's
/// registers fails with `UNKNOWN_REGISTER_NAME`.
pub(super) proof fn lemma_set_registers_unknown(s: State, i: Inputs, k: int)
    requires
        code(i.rcx) == value(SET_VP_REGISTERS),
        0 <= k < le_u32(i.page, 12) <= SET_REGISTERS_MAX,
        forall|j: int|
            0 <= j < le_u32(i.page, 12) ==> #[trigger] assoc_reserved_zero(i.page, 16 + 32 * j),
        !vp_register(s, header_vp(i.page), le_u32(i.page, 16 + 32 * k) as nat),
    ensures
        decode_vp(s, i) == malformed(i.rcx, UNKNOWN_REGISTER_NAME),
{
}

/// SET_VP_REGISTERS whose entries are well formed and name its VP's registers decodes as
/// `set_registers_call`, for a VP of a stage A partition, which v0's rules govern.
pub(super) proof fn lemma_set_registers_known(s: State, i: Inputs)
    requires
        code(i.rcx) == value(SET_VP_REGISTERS),
        le_u32(i.page, 12) <= SET_REGISTERS_MAX,
        forall|j: int|
            0 <= j < le_u32(i.page, 12) ==> #[trigger] assoc_reserved_zero(i.page, 16 + 32 * j),
        forall|j: int|
            0 <= j < le_u32(i.page, 12) ==> vp_register(
                s,
                header_vp(i.page),
                #[trigger] le_u32(i.page, 16 + 32 * j) as nat,
            ),
        !apic_partition(s, header_vp(i.page)),
    ensures
        decode_vp(s, i) == set_registers_call(s, i),
{
}

/// SET_VP_REGISTERS' decoding in `s` of input `i` for a VP of a stage B partition, whose count is
/// at most `SET_REGISTERS_MAX`, whose `RegisterAssoc`s have zero reserved fields, and whose names
/// are its VP's registers: invalid for a malformed register page of a VP with a run page;
/// INVALID_PARTITION_STATE for an idle VP of a finalized child if an entry names
/// `InitialApicId`; and otherwise the write that the entries' fold gives (`folded`) over the
/// register page's dirty ones, or, if the fold fails, one that fails with INVALID_REGISTER_VALUE
/// (`apic::INVALID`).
pub open spec fn apic_set_call(s: State, i: Inputs) -> Hypercall {
    let v = header_vp(i.page);
    let count = le_u32(i.page, 12) as nat;
    let low = vp_taken(s, i, v);
    if has_run_page(s, v) && !dirty_wf(i.registers) {
        invalid(i)
    } else if idle_child_vp(s, v) && names_initial_id(i.page, count) && !in_setup(s, v.partition) {
        malformed(i.rcx, INVALID_PARTITION_STATE)
    } else {
        match folded(s.vp(v), i.page, count) {
            Some((w, activity)) => simple(
                Call::SetVpState { vp: v, regs: merged(s.vp(v), low, w), activity },
            ),
            None => simple(
                Call::SetVpState {
                    vp: v,
                    regs: merged(s.vp(v), low, map![apic::INVALID => 0]),
                    activity: s.vp(v).activity,
                },
            ),
        }
    }
}

/// SET_VP_REGISTERS whose entries are well formed and name its VP's registers decodes as
/// `apic_set_call`, for a VP of a stage B partition.
pub(super) proof fn lemma_apic_set_known(s: State, i: Inputs)
    requires
        code(i.rcx) == value(SET_VP_REGISTERS),
        le_u32(i.page, 12) <= SET_REGISTERS_MAX,
        forall|j: int|
            0 <= j < le_u32(i.page, 12) ==> #[trigger] assoc_reserved_zero(i.page, 16 + 32 * j),
        forall|j: int|
            0 <= j < le_u32(i.page, 12) ==> vp_register(
                s,
                header_vp(i.page),
                #[trigger] le_u32(i.page, 16 + 32 * j) as nat,
            ),
        apic_partition(s, header_vp(i.page)),
    ensures
        decode_vp(s, i) == apic_set_call(s, i),
{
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
/// folds (`abi::apic::folded_name`), so a stage B call's validity checks them one by one, as the
/// register and state calls' lemmas need.
pub(super) proof fn lemma_page_unfolded(p: Seq<u8>, vp: Vp)
    ensures
        forall|n: RegId| #[trigger]
            hv_spec::abi::decode::vp::taken(p, vp).contains_key(n) ==> !apic::folded_name(n),
{
    lemma_page_regs_names(p, reg(register_name::RAX), 16, 8, 8);
    lemma_page_regs_names(p, reg(register_name::RIP), 1, 136, 8);
    lemma_page_regs_names(p, reg(register_name::RFLAGS), 1, 144, 8);
    lemma_page_regs_names(p, xmm(0), 6, 160, 16);
    lemma_page_regs_names(p, reg(register_name::ES), 6, 256, 16);
}

/// SET_VP_REGISTERS' table call that refuses a value, or a hypercall MSR that the child can't take
/// (`Reason::RegisterValue`), as its contract says, refuses `call`, the call that hv-spec
/// decodes in `lin` for VP `v` of a stage A partition from the `count` entries of input page `p`,
/// which `pairs` holds, over the dirty fields `low` that it takes from register page `page`.
pub(super) proof fn lemma_set_registers_refused<V: Vps>(
    lin: State,
    v: VpRef,
    p: Seq<u8>,
    count: nat,
    pairs: Seq<(u32, u128)>,
    page: Seq<u8>,
    low: Regs,
    call: Call,
)
    requires
        forall|vp: Vp, regs: Regs| #[trigger]
            values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        pairs.len() == count,
        forall|j: int| 0 <= j < count ==> #[trigger] pairs[j] == assoc_at(p, j),
        regs_of(pairs) == assocs(p, count),
        lin.is_child(v.partition),
        lin.has_vp(v),
        !lin.partitions[v.partition].apic,
        low == taken::<V>(dirty(page), lin.vp(v)),
        call == (Call::SetVpState {
            vp: v,
            regs: merged(lin.vp(v), low, decode_written(lin.vp(v), p, count)),
            activity: if decode_written(lin.vp(v), p, count).contains_key(
                INTERNAL_ACTIVITY_STATE as nat,
            ) {
                Activity::Active
            } else {
                lin.vp(v).activity
            },
        }),
        ({
            let regs = set_registers::<V>(lin, v, regs_of(pairs), dirty(page))->regs;
            !(pairs_valid::<V>(lin.vp(v).cpuid, pairs) && valid_all::<V>(lin.vp(v).cpuid, low)
                && values_valid(lin.vp(v), regs) && page_regs_valid(
                lin.partitions[v.partition],
                regs,
            ))
        }),
    ensures
        !valid(lin, call) && refused(lin, call, Reason::RegisterValue),
{
    let regs = decode_written(lin.vp(v), p, count);
    lemma_pairs_valid::<V>(lin.vp(v), p, pairs, count);
    hv_spec::abi::decode::vp::lemma_written(lin.vp(v), p, count);
    hv_spec::abi::decode::vp::lemma_merged(lin.vp(v), low, regs);
    if pairs_valid::<V>(lin.vp(v).cpuid, pairs) && valid_all::<V>(lin.vp(v).cpuid, low) {
        assert(regs == assocs(p, count));
        assert(call == set_registers::<V>(lin, v, regs_of(pairs), dirty(page)));
    } else {
        assert(!values_valid(lin.vp(v), call->regs));
    }
}

/// The registers that the first `n` of `pairs` give, which are the first `n` `RegisterAssoc`s of
/// SET_VP_REGISTERS' input page `p`, are the ones that the page's give.
pub(super) proof fn lemma_assocs(p: Seq<u8>, pairs: Seq<(u32, u128)>, n: nat)
    requires
        n <= pairs.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] pairs[j] == assoc_at(p, j),
    ensures
        regs_of(pairs.take(n as int)) == assocs(p, n),
    decreases n,
{
    if n > 0 {
        lemma_assocs(p, pairs, (n - 1) as nat);
        assert(pairs.take(n as int).drop_last() =~= pairs.take(n - 1));
        assert(pairs[n - 1] == assoc_at(p, n - 1));
    }
}

/// The `n` `pairs` of SET_VP_REGISTERS' input page `p` are all values that VP `vp` may hold, as
/// the port checks them, exactly when every `RegisterAssoc` holds one, as hv-spec says.
pub(super) proof fn lemma_pairs_valid<V: Vps>(vp: Vp, p: Seq<u8>, pairs: Seq<(u32, u128)>, n: nat)
    requires
        pairs.len() == n,
        forall|j: int| 0 <= j < n ==> #[trigger] pairs[j] == assoc_at(p, j),
        forall|vp: Vp, regs: Regs| #[trigger]
            values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
    ensures
        pairs_valid::<V>(vp.cpuid, pairs) <==> forall|k: int|
            0 <= k < n ==> #[trigger] entry_valid(vp, p, k),
{
    if pairs_valid::<V>(vp.cpuid, pairs) {
        assert forall|k: int| 0 <= k < n implies #[trigger] entry_valid(vp, p, k) by {
            lemma_entry_valid::<V>(vp, p, pairs, k);
        }
    }
    if forall|k: int| 0 <= k < n ==> #[trigger] entry_valid(vp, p, k) {
        assert forall|k: int| 0 <= k < pairs.len() implies V::value_valid(
            vp.cpuid,
            #[trigger] pairs[k].0 as nat,
            pairs[k].1 as int,
        ) by {
            lemma_entry_valid::<V>(vp, p, pairs, k);
        }
    }
}

/// Pair `k` of SET_VP_REGISTERS' input page `p`, `pairs[k]`, holds a value that VP `vp` may hold,
/// as the port checks it, exactly when its `RegisterAssoc` does, as hv-spec says.
proof fn lemma_entry_valid<V: Vps>(vp: Vp, p: Seq<u8>, pairs: Seq<(u32, u128)>, k: int)
    requires
        0 <= k < pairs.len(),
        pairs[k] == assoc_at(p, k),
        forall|vp: Vp, regs: Regs| #[trigger]
            values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
    ensures
        entry_valid(vp, p, k) == V::value_valid(vp.cpuid, pairs[k].0 as nat, pairs[k].1 as int),
{
    reveal(values_valid);
    let (id, value) = (pairs[k].0 as nat, pairs[k].1 as int);
    let one = Map::<RegId, int>::empty().insert(id, value);
    assert(values_valid(vp, one) == valid_all::<V>(vp.cpuid, one));
    assert(one.contains_key(id) && one[id] == value);
    assert(one.dom() =~= set![id]);
}

/// GET_VP_REGISTERS' values take 16 bytes each.
pub(super) proof fn lemma_register_values_len(p: Seq<u8>, regs: Regs, n: nat)
    ensures
        register_values(p, regs, n).len() == 16 * n,
    decreases n,
{
    if n > 0 {
        lemma_register_values_len(p, regs, (n - 1) as nat);
        let v = reg_value(regs, le_u32(p, 16 + 4 * (n - 1)) as nat);
        lemma_le_bytes_len(v as nat, 16);
        lemma_le_bytes_len((v % (U64_RANGE as int)) as nat, 16);
    }
}

/// An output page that starts with the first `k` values, once value `v` of the next name, a
/// 64-bit count for the TSC, is written after them, starts with the first `k + 1`.
pub(super) proof fn lemma_register_values_step(
    p: Seq<u8>,
    regs: Regs,
    k: int,
    before: Seq<u8>,
    after: Seq<u8>,
    v: u128,
)
    requires
        0 <= k,
        16 * k + 16 <= before.len(),
        before.take(16 * k) == register_values(p, regs, k as nat),
        after == before.take(16 * k) + le_bytes(v as nat, 16) + before.skip(16 * k + 16),
        v as int == reg_value(regs, le_u32(p, 16 + 4 * k) as nat),
        le_u32(p, 16 + 4 * k) as nat == tsc_register() ==> v < U64_RANGE,
    ensures
        after.take(16 * (k + 1)) == register_values(p, regs, (k + 1) as nat),
{
    lemma_le_bytes_len(v as nat, 16);
    // The TSC's value is a 64-bit count, which reg_bytes' modulo leaves as it is.
    assert(reg_bytes(regs, le_u32(p, 16 + 4 * k) as nat) == le_bytes(v as nat, 16)) by {
        if le_u32(p, 16 + 4 * k) as nat == tsc_register() {
            assert((v as int) % (U64_RANGE as int) == v as int) by (nonlinear_arith)
                requires
                    0 <= v < U64_RANGE,
            ;
        }
    }
    assert(after.take(16 * (k + 1)) =~= before.take(16 * k) + le_bytes(v as nat, 16));
}

/// The port's value checks, which are hv-abi's register by register, are hv-spec's for a set of
/// registers.
pub(super) proof fn lemma_values_valid<V: Vps>()
    requires
        forall|v: Vp, n: nat, value: int| #[trigger]
            V::value_valid(v.cpuid, n, value) == abi_value_valid(v, n, value),
    ensures
        forall|vp: Vp, regs: Regs| #[trigger]
            values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
{
    reveal(values_valid);
    assert forall|vp: Vp, regs: Regs| #[trigger]
        values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs) by {
        assert forall|n: nat| #[trigger] regs.contains_key(n) implies V::value_valid(
            vp.cpuid,
            n,
            regs[n],
        ) == abi_value_valid(vp, n, regs[n]) by {}
    }
}

/// The call codes of the VMCALLs that the dispatcher hands to `VpCalls`: those of classes 2 to 4
/// but DispatchVp's, among which the generic checks found the call's.
pub(super) proof fn lemma_vp_codes(s: State, i: Inputs)
    requires
        2 <= code(i.rcx) / 0x100 <= 4,
        code(i.rcx) != value(DISPATCH_VP),
        generic_failure(s, i) is None,
    ensures
        ({
            let c = code(i.rcx);
            ||| c == value(CREATE_VP) || c == value(DELETE_VP)
            ||| c == value(GET_VP_REGISTERS) || c == value(SET_VP_REGISTERS)
            ||| c == value(GET_VP_STATE) || c == value(SET_VP_STATE)
            ||| c == value(TRANSLATE_GVA) || c == value(ASSERT_INTERRUPT)
            ||| c == value(ASSERT_VIRTUAL_INTERRUPT)
            ||| c == value(GET_SUPPORTED_CPUID) || c == value(SET_VP_CPUID)
            ||| c == value(SET_MSR_POLICY) || c == value(SET_HYPERCALL_POLICY)
        }),
{
    assert(form(code(i.rcx)) is Some);
}

/// A VP call of the class of `w`'s call code, which its class's decoding `hc` says ran from `s`
/// to `post`, with status `st`, output `out`, and output page `page` of `len` bytes, ran as the
/// whole decoding says: the generic checks, which passed in `pre`, read only the frames, which
/// `s` has as `pre` once dispatches settle.
pub(super) proof fn lemma_vp_ran(
    pre: State,
    s: State,
    post: State,
    cpu: CpuId,
    w: Inputs,
    hc: Hypercall,
    st: Status,
    out: Output,
    page: Seq<u8>,
    len: nat,
)
    requires
        generic_failure(pre, w) is None,
        runs_settle(pre, s, cpu),
        ({
            let class = code(w.rcx) / 0x100;
            ||| class == 2 && hc == decode_vp(s, w)
            ||| class == 3 && hc == decode_event(s, w)
            ||| class == 4 && hc == decode_policy(w)
        }),
        simple_ran(s, post, hc, st, out),
        simple_wrote(s, w, hc, st, out, page, len),
    ensures
        exists|i: Inputs|
            {
                &&& i.rcx == w.rcx && i.rdx == w.rdx && i.r8 == w.r8
                &&& i.page == w.page
                &&& simple_ran(s, post, #[trigger] abi_decode(s, i), st, out)
                &&& simple_wrote(s, i, abi_decode(s, i), st, out, page, len)
            },
{
    assert(s.frames == pre.frames);
    assert forall|f: Frame|
        hv_spec::abi::decode::root_ram(s, f) == hv_spec::abi::decode::root_ram(pre, f) by {}
    assert(generic_failure(s, w) == generic_failure(pre, w));
    assert(abi_decode(s, w) == hc);
}

/// The inputs of a policy call (class 4) with VMCALL registers `regs` and input page `input`: the
/// calls read no state, control or register page, and no guest memory.
pub(super) open spec fn policy_inputs(regs: VmcallRegs, input: Seq<u8>) -> Inputs {
    Inputs {
        rcx: regs.rcx as nat,
        rdx: regs.rdx as nat,
        r8: regs.r8 as nat,
        page: input,
        state: Seq::empty(),
        control: Seq::empty(),
        registers: Seq::empty(),
        guest: Map::empty(),
        tsc: 0,
    }
}

/// A policy call's run `r` (class 4), whose VMCALL registers `regs` passed the generic checks in
/// `pre`, from CPU `cpu`, with input page `input`, which left `output` in the output buffer, ran
/// as `vp_call` says (`vp_ran`): it ran from `pre` as the class's decoding says (`decode_policy`).
/// Its contract names no other class's decoding, so `policy_call`'s proof doesn't unfold them.
pub(super) proof fn lemma_policy_ran(
    pre: State,
    cpu: CpuId,
    regs: VmcallRegs,
    input: Seq<u8>,
    output: Seq<u8>,
    r: (Status, usize, Ghost<State>, Ghost<Output>, Ghost<State>, Ghost<State>),
)
    requires
        inv(pre),
        vp_checked(pre, regs),
        code(regs.rcx as nat) / 0x100 == 4,
        r.1 <= PAGE_SIZE,
        r.4@ == pre,
        r.5@ == r.2@,
        simple_ran(pre, r.2@, decode_policy(policy_inputs(regs, input)), r.0, r.3@),
        simple_wrote(
            pre,
            policy_inputs(regs, input),
            decode_policy(policy_inputs(regs, input)),
            r.0,
            r.3@,
            output,
            r.1 as nat,
        ),
    ensures
        vp_ran(pre, cpu, regs, input, output, r),
{
    let w = policy_inputs(regs, input);
    hv_spec::env::proofs::lemma_runs_settle_refl(pre, cpu);
    lemma_vp_codes(pre, w);
    lemma_vp_ran(pre, pre, r.2@, cpu, w, decode_policy(w), r.0, r.3@, output, r.1 as nat);
}

/// `lemma_policy_ran` for the policy calls that write no output, SET_VP_CPUID, SET_MSR_POLICY and
/// SET_HYPERCALL_POLICY, whatever output buffer `output` holds.
pub(super) proof fn lemma_policy_set_ran(
    pre: State,
    cpu: CpuId,
    regs: VmcallRegs,
    input: Seq<u8>,
    output: Seq<u8>,
    r: (Status, usize, Ghost<State>, Ghost<Output>, Ghost<State>, Ghost<State>),
)
    requires
        inv(pre),
        vp_checked(pre, regs),
        ({
            let c = code(regs.rcx as nat);
            ||| c == value(SET_VP_CPUID)
            ||| c == value(SET_MSR_POLICY)
            ||| c == value(SET_HYPERCALL_POLICY)
        }),
        r.1 == 0,
        r.3@ == Output::None,
        r.4@ == pre,
        r.5@ == r.2@,
        simple_ran(pre, r.2@, decode_policy(policy_inputs(regs, input)), r.0, Output::None),
    ensures
        vp_ran(pre, cpu, regs, input, output, r),
{
    lemma_no_output(pre, policy_inputs(regs, input), r.0, Output::None, output);
    lemma_policy_ran(pre, cpu, regs, input, output, r);
}

/// GET_VP_STATE's run `r` (`state::got`), whose VMCALL registers `regs` passed the generic checks
/// in `pre`, from CPU `cpu`, with input page `input`, which left `output` in the output buffer, ran
/// as `vp_call` says (`vp_ran`).
pub(super) proof fn lemma_got_ran(
    pre: State,
    cpu: CpuId,
    regs: VmcallRegs,
    input: Seq<u8>,
    output: Seq<u8>,
    r: StateRan,
)
    requires
        vp_checked(pre, regs),
        code(regs.rcx as nat) == value(GET_VP_STATE),
        r.1 <= PAGE_SIZE,
        runs_settle(pre, r.4@, cpu),
        r.5@ == r.2@ || runs_lag(r.2@, r.5@, cpu),
        got(input, output, r),
    ensures
        vp_ran(pre, cpu, regs, input, output, (r.0, r.1, r.2, r.3, r.4, r.5)),
{
    let w = state_inputs(regs, input, r);
    lemma_vp_ran(pre, r.4@, r.5@, cpu, w, decode_vp(r.4@, w), r.0, r.3@, output, r.1 as nat);
}

/// SET_VP_STATE's run `r` (`state::set_ran`), whose VMCALL registers `regs` passed the generic
/// checks in `pre`, from CPU `cpu`, with input page `input`, ran as `vp_call` says (`vp_ran`),
/// whatever output buffer `output` holds, since the call writes no output.
pub(super) proof fn lemma_set_ran(
    pre: State,
    cpu: CpuId,
    regs: VmcallRegs,
    input: Seq<u8>,
    output: Seq<u8>,
    r: StateRan,
)
    requires
        vp_checked(pre, regs),
        code(regs.rcx as nat) == value(SET_VP_STATE),
        r.1 == 0,
        runs_settle(pre, r.4@, cpu),
        r.5@ == r.2@ || runs_lag(r.2@, r.5@, cpu),
        set_ran(input, r),
    ensures
        vp_ran(pre, cpu, regs, input, output, (r.0, r.1, r.2, r.3, r.4, r.5)),
{
    let w = state_inputs(regs, input, r);
    lemma_no_output(r.4@, w, r.0, r.3@, output);
    lemma_vp_ran(pre, r.4@, r.5@, cpu, w, decode_vp(r.4@, w), r.0, r.3@, output, 0);
}

/// GET_VP_REGISTERS' run `r` (`registers::get_vp_registers_call`), whose VMCALL registers `regs`
/// passed the generic checks in `pre`, from CPU `cpu`, with input page `input`, which left `output`
/// in the output buffer, ran as `vp_call` says (`vp_ran`).
pub(super) proof fn lemma_registers_ran(
    pre: State,
    cpu: CpuId,
    regs: VmcallRegs,
    input: Seq<u8>,
    output: Seq<u8>,
    r: Ran,
)
    requires
        vp_checked(pre, regs),
        code(regs.rcx as nat) == value(GET_VP_REGISTERS),
        r.1 <= PAGE_SIZE,
        runs_settle(pre, r.4@, cpu),
        r.5@ == r.2@ || runs_lag(r.2@, r.5@, cpu),
        forall|i: Inputs|
            i.page == input && i.registers == r.6@ && code(i.rcx) == value(GET_VP_REGISTERS) ==> {
                &&& simple_ran(r.4@, r.5@, #[trigger] decode_vp(r.4@, i), r.0, r.3@)
                &&& simple_wrote(r.4@, i, decode_vp(r.4@, i), r.0, r.3@, output, r.1 as nat)
            },
    ensures
        vp_ran(pre, cpu, regs, input, output, (r.0, r.1, r.2, r.3, r.4, r.5)),
{
    let w = Inputs {
        rcx: regs.rcx as nat,
        rdx: regs.rdx as nat,
        r8: regs.r8 as nat,
        page: input,
        state: Seq::empty(),
        control: Seq::empty(),
        registers: r.6@,
        guest: Map::empty(),
        tsc: 0,
    };
    lemma_vp_ran(pre, r.4@, r.5@, cpu, w, decode_vp(r.4@, w), r.0, r.3@, output, r.1 as nat);
}

/// TRANSLATE_GVA's run `r` (`translate_gva_call`), whose VMCALL registers `regs` passed the generic
/// checks in `pre`, from CPU `cpu`, with input page `input`, which left `output` in the output
/// buffer, ran as `vp_call` says (`vp_ran`).
pub(super) proof fn lemma_translate_ran(
    pre: State,
    cpu: CpuId,
    regs: VmcallRegs,
    input: Seq<u8>,
    output: Seq<u8>,
    r: Translated,
)
    requires
        vp_checked(pre, regs),
        code(regs.rcx as nat) == value(TRANSLATE_GVA),
        r.1 <= PAGE_SIZE,
        runs_settle(pre, r.4@, cpu),
        r.5@ == r.2@ || runs_lag(r.2@, r.5@, cpu),
        forall|i: Inputs|
            i.page == input && i.registers == r.6@ && i.guest == r.7@ && code(i.rcx) == value(
                TRANSLATE_GVA,
            ) ==> {
                &&& simple_ran(r.4@, r.5@, #[trigger] decode_event(r.4@, i), r.0, r.3@)
                &&& simple_wrote(r.4@, i, decode_event(r.4@, i), r.0, r.3@, output, r.1 as nat)
            },
    ensures
        vp_ran(pre, cpu, regs, input, output, (r.0, r.1, r.2, r.3, r.4, r.5)),
{
    let w = Inputs {
        rcx: regs.rcx as nat,
        rdx: regs.rdx as nat,
        r8: regs.r8 as nat,
        page: input,
        state: Seq::empty(),
        control: Seq::empty(),
        registers: r.6@,
        guest: r.7@,
        tsc: 0,
    };
    lemma_vp_ran(pre, r.4@, r.5@, cpu, w, decode_event(r.4@, w), r.0, r.3@, output, r.1 as nat);
}

/// ASSERT_INTERRUPT's run (`assert_interrupt_call`), with status `st`, which took effect in `lin`
/// and left `post` with output `out`, whose VMCALL registers `regs` passed the generic checks in
/// `pre`, from CPU `cpu`, with input page `input`, ran as `vp_call` says (`vp_ran`), whatever output
/// buffer `output` holds, since the call writes no output.
pub(super) proof fn lemma_interrupt_ran(
    pre: State,
    cpu: CpuId,
    regs: VmcallRegs,
    input: Seq<u8>,
    output: Seq<u8>,
    st: Status,
    post: State,
    lin: State,
    out: Output,
)
    requires
        vp_checked(pre, regs),
        code(regs.rcx as nat) == value(ASSERT_INTERRUPT),
        runs_settle(pre, lin, cpu),
        forall|i: Inputs|
            i.page == input && code(i.rcx) == value(ASSERT_INTERRUPT) ==> simple_ran(
                lin,
                post,
                #[trigger] decode_event(lin, i),
                st,
                out,
            ),
    ensures
        vp_ran(
            pre,
            cpu,
            regs,
            input,
            output,
            (st, 0, Ghost(post), Ghost(out), Ghost(lin), Ghost(post)),
        ),
{
    let w = Inputs {
        rcx: regs.rcx as nat,
        rdx: regs.rdx as nat,
        r8: regs.r8 as nat,
        page: input,
        state: Seq::empty(),
        control: Seq::empty(),
        registers: Seq::empty(),
        guest: Map::empty(),
        tsc: 0,
    };
    lemma_no_output(lin, w, st, out, output);
    lemma_vp_ran(pre, lin, post, cpu, w, decode_event(lin, w), st, out, output, 0);
}

/// The inputs of a state call with VMCALL registers `regs` and input page `input`, with the
/// registers, the state copy and the TSC that its run `r` read.
spec fn state_inputs(regs: VmcallRegs, input: Seq<u8>, r: StateRan) -> Inputs {
    Inputs {
        rcx: regs.rcx as nat,
        rdx: regs.rdx as nat,
        r8: regs.r8 as nat,
        page: input,
        state: r.7@,
        control: Seq::empty(),
        registers: r.6@,
        guest: Map::empty(),
        tsc: r.8@,
    }
}

/// The VP calls without an output page, or whose decoding fails, write no output bytes, whatever
/// their class's decoding gives.
pub(super) proof fn lemma_no_output(s: State, i: Inputs, st: Status, out: Output, page: Seq<u8>)
    requires
        ({
            let c = code(i.rcx);
            ||| c == value(CREATE_VP) || c == value(DELETE_VP)
            ||| c == value(SET_VP_REGISTERS) || c == value(SET_VP_STATE)
            ||| c == value(ASSERT_INTERRUPT) || c == value(SET_VP_CPUID)
            ||| c == value(SET_MSR_POLICY) || c == value(SET_HYPERCALL_POLICY)
        }),
    ensures
        simple_wrote(s, i, decode_vp(s, i), st, out, page, 0),
        simple_wrote(s, i, decode_event(s, i), st, out, page, 0),
        simple_wrote(s, i, decode_policy(i), st, out, page, 0),
{
}

/// SET_VP_CPUID's input page `p`, with count `count`, whose first `count` entries aren't all well
/// formed with distinct keys, doesn't decode: one of them isn't, or two have the same key.
pub(super) proof fn lemma_cpuid_invalid(p: Seq<u8>, count: nat)
    requires
        count == le_u32(p, 12),
        !({
            &&& forall|k: int| 0 <= k < count ==> #[trigger] cpuid_entry_wf(p, 16 + 32 * k)
            &&& forall|a: int, b: int|
                0 <= a < b < count ==> #[trigger] cpuid_key(p, 16 + 32 * a) != #[trigger] cpuid_key(
                    p,
                    16 + 32 * b,
                )
        }),
    ensures
        forall|i: Inputs|
            i.page == p && code(i.rcx) == value(SET_VP_CPUID) ==> #[trigger] decode_policy(i)
                == invalid(i),
{
    assert forall|i: Inputs|
        i.page == p && code(i.rcx) == value(SET_VP_CPUID) implies #[trigger] decode_policy(i)
        == invalid(i) by {
        if exists|k: int| 0 <= k < count && !#[trigger] cpuid_entry_wf(p, 16 + 32 * k) {
            let k = choose|k: int| 0 <= k < count && !#[trigger] cpuid_entry_wf(p, 16 + 32 * k);
            assert(!cpuid_entry_wf(i.page, 16 + 32 * k));
        } else {
            let (a, b) = choose|a: int, b: int|
                0 <= a < b < count && #[trigger] cpuid_key(p, 16 + 32 * a) == #[trigger] cpuid_key(
                    p,
                    16 + 32 * b,
                );
            assert(cpuid_key(i.page, 16 + 32 * a) == cpuid_key(i.page, 16 + 32 * b));
            // The decoding nests the second search in the first's body, which needs an entry's
            // term as its witness.
            assert(cpuid_entry_wf(i.page, 16 + 32 * a));
        }
    }
}

/// A VP call from CPU `cpu`, with VMCALL registers `regs` and input page `input`, which returned
/// `r` and left `output` in the output buffer, and ran in one hypercall step as `vp_ran`'s last two
/// conjuncts say, ran with no holds, as hv-hypercall's contract has it (`vp_single`). It takes
/// those conjuncts rather than `vp_ran`: with `vp_ran`'s `runs_settle` from the state before the
/// call in its context, revealing `vp_single` costs several times as much.
pub(super) proof fn lemma_no_holds(
    cpu: CpuId,
    regs: VmcallRegs,
    input: Seq<u8>,
    output: Seq<u8>,
    r: (Status, usize, Ghost<State>, Ghost<Output>, Ghost<State>, Ghost<State>),
)
    requires
        r.5@ == r.2@ || runs_lag(r.2@, r.5@, cpu),
        exists|i: Inputs|
            {
                &&& i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8
                &&& i.page == input
                &&& simple_ran(r.4@, r.5@, #[trigger] abi_decode(r.4@, i), r.0, r.3@)
                &&& simple_wrote(r.4@, i, abi_decode(r.4@, i), r.0, r.3@, output, r.1 as nat)
            },
    ensures
        vp_single(cpu, regs, input, output, (r.0, r.1, r.2, r.3, r.4, r.5, Ghost(Map::empty()))),
{
    reveal(vp_single);
}

/// AssertVirtualInterrupt (0303h) from CPU `cpu`, with VMCALL registers `regs` that pass the generic
/// checks in `pre` (`vp_checked`) and input page `input`, which the table ran, as its method says
/// (`dispatch::vp::interrupt::spec::asserted_ran`), in a state `r.4` that other CPUs' runs reached
/// from `pre` (`runs_settle(pre, r.4, cpu)`, in that direction, before the call; a finalized call's
/// runs after it are `asserted_ran`'s), returning `r` and leaving `output` in the output buffer,
/// ran as `VpCalls::vp_call` has a VP call run (`vp_single`, `vp_scanned`): hv-spec decodes the
/// VMCALL in `r.4` as the call that its input page decodes to (`asserted`), since the generic checks
/// read only the frames, which those runs keep.
pub(super) proof fn lemma_asserted(
    pre: State,
    cpu: CpuId,
    regs: VmcallRegs,
    input: Seq<u8>,
    output: Seq<u8>,
    r: VpCallResult,
)
    requires
        vp_checked(pre, regs),
        code(regs.rcx as nat) == value(ASSERT_VIRTUAL_INTERRUPT),
        runs_settle(pre, r.4@, cpu),
        asserted_ran(cpu, input, output, r),
    ensures
        vp_single(cpu, regs, input, output, r) || vp_scanned(cpu, regs, input, output, r),
{
    let s = r.4@;
    let i = Inputs {
        rcx: regs.rcx as nat,
        rdx: regs.rdx as nat,
        r8: regs.r8 as nat,
        page: input,
        state: Seq::empty(),
        control: Seq::empty(),
        registers: Seq::empty(),
        guest: Map::empty(),
        tsc: 0,
    };
    assert(generic_failure(pre, i) is None);
    assert(s.frames == pre.frames);
    assert forall|f: Frame|
        hv_spec::abi::decode::root_ram(s, f) == hv_spec::abi::decode::root_ram(pre, f) by {}
    assert(generic_failure(s, i) == generic_failure(pre, i));
    assert(abi_decode(s, i) == asserted(input));
    reveal(asserted_ran);
    reveal(vp_single);
    reveal(vp_scanned);
    assert(simple_wrote(s, i, asserted(input), r.0, r.3@, output, r.1 as nat));
}

} // verus!
