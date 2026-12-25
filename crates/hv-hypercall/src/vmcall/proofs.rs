// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas that make one execution of the root's VMCALL a step of hv-spec's system.

use vstd::arithmetic::div_mod::{
    lemma_div_denominator, lemma_div_multiples_vanish_fancy, lemma_mod_breakdown, lemma_mod_mod,
};
use vstd::arithmetic::power2::{lemma_pow2_adds, lemma_pow2_pos, lemma2_to64, pow2};
use vstd::prelude::*;

use hv_abi_verus::hypercall::{Status as AbiStatus, status};
use hv_abi_verus::register::register_name;
use hv_spec::abi::decode::{self, Inputs, generic_failure};
use hv_spec::abi::{self, reg};
use hv_spec::env::proofs::returned::lemma_runs_returned;
use hv_spec::env::proofs::{lemma_pool_moves_inv, lemma_pool_moves_refl, lemma_runs_settle_refl};
use hv_spec::env::{self, pool_moves};
use hv_spec::hypercall::interrupt::scan::Hold;
use hv_spec::hypercall::interrupt::scan::spec::execution;
use hv_spec::hypercall::proofs::{
    lemma_hypercall as lemma_hypercall_inv, lemma_returned_pool_moves,
};
use hv_spec::hypercall::{
    Hypercall, Outcome, Output, Status, cpl, effect, hypercall, returned, root_caller,
};
use hv_spec::invariant::inv;
use hv_spec::prim::{CpuId, ROOT, Regs, VpIndex, VpRef};
use hv_spec::state::{State, TlbEntry};
use hv_spec::system::lock::proofs::lemma_runs_lag;
use hv_spec::system::lock::runs_settle;
use hv_spec::theorems::t4_tlb_safety;

use super::spec::{
    applied, encodes, failed, handled, handled_in, inputs, ran, rep_outcome, scan_handled_in,
    scan_ran, simple_mid, simple_outcome, with_caches, wrote,
};
use super::{Return, VmcallRegs};
use crate::call::spec::{simple_ran, simple_wrote};
use crate::handler::spec::{model, vp_scanned, vp_single};
use crate::handler::{Holds, Model, VpCallResult};
use crate::rep::{self, RepCall};
use decode::decode;

pub mod lock;

verus! {

/// What the dispatcher did in the state `pre` that the call found is hv-spec's hypercall step once
/// hv returns to the root past the VMCALL of `len` bytes, from a CPU that runs its root VP at CPL 0,
/// followed by the pool moves of the components: T7's step and pool moves
/// (`hv_spec::theorems::t7_hypercall_correctness`), as `lemma_t7` puts them for `handle`.
pub proof fn lemma_hypercall(
    pre: State,
    mid: State,
    post: State,
    cpu: CpuId,
    hc: Hypercall,
    outcome: Outcome,
    len: nat,
)
    requires
        ran(pre, mid, hc, outcome),
        pool_moves(mid, post),
        pre.cpus.contains_key(cpu),
        pre.cpus[cpu].mode is Root,
        cpl(pre.vp(VpRef { partition: ROOT, index: cpu }).regs) == 0,
    ensures
        hypercall(pre, returned(mid, cpu, outcome, len), cpu, hc, outcome, len),
        pool_moves(returned(mid, cpu, outcome, len), returned(post, cpu, outcome, len)),
{
    reveal(ran);
    if let Hypercall::Simple { call } = hc {
        if outcome.status == Some(Status::Success) {
            assert(effect(pre, 0, call, outcome.out[0], 0) == effect(
                pre,
                cpu,
                call,
                outcome.out[0],
                len,
            ));
        }
    }
    lemma_returned_pool_moves(mid, post, cpu, outcome, len);
}

/// What `handle` did from `pre`, the state under hv's lock, is the start of T7's conclusion
/// (`hv_spec::theorems::t7_hypercall_correctness`) once hv returns to the root past the VMCALL of
/// `len` bytes, from a CPU that runs its root VP at CPL 0, with `holds`, the receivers' holds that
/// `handle` returned in hv-spec's terms (`handler::spec::model`), in one of T7's two forms, both
/// for the call that hv-spec decodes in `lin` from the VMCALL's registers `regs` and `page`, hv's
/// copy of the input page, which `handle` read of the frame that RDX names (`spec::copied`):
/// - with no holds, in a state `lin` that other CPUs' runs reached from `pre`, hv-spec's hypercall
///   step with an outcome that `ret` encodes, followed by the pool moves of the components to the
///   root's return from a state `after`, from where other CPUs' runs reach the root's return from
///   `post`, as they reach `post` from `after` (`handled`), across the return
///   (`hv_spec::env::proofs::returned::lemma_runs_returned`);
/// - or, for a finalized child's AssertVirtualInterrupt (0303h), in such a state `lin`, hv-spec's
///   execution of the call with those holds (`execution`), one step per receiver at its hold, and
///   the root's return from `end`, with an outcome that `ret` encodes, and no pool moves, from
///   where other CPUs' runs reach the root's return from `post`.
pub proof fn lemma_t7(
    pre: State,
    post: State,
    cpu: CpuId,
    regs: VmcallRegs,
    page: Seq<u8>,
    out_page: Seq<u8>,
    ret: Return,
    len: nat,
    holds: Map<VpIndex, Hold>,
)
    requires
        handled(pre, post, cpu, regs, page, out_page, ret, holds),
        pre.cpus.contains_key(cpu),
        pre.cpus[cpu].mode is Root,
        cpl(pre.vp(VpRef { partition: ROOT, index: cpu }).regs) == 0,
    ensures
        ({
            ||| holds.dom().is_empty() && exists|
                lin: State,
                i: Inputs,
                outcome: Outcome,
                mid: State,
                after: State,
            |
                #![trigger hypercall(lin, returned(mid, cpu, outcome, len), cpu, decode(lin, i), outcome, len), pool_moves(returned(mid, cpu, outcome, len), returned(after, cpu, outcome, len))]
                {
                    &&& env::runs_settle(pre, lin, cpu)
                    &&& i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8 && i.page == page
                    &&& hypercall(
                        lin,
                        returned(mid, cpu, outcome, len),
                        cpu,
                        decode(lin, i),
                        outcome,
                        len,
                    )
                    &&& pool_moves(
                        returned(mid, cpu, outcome, len),
                        returned(after, cpu, outcome, len),
                    )
                    &&& env::runs_settle(
                        returned(after, cpu, outcome, len),
                        returned(post, cpu, outcome, len),
                        cpu,
                    )
                    &&& encodes(ret, regs.rcx, outcome)
                }
            ||| exists|lin: State, i: Inputs, outcome: Outcome, end: State|
                #![trigger execution(lin, returned(end, cpu, outcome, len), cpu, decode(lin, i), outcome, len, holds)]
                {
                    &&& env::runs_settle(pre, lin, cpu)
                    &&& i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8 && i.page == page
                    &&& execution(
                        lin,
                        returned(end, cpu, outcome, len),
                        cpu,
                        decode(lin, i),
                        outcome,
                        len,
                        holds,
                    )
                    &&& env::runs_settle(
                        returned(end, cpu, outcome, len),
                        returned(post, cpu, outcome, len),
                        cpu,
                    )
                    &&& encodes(ret, regs.rcx, outcome)
                }
        }),
{
    reveal(handled);
    if holds.dom().is_empty() && exists|lin: State, after: State|
        {
            &&& runs_settle(pre, lin, cpu)
            &&& #[trigger] handled_in(lin, after, regs, page, out_page, ret)
            &&& after == post || runs_settle(after, post, cpu)
        } {
        reveal(handled_in);
        let (lin, after) = choose|lin: State, after: State|
            {
                &&& runs_settle(pre, lin, cpu)
                &&& #[trigger] handled_in(lin, after, regs, page, out_page, ret)
                &&& after == post || runs_settle(after, post, cpu)
            };
        let (i, outcome, mid) = choose|i: Inputs, outcome: Outcome, mid: State|
            {
                &&& i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8 && i.page == page
                &&& #[trigger] ran(lin, mid, decode(lin, i), outcome)
                &&& pool_moves(mid, after)
                &&& wrote(lin, i, decode(lin, i), outcome, out_page)
                &&& encodes(ret, regs.rcx, outcome)
            };
        assert(lin.cpus.contains_key(cpu));
        lemma_hypercall(lin, mid, after, cpu, decode(lin, i), outcome, len);
        lemma_hypercall_inv(
            lin,
            returned(mid, cpu, outcome, len),
            cpu,
            decode(lin, i),
            outcome,
            len,
        );
        lemma_pool_moves_inv(returned(mid, cpu, outcome, len), returned(after, cpu, outcome, len));
        lemma_runs_returned(after, post, cpu, outcome, len);
    } else {
        reveal(scan_handled_in);
        let (lin, end) = choose|lin: State, end: State|
            {
                &&& runs_settle(pre, lin, cpu)
                &&& #[trigger] scan_handled_in(
                    lin,
                    end,
                    post,
                    cpu,
                    regs,
                    page,
                    out_page,
                    ret,
                    holds,
                )
            };
        let (i, outcome) = choose|i: Inputs, outcome: Outcome|
            {
                &&& i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8 && i.page == page
                &&& #[trigger] scan_ran(lin, end, post, cpu, decode(lin, i), outcome, holds)
                &&& wrote(lin, i, decode(lin, i), outcome, out_page)
                &&& encodes(ret, regs.rcx, outcome)
            };
        assert(root_caller(lin, cpu));
        assert(execution(
            lin,
            returned(end, cpu, outcome, len),
            cpu,
            decode(lin, i),
            outcome,
            len,
            holds,
        ));
    }
}

/// T4 for hv's CPUs, next to T7: whenever the components refine `s` with the CPUs' real caches
/// `reads`, as they refine the state after each VMCALL that `handle` runs, hv-spec's T4
/// (`hv_spec::theorems::t4_tlb_safety`) holds with those caches (`with_caches`). A CPU uses only
/// current translations of the partition that it runs, and holds a stale one of another partition
/// only while its flushed generation is behind, so it flushes it before it runs that partition.
pub proof fn lemma_t4<H: Model>(h: &H, s: State, reads: spec_fn(CpuId) -> Set<TlbEntry>)
    requires
        h.refines(s),
        h.caches(s, reads),
    ensures
        t4_tlb_safety(with_caches(s, reads)),
{
    h.lemma_t4(s, reads);
    let w = with_caches(s, reads);
    assert forall|c: CpuId, e: TlbEntry|
        w.cpus.contains_key(c) && #[trigger] w.cpus[c].tlb.contains(e) implies {
        &&& s.cpus.contains_key(c)
        &&& s.cpus[c].tlb.contains(e)
        &&& w.running(c) == s.running(c)
        &&& w.cpus[c].flushed_gen(e.partition) == s.cpus[c].flushed_gen(e.partition)
    } by {
        assert(s.cpus.contains_key(c));
        assert(reads(c).subset_of(s.cpus[c].tlb));
    }
}

/// The root's CPL, which hv-spec reads from SS's attributes in the TLFS segment format at bit 112
/// of SS's value, is 0 exactly when the attributes `ss_attributes` that the root exit loop hands
/// to `handle` have DPL 0: `handle` returns #UD exactly when `lemma_hypercall`'s CPL condition fails.
pub proof fn lemma_cpl(regs: Regs, ss_attributes: u16)
    requires
        regs.contains_key(reg(register_name::SS)),
        abi::field(regs[reg(register_name::SS)] as nat, 112, 0x1_0000) == ss_attributes as nat,
    ensures
        (cpl(regs) == 0) == ((ss_attributes >> 5u16) & 3 == 0),
{
    reveal(cpl);
    let x = regs[reg(register_name::SS)] as nat;
    lemma2_to64();
    lemma_pow2_adds(112, 5);
    lemma_pow2_pos(112);
    let y = x / pow2(112);
    lemma_div_denominator(x as int, pow2(112) as int, 32);
    let k = y / 32;
    lemma_mod_breakdown(y as int, 32, 2048);
    lemma_div_multiples_vanish_fancy(k as int % 2048, y as int % 32, 32);
    lemma_mod_mod(k as int, 4, 512);
    assert(((ss_attributes >> 5u16) & 3) as nat == ss_attributes as nat / 32 % 4) by {
        assert((ss_attributes >> 5u16) & 3 == (ss_attributes / 32) % 4) by (bit_vector);
    }
}

/// Applying `ret` to the root's registers, whose RCX is the VMCALL's control word, past the VMCALL
/// of `len` bytes, is hv-spec's return from the VMCALL.
pub proof fn lemma_return(regs: Regs, rcx: u64, ret: Return, outcome: Outcome, len: nat)
    requires
        regs.contains_key(reg(register_name::RCX)),
        regs[reg(register_name::RCX)] == rcx,
        encodes(ret, rcx, outcome),
    ensures
        applied(regs, ret, len) == abi::vmcall_return(regs, outcome, len),
{
}

/// A VMCALL that ran in state `s` with inputs `i` to `outcome`, which `ret` encodes, to model state
/// `mid`, which is `post` up to pool moves, and wrote its outputs to `out_page`, was handled in `s`
/// with `ret`.
pub(super) proof fn lemma_handled(
    s: State,
    mid: State,
    post: State,
    regs: VmcallRegs,
    i: Inputs,
    outcome: Outcome,
    out_page: Seq<u8>,
    ret: Return,
)
    requires
        i.rcx == regs.rcx,
        i.rdx == regs.rdx,
        i.r8 == regs.r8,
        ran(s, mid, decode(s, i), outcome),
        pool_moves(mid, post),
        wrote(s, i, decode(s, i), outcome, out_page),
        encodes(ret, regs.rcx, outcome),
    ensures
        handled_in(s, post, regs, i.page, out_page, ret),
{
    reveal(handled_in);
}

/// A VMCALL from CPU `cpu` that was handled in the state `lin` that it found, which other CPUs'
/// runs reached from `pre`, to the state `after`, which is `post` or from which other CPUs' runs
/// reach `post`, was handled from `pre` to `post`, with no holds.
pub(super) proof fn lemma_settled(
    pre: State,
    lin: State,
    after: State,
    post: State,
    cpu: CpuId,
    regs: VmcallRegs,
    page: Seq<u8>,
    out_page: Seq<u8>,
    ret: Return,
)
    requires
        runs_settle(pre, lin, cpu),
        handled_in(lin, after, regs, page, out_page, ret),
        after == post || runs_settle(after, post, cpu),
    ensures
        handled(pre, post, cpu, regs, page, out_page, ret, Map::empty()),
{
    reveal(handled);
    assert(Map::<VpIndex, Hold>::empty().dom() =~= Set::empty());
}

/// A VMCALL from CPU `cpu` that was handled in `pre` itself, as the calls that read no VP are,
/// was handled from `pre`, with no holds.
pub(super) proof fn lemma_still(
    pre: State,
    post: State,
    cpu: CpuId,
    regs: VmcallRegs,
    page: Seq<u8>,
    out_page: Seq<u8>,
    ret: Return,
)
    requires
        inv(pre),
        handled_in(pre, post, regs, page, out_page, ret),
    ensures
        handled(pre, post, cpu, regs, page, out_page, ret, model(Holds::empty())),
{
    lemma_runs_settle_refl(pre, cpu);
    lemma_settled(pre, pre, post, post, cpu, regs, page, out_page, ret);
    lemma_no_holds();
}

/// A call that has no holds has none in hv-spec's terms either.
pub(super) proof fn lemma_no_holds()
    ensures
        model(Holds::empty()) == Map::<VpIndex, Hold>::empty(),
{
    assert(model(Holds::empty()) =~= Map::<VpIndex, Hold>::empty());
}

/// A VMCALL from CPU `cpu` that fails the generic checks with `s`, which hv completes with `ret`,
/// which reports `s` and rep start index `reps`, was handled from `pre`, which it leaves as it is,
/// with no holds.
pub(super) proof fn lemma_rejected(
    pre: State,
    cpu: CpuId,
    regs: VmcallRegs,
    page: Seq<u8>,
    out_page: Seq<u8>,
    s: AbiStatus,
    reps: u16,
    ret: Return,
)
    requires
        inv(pre),
        generic_failure(pre, inputs(regs, page)) == Some(s),
        decode::reported_start(regs.rcx as nat) == reps,
        s.0 != status::SUCCESS.0,
        s.0 != status::INSUFFICIENT_MEMORY.0,
        s.0 != status::INSUFFICIENT_BUFFER.0,
        ret == (Return::Complete { rax: ret->rax, fast_out: None }),
        ret->rax as nat == abi::result_value(crate::result::spec::status(s), reps as nat),
    ensures
        handled(pre, pre, cpu, regs, page, out_page, ret, model(Holds::empty())),
{
    let i = inputs(regs, page);
    lemma_malformed(pre, i, s, reps);
    lemma_handled(pre, pre, pre, regs, i, failed(s, reps), out_page, ret);
    lemma_still(pre, pre, cpu, regs, page, out_page, ret);
}

/// A VP call (classes 2 to 4) from CPU `cpu` that ran as `VpCalls::vp_call` says, in a state that
/// other CPUs' runs reached from `pre`, returning `r`, with `input` as hv's copy of its input page
/// and `output` as its output buffer, and that hv completes with `ret`, was handled from `pre` to
/// the components' state after it, with its holds: in one hypercall step with none
/// (`vp_single`), or as a finalized child's AssertVirtualInterrupt (0303h) with them
/// (`vp_scanned`).
pub(super) proof fn lemma_vp_handled(
    pre: State,
    cpu: CpuId,
    regs: VmcallRegs,
    input: Seq<u8>,
    output: Seq<u8>,
    r: VpCallResult,
    ret: Return,
)
    requires
        runs_settle(pre, r.4@, cpu),
        vp_single(cpu, regs, input, output, r) || vp_scanned(cpu, regs, input, output, r),
        ret == (Return::Complete { rax: ret->rax, fast_out: None }),
        ret->rax as nat == abi::result_value(crate::result::spec::status(r.0), 0),
    ensures
        handled(pre, r.2@, cpu, regs, input, output, ret, model(r.6@)),
{
    if vp_scanned(cpu, regs, input, output, r) {
        lemma_vp_scanned(pre, cpu, regs, input, output, r, ret);
    } else {
        lemma_vp_single(pre, cpu, regs, input, output, r, ret);
    }
}

/// `lemma_vp_handled` for a call that ran in one hypercall step, with no holds (`vp_single`). The
/// components' state after a call that found its VP running lags behind the state after it only
/// in the VPs that other CPUs run, so other CPUs' runs reach it from there
/// (`hv_spec::env::proofs::reverse::lemma_runs_lag`).
proof fn lemma_vp_single(
    pre: State,
    cpu: CpuId,
    regs: VmcallRegs,
    input: Seq<u8>,
    output: Seq<u8>,
    r: VpCallResult,
    ret: Return,
)
    requires
        runs_settle(pre, r.4@, cpu),
        vp_single(cpu, regs, input, output, r),
        ret == (Return::Complete { rax: ret->rax, fast_out: None }),
        ret->rax as nat == abi::result_value(crate::result::spec::status(r.0), 0),
    ensures
        handled(pre, r.2@, cpu, regs, input, output, ret, model(r.6@)),
{
    reveal(vp_single);
    let i = choose|i: Inputs|
        {
            &&& i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8
            &&& i.page == input
            &&& simple_ran(r.4@, r.5@, #[trigger] decode(r.4@, i), r.0, r.3@)
            &&& simple_wrote(r.4@, i, decode(r.4@, i), r.0, r.3@, output, r.1 as nat)
        };
    let (lin, after, hc) = (r.4@, r.5@, decode(r.4@, i));
    assert(model(r.6@) =~= Map::<VpIndex, Hold>::empty());
    lemma_simple(lin, after, i, hc, r.0, r.3@, output, r.1 as nat);
    let (mid, outcome) = (simple_mid(lin, hc, r.0, r.3@), simple_outcome(r.0, r.3@));
    lemma_handled(lin, mid, after, regs, i, outcome, output, ret);
    if after != r.2@ {
        lemma_runs_lag(r.2@, after, cpu);
    }
    lemma_settled(pre, lin, after, r.2@, cpu, regs, input, output, ret);
}

/// `lemma_vp_handled` for a finalized child's AssertVirtualInterrupt (0303h) with its holds
/// (`vp_scanned`).
proof fn lemma_vp_scanned(
    pre: State,
    cpu: CpuId,
    regs: VmcallRegs,
    input: Seq<u8>,
    output: Seq<u8>,
    r: VpCallResult,
    ret: Return,
)
    requires
        runs_settle(pre, r.4@, cpu),
        vp_scanned(cpu, regs, input, output, r),
        ret == (Return::Complete { rax: ret->rax, fast_out: None }),
        ret->rax as nat == abi::result_value(crate::result::spec::status(r.0), 0),
    ensures
        handled(pre, r.2@, cpu, regs, input, output, ret, model(r.6@)),
{
    reveal(vp_scanned);
    let i = choose|i: Inputs|
        {
            &&& i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8
            &&& i.page == input
            &&& scan_ran(
                r.4@,
                r.5@,
                r.2@,
                cpu,
                #[trigger] decode(r.4@, i),
                simple_outcome(r.0, r.3@),
                model(r.6@),
            )
            &&& simple_wrote(r.4@, i, decode(r.4@, i), r.0, r.3@, output, r.1 as nat)
        };
    reveal(scan_handled_in);
    assert(scan_handled_in(r.4@, r.5@, r.2@, cpu, regs, input, output, ret, model(r.6@)));
    reveal(handled);
}

/// A simple or malformed call that ran as the call modules say ran as hv-spec says, up to pool
/// moves, and wrote its output as hv-spec encodes it.
pub(super) proof fn lemma_simple(
    pre: State,
    post: State,
    i: Inputs,
    hc: Hypercall,
    s: AbiStatus,
    out: Output,
    page: Seq<u8>,
    length: nat,
)
    requires
        simple_ran(pre, post, hc, s, out),
        simple_wrote(pre, i, hc, s, out, page, length),
    ensures
        ran(pre, simple_mid(pre, hc, s, out), hc, simple_outcome(s, out)),
        pool_moves(simple_mid(pre, hc, s, out), post),
        wrote(pre, i, hc, simple_outcome(s, out), page),
{
    reveal(ran);
    reveal(simple_mid);
    if hc is Malformed {
        lemma_pool_moves_refl(pre);
    }
}

/// A VMCALL that fails the generic checks fails with their status and changes nothing.
pub(super) proof fn lemma_malformed(pre: State, i: Inputs, s: AbiStatus, reps: u16)
    requires
        generic_failure(pre, i) == Some(s),
        decode::reported_start(i.rcx) == reps,
        s.0 != status::SUCCESS.0,
        s.0 != status::INSUFFICIENT_MEMORY.0,
    ensures
        ran(pre, pre, decode(pre, i), failed(s, reps)),
        pool_moves(pre, pre),
        decode(pre, i) is Malformed,
{
    reveal(ran);
    lemma_pool_moves_refl(pre);
}

/// A memory call whose header doesn't decode fails with INVALID_PARAMETER and changes nothing.
pub(super) proof fn lemma_invalid_header(pre: State, i: Inputs, reps: u16)
    requires
        generic_failure(pre, i) is None,
        abi::code(i.rcx) / 0x100 == 1,
        !(decode::memory::decode(i) is Rep),
        abi::rep_start(i.rcx) == reps,
    ensures
        ran(pre, pre, decode(pre, i), failed(status::INVALID_PARAMETER, reps)),
        pool_moves(pre, pre),
        decode(pre, i) is Malformed,
{
    reveal(ran);
    lemma_pool_moves_refl(pre);
}

/// A run of reps that went as the rep loop says is a rep call's execution as hv-spec says, up to
/// pool moves, which wrote the completed reps' output elements as hv-spec encodes them.
pub(super) proof fn lemma_reps(
    pre: State,
    post: State,
    hc: Hypercall,
    call: RepCall,
    input: Seq<u8>,
    pages: (Seq<u8>, Seq<u8>),
    end: u16,
    status: Option<AbiStatus>,
    outs: Seq<Output>,
)
    requires
        hc == (Hypercall::Rep {
            reps: rep::spec::reps(call.reps, input, call.count as nat),
            start: call.start as nat,
        }),
        rep::spec::ran(pre, post, call, input, pages.0, pages.1, end, status, outs),
    ensures
        ran(
            pre,
            rep::spec::reached(pre, call, input, outs, end as nat),
            hc,
            rep_outcome(end, status, outs),
        ),
        pool_moves(rep::spec::reached(pre, call, input, outs, end as nat), post),
        forall|i: Inputs| wrote(pre, i, hc, rep_outcome(end, status, outs), pages.1),
{
    reveal(ran);
}

/// Once a VMCALL passes the generic checks, it decodes as its class decodes it; and a call's
/// form tells whether it is a memory call.
pub(super) proof fn lemma_class(pre: State, i: Inputs)
    requires
        generic_failure(pre, i) is None,
    ensures
        ({
            let code = abi::code(i.rcx);
            &&& code / 0x100 == 0 ==> decode(pre, i) == decode::partition::decode(pre.platform, i)
                && decode::partition::form(code) == decode::form(code)
            &&& code / 0x100 == 1 ==> decode(pre, i) == decode::memory::decode(i)
                && decode::memory::form(code) == decode::form(code)
            &&& code / 0x100 == 5 ==> decode(pre, i) == decode::diag::decode(i)
                && decode::diag::form(code) == decode::form(code)
            &&& decode::form(code) matches Some(f) ==> code / 0x100 <= 5 && (f is Rep <==> code
                / 0x100 == 1)
        }),
{
}

/// DispatchVp is a fast call.
pub(super) proof fn lemma_dispatch_form()
    ensures
        decode::form(hv_abi_verus::vp::call_code::DISPATCH_VP.0 as nat) == Some(decode::Form::Fast),
{
}

/// Shifting a call code right by 8 bits gives its class.
pub(super) proof fn lemma_shift8(c: u16)
    ensures
        (c >> 8u16) as nat == c as nat / 0x100,
{
    assert(c >> 8u16 == c / 0x100) by (bit_vector);
}

} // verus!
