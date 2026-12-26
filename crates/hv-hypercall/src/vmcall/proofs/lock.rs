// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VMCALL as T4's induction takes it (docs/composition.md, "T4 for the caches that the CPUs
//! really hold"). `handle` runs it under the partition table's lock, on the table's own view, while
//! the other CPUs run children. In what the lock guards (hv-spec's `system::lock`), that view and
//! the machine's state agree when the call starts. `lemma_alike` shows from `handle`'s contract that
//! they agree again when it has ended.

use hv_spec::abi::decode::{Inputs, decode};
use hv_spec::env::pool_moves;
use hv_spec::env::proofs::lemma_pool_moves_inv;
use hv_spec::env::proofs::returned::lemma_runs_returned;
use hv_spec::hypercall::interrupt::scan::Hold;
use hv_spec::hypercall::interrupt::scan::spec::execution;
use hv_spec::hypercall::proofs::{lemma_effect, lemma_hypercall as lemma_hypercall_inv};
use hv_spec::hypercall::rep::proofs::lemma_reps;
use hv_spec::hypercall::{Hypercall, Outcome, Status, effect, hypercall, returned, root_caller};
use hv_spec::invariant::inv;
use hv_spec::prim::{CpuId, ROOT, VpIndex, VpRef};
use hv_spec::state::State;
use hv_spec::state::proofs::{lemma_running, lemma_vp_update};
use hv_spec::system::Step;
use hv_spec::system::lock::proofs::allowed::{held_vp, lemma_call_allowed};
use hv_spec::system::lock::proofs::calls::{
    lemma_alike_sym, lemma_settle_alike, lemma_vmcall_alike,
};
use hv_spec::system::lock::proofs::{lemma_alike_trans, lemma_vp_alike};
use hv_spec::system::lock::{guarded_alike, needs_lock, runs_settle};
use vstd::prelude::*;

use super::super::spec::{encodes, handled, handled_in, ran, scan_handled_in, scan_ran, wrote};
use super::super::{Return, VmcallRegs};
use super::lemma_hypercall;

verus! {

/// The machine's own part of CPU `cpu`'s VMCALL `hc` with `outcome`, from its state `s` to `t`. A
/// call that can change what the lock guards (`needs_lock`) is hv-spec's step for it, which only
/// the lock's holder takes. Any other call is steps that need no lock, such as the visits of a
/// finalized child's AssertVirtualInterrupt (0303h).
pub open spec fn took(
    s: State,
    t: State,
    cpu: CpuId,
    hc: Hypercall,
    outcome: Outcome,
    len: nat,
) -> bool {
    if needs_lock(s, Step::Hypercall { cpu, call: hc, outcome, len }) {
        hypercall(s, t, cpu, hc, outcome, len)
    } else {
        guarded_alike(s, t) && inv(t)
    }
}

/// CPU `cpu`'s VMCALL `hc` with `outcome`, which left the table's view `post`, fits the machine's
/// state `s`. The machine can take its part (`took`), if `cpu` runs the root at CPL 0 in `s`, too,
/// and the VP whose slot a DeleteVp or a SetVpState holds is idle there (`held_vp`). And whatever
/// state that part leads to, the call's pool moves lead on from there to one that's alike `post`.
/// So where the call needs the lock, all of the machine's part is a run of hv-spec's steps
/// (`hv_spec::env::proofs::lemma_pool_moves_run`).
pub open spec fn fits(
    s: State,
    post: State,
    cpu: CpuId,
    hc: Hypercall,
    outcome: Outcome,
    len: nat,
) -> bool {
    &&& root_caller(s, cpu) && (held_vp(hc) matches Some(v) ==> s.vp(v).run is Idle) ==> exists|
        t: State,
    | #[trigger]
        took(s, t, cpu, hc, outcome, len)
    &&& forall|t: State| #[trigger]
        took(s, t, cpu, hc, outcome, len) ==> {
            let u = State { frames: post.frames, ..t };
            pool_moves(t, u) && guarded_alike(post, u) && inv(u)
        }
}

/// The root's VMCALL from CPU `cpu`, which `handle` ran from `view` to `post`, keeps the machine's
/// state alike the table's view: from any state `s` of the machine that's alike `view`, its part of
/// the call leads to one that's alike `post` (`fits`). The call and its outcome are T7's
/// (`lemma_t7`): the call that hv-spec decodes in the state `lin` that it found, and an outcome that
/// `ret` encodes, with which hv-spec takes the call from there. `post` keeps hv-spec's invariant,
/// which the next call's contract asks for.
pub proof fn lemma_alike(
    view: State,
    post: State,
    cpu: CpuId,
    regs: VmcallRegs,
    page: Seq<u8>,
    out_page: Seq<u8>,
    ret: Return,
    len: nat,
    holds: Map<VpIndex, Hold>,
    s: State,
) -> (r: (State, Inputs, Outcome))
    requires
        handled(view, post, cpu, regs, page, out_page, ret, holds),
        root_caller(view, cpu),
        guarded_alike(view, s),
        inv(s),
    ensures
        ({
            let (lin, i, outcome) = r;
            &&& runs_settle(view, lin, cpu)
            &&& i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8 && i.page == page
            &&& encodes(ret, regs.rcx, outcome)
            &&& {
                ||| exists|m: State| #[trigger] hypercall(lin, m, cpu, decode(lin, i), outcome, len)
                ||| exists|e: State| #[trigger]
                    execution(lin, e, cpu, decode(lin, i), outcome, len, holds)
            }
            &&& fits(s, post, cpu, decode(lin, i), outcome, len)
        }),
        inv(post),
        post.cpus.dom() == view.cpus.dom(),
{
    reveal(handled);
    if holds.dom().is_empty() && exists|lin: State, after: State|
        {
            &&& runs_settle(view, lin, cpu)
            &&& #[trigger] handled_in(lin, after, regs, page, out_page, ret)
            &&& after == post || runs_settle(after, post, cpu)
        } {
        let (lin, after) = choose|lin: State, after: State|
            {
                &&& runs_settle(view, lin, cpu)
                &&& #[trigger] handled_in(lin, after, regs, page, out_page, ret)
                &&& after == post || runs_settle(after, post, cpu)
            };
        let (i, outcome) = lemma_alike_step(
            view,
            lin,
            after,
            post,
            cpu,
            regs,
            page,
            out_page,
            ret,
            len,
            s,
        );
        (lin, i, outcome)
    } else {
        let (lin, end) = choose|lin: State, end: State|
            {
                &&& runs_settle(view, lin, cpu)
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
        let (i, outcome) = lemma_alike_scan(
            view,
            lin,
            end,
            post,
            cpu,
            regs,
            page,
            out_page,
            ret,
            len,
            holds,
            s,
        );
        (lin, i, outcome)
    }
}

/// A call keeps hv-spec's invariant, and the CPUs, before hv returns to the root, too.
proof fn lemma_ran_inv(pre: State, post: State, cpu: CpuId, hc: Hypercall, outcome: Outcome)
    requires
        inv(pre),
        root_caller(pre, cpu),
        ran(pre, post, hc, outcome),
    ensures
        inv(post),
        post.cpus.dom() == pre.cpus.dom(),
{
    reveal(ran);
    match hc {
        Hypercall::Simple { call } => {
            if outcome.status == Some(Status::Success) {
                let out = outcome.out[0];
                assert(effect(pre, 0, call, out, 0) == effect(pre, cpu, call, out, 0));
                lemma_effect(pre, cpu, call, out, 0);
            }
        },
        Hypercall::Rep { reps, start } => lemma_reps(pre, reps, outcome.out, start, outcome.reps),
        Hypercall::Malformed { .. } => {},
    }
}

/// `lemma_alike` for a call that ran in one step, with no holds, from the state `lin` that it found
/// to `after` (`handled_in`).
proof fn lemma_alike_step(
    view: State,
    lin: State,
    after: State,
    post: State,
    cpu: CpuId,
    regs: VmcallRegs,
    page: Seq<u8>,
    out_page: Seq<u8>,
    ret: Return,
    len: nat,
    s: State,
) -> (r: (Inputs, Outcome))
    requires
        root_caller(view, cpu),
        guarded_alike(view, s),
        inv(s),
        runs_settle(view, lin, cpu),
        handled_in(lin, after, regs, page, out_page, ret),
        after == post || runs_settle(after, post, cpu),
    ensures
        ({
            let (i, outcome) = r;
            &&& i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8 && i.page == page
            &&& encodes(ret, regs.rcx, outcome)
            &&& exists|m: State| #[trigger] hypercall(lin, m, cpu, decode(lin, i), outcome, len)
            &&& fits(s, post, cpu, decode(lin, i), outcome, len)
        }),
        inv(post),
        post.cpus.dom() == view.cpus.dom(),
{
    reveal(handled_in);
    let (i, outcome, mid) = choose|i: Inputs, outcome: Outcome, mid: State|
        {
            &&& i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8 && i.page == page
            &&& #[trigger] ran(lin, mid, decode(lin, i), outcome)
            &&& pool_moves(mid, after)
            &&& wrote(lin, i, decode(lin, i), outcome, out_page)
            &&& encodes(ret, regs.rcx, outcome)
        };
    let hc = decode(lin, i);
    // T7's states, once hv has returned to the root.
    let m = returned(mid, cpu, outcome, len);
    let a = returned(after, cpu, outcome, len);
    let b = returned(post, cpu, outcome, len);
    lemma_hypercall(lin, mid, after, cpu, hc, outcome, len);
    lemma_hypercall_inv(lin, m, cpu, hc, outcome, len);
    lemma_pool_moves_inv(m, a);
    lemma_runs_returned(after, post, cpu, outcome, len);
    lemma_ran_inv(lin, mid, cpu, hc, outcome);
    lemma_pool_moves_inv(mid, after);
    // The return changes only the root VP's registers, which the lock doesn't guard.
    let root = VpRef { partition: ROOT, index: cpu };
    lemma_running(post, cpu);
    lemma_vp_alike(post, root, b.vp(root));
    lemma_settle_alike(view, lin, cpu);
    lemma_alike_sym(view, lin);
    lemma_alike_trans(lin, view, s);
    let step = Step::Hypercall { cpu, call: hc, outcome, len };
    assert(needs_lock(lin, step) == needs_lock(s, step));
    if !needs_lock(s, step) {
        assert(took(s, s, cpu, hc, outcome, len));
    } else if root_caller(s, cpu) && (held_vp(hc) matches Some(v) ==> s.vp(v).run is Idle) {
        let t = lemma_call_allowed(lin, m, s, cpu, hc, outcome, len);
        assert(took(s, t, cpu, hc, outcome, len));
    }
    assert forall|t: State| #[trigger] took(s, t, cpu, hc, outcome, len) implies {
        let u = State { frames: post.frames, ..t };
        pool_moves(t, u) && guarded_alike(post, u) && inv(u)
    } by {
        lemma_vmcall_alike(view, lin, m, a, b, s, t, cpu, hc, outcome, len);
        lemma_alike_trans(post, b, State { frames: post.frames, ..t });
    }
    (i, outcome)
}

/// `lemma_alike` for a finalized child's AssertVirtualInterrupt (0303h), with its holds
/// (`scan_handled_in`). The call changes nothing that the lock guards.
proof fn lemma_alike_scan(
    view: State,
    lin: State,
    end: State,
    post: State,
    cpu: CpuId,
    regs: VmcallRegs,
    page: Seq<u8>,
    out_page: Seq<u8>,
    ret: Return,
    len: nat,
    holds: Map<VpIndex, Hold>,
    s: State,
) -> (r: (Inputs, Outcome))
    requires
        root_caller(view, cpu),
        guarded_alike(view, s),
        inv(s),
        runs_settle(view, lin, cpu),
        scan_handled_in(lin, end, post, cpu, regs, page, out_page, ret, holds),
    ensures
        ({
            let (i, outcome) = r;
            &&& i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8 && i.page == page
            &&& encodes(ret, regs.rcx, outcome)
            &&& exists|e: State| #[trigger]
                execution(lin, e, cpu, decode(lin, i), outcome, len, holds)
            &&& fits(s, post, cpu, decode(lin, i), outcome, len)
        }),
        inv(post),
        post.cpus.dom() == view.cpus.dom(),
{
    reveal(scan_handled_in);
    let (i, outcome) = choose|i: Inputs, outcome: Outcome|
        {
            &&& i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8 && i.page == page
            &&& #[trigger] scan_ran(lin, end, post, cpu, decode(lin, i), outcome, holds)
            &&& wrote(lin, i, decode(lin, i), outcome, out_page)
            &&& encodes(ret, regs.rcx, outcome)
        };
    let hc = decode(lin, i);
    let e = returned(end, cpu, outcome, len);
    let b = returned(post, cpu, outcome, len);
    assert(root_caller(lin, cpu));
    assert(execution(lin, e, cpu, hc, outcome, len, holds));
    // T7 has the invariant after the return, which changes only the root VP's registers.
    let root = VpRef { partition: ROOT, index: cpu };
    lemma_running(lin, cpu);
    lemma_vp_update(b, root, post.vp(root));
    assert(b.with_vp(root, post.vp(root)) == post) by {
        let c = b.with_vp(root, post.vp(root));
        assert(c.partitions[ROOT].vps =~= post.partitions[ROOT].vps);
        assert(c.partitions =~= post.partitions);
    }
    lemma_settle_alike(view, lin, cpu);
    lemma_alike_sym(view, lin);
    lemma_alike_sym(lin, post);
    lemma_alike_trans(post, lin, view);
    lemma_alike_trans(post, view, s);
    assert(!needs_lock(s, Step::Hypercall { cpu, call: hc, outcome, len })) by {
        reveal(execution);
    }
    assert(took(s, s, cpu, hc, outcome, len));
    assert forall|t: State| #[trigger] took(s, t, cpu, hc, outcome, len) implies {
        let u = State { frames: post.frames, ..t };
        pool_moves(t, u) && guarded_alike(post, u) && inv(u)
    } by {
        lemma_alike_trans(post, s, t);
        assert(State { frames: post.frames, ..t } == t);
    }
    (i, outcome)
}

} // verus!
