// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a call checks of the state is what hv's partition-table lock guards. So a call that hv-spec
//! allows in the lock holder's view, it allows in the machine's state, too, with the same outcome
//! (`lemma_call_allowed`), and the machine can take the step that T7 has the holder take. DeleteVp
//! and SetVpState also need the VP that they name idle (`held_vp`). They hold its slot, and only a
//! dispatch that holds it runs the VP.
use vstd::prelude::*;

use super::calls::*;
use super::*;
use crate::abi::explain::frame_unusable;
use crate::hypercall::memory::{in_page, withdraw_valid};
use crate::hypercall::partition::property_valid;
use crate::hypercall::rep::{after_reps, rep_effect, rep_output, rep_valid, reps_succeed};
use crate::hypercall::vp::values_valid;
use crate::hypercall::{hypercall, output, rep_explains, returned, root_caller};

verus! {

/// The VP of a finalized child that call `call` changes, of the calls that need the lock:
/// DeleteVp's and SetVpState's. The call holds the VP's slot, so that no dispatch runs the VP
/// meanwhile.
pub open spec fn held_vp(call: Hypercall) -> Option<VpRef> {
    match call {
        Hypercall::Simple { call: Call::DeleteVp { vp } } => Some(vp),
        Hypercall::Simple { call: Call::SetVpState { vp, .. } } => Some(vp),
        _ => None,
    }
}

/// States that are alike have the same run pages.
proof fn lemma_run_pages_alike(s: State, t: State, f: Frame)
    requires
        guarded_alike(s, t),
    ensures
        s.in_run_page(f) == t.in_run_page(f),
{
    if s.in_run_page(f) {
        let v = choose|v: VpRef| s.has_vp(v) && #[trigger] s.vp(v).run_page.contains(f);
        assert(vp_alike(s.vp(v), t.vp(v)));
        assert(t.has_vp(v) && t.vp(v).run_page.contains(f));
    }
    if t.in_run_page(f) {
        let v = choose|v: VpRef| t.has_vp(v) && #[trigger] t.vp(v).run_page.contains(f);
        assert(vp_alike(s.vp(v), t.vp(v)));
        assert(s.has_vp(v) && s.vp(v).run_page.contains(f));
    }
}

/// A rep that's valid in one state is valid in every state that's alike it.
#[verifier::spinoff_prover]
proof fn lemma_rep_valid_alike(s: State, t: State, r: Rep)
    requires
        guarded_alike(s, t),
        rep_valid(s, r),
    ensures
        rep_valid(t, r),
{
    assert forall|f: Frame| #[trigger] t.in_run_page(f) implies s.in_run_page(f) by {
        lemma_run_pages_alike(s, t, f);
    }
    match r {
        Rep::Deposit { .. } => {},
        Rep::Withdraw => {
            let f = choose|f: Frame| withdraw_valid(s, f);
            assert(withdraw_valid(t, f));
        },
        Rep::MapGpa { partition: p, .. }
        | Rep::UnmapGpa { partition: p, .. }
        | Rep::ProtectGpa { partition: p, .. }
        | Rep::QueryGpa { partition: p, .. } => {
            assert(partition_alike(p, s.partitions[p], t.partitions[p]));
        },
    }
}

/// A status that says why a rep isn't valid in one state says it in every state that's alike it.
#[verifier::spinoff_prover]
proof fn lemma_rep_explains_alike(s: State, t: State, r: Rep, code: nat)
    requires
        guarded_alike(s, t),
        rep_explains(s, r, code),
    ensures
        rep_explains(t, r, code),
{
    reveal(rep_explains);
    assert forall|f: Frame| #[trigger] frame_unusable(s, f, code) implies frame_unusable(
        t,
        f,
        code,
    ) by {
        lemma_run_pages_alike(s, t, f);
    }
    let p = match r {
        Rep::Deposit { .. } | Rep::Withdraw => ROOT,
        Rep::MapGpa { partition, .. } => partition,
        Rep::UnmapGpa { partition, .. } => partition,
        Rep::ProtectGpa { partition, .. } => partition,
        Rep::QueryGpa { partition, .. } => partition,
    };
    if s.partitions.contains_key(p) {
        assert(partition_alike(p, s.partitions[p], t.partitions[p]));
    }
    match r {
        Rep::Withdraw => {
            assert forall|f: Frame| !#[trigger] withdraw_valid(t, f) by {
                assert(!withdraw_valid(s, f));
            }
        },
        Rep::MapGpa { gfn, frame, large, .. } => {
            if large && s.is_child(p) && exists|x: Gfn| #[trigger]
                s.aspace(p).contains_key(x) && in_page(gfn, x) {
                let x = choose|x: Gfn| #[trigger] s.aspace(p).contains_key(x) && in_page(gfn, x);
                assert(t.aspace(p).contains_key(x) && in_page(gfn, x));
            }
            if large && exists|h: Frame| #[trigger]
                in_page(frame, h) && frame_unusable(s, h, code) {
                let h = choose|h: Frame| #[trigger] in_page(frame, h) && frame_unusable(s, h, code);
                assert(in_page(frame, h) && frame_unusable(t, h, code));
            }
        },
        _ => {},
    }
}

/// Reps that succeed one after the other in one state do in every state that's alike it, with the
/// same outputs.
proof fn lemma_reps_allowed(
    s: State,
    t: State,
    reps: Seq<Rep>,
    outs: Seq<Output>,
    from: nat,
    to: nat,
)
    requires
        guarded_alike(s, t),
        s.partitions.contains_key(ROOT),
        reps_succeed(s, reps, outs, from, to),
    ensures
        reps_succeed(t, reps, outs, from, to),
    decreases to - from,
{
    if from < to {
        let r = reps[from as int];
        if r is Withdraw {
            assert(withdraw_valid(t, outs[0]->frame));
        } else {
            lemma_rep_valid_alike(s, t, r);
            if let Rep::QueryGpa { partition: p, .. } = r {
                assert(partition_alike(p, s.partitions[p], t.partitions[p]));
            }
            assert(rep_output(s, r) == rep_output(t, r));
        }
        lemma_rep_alike(s, t, r, outs[0]);
        lemma_reps_allowed(
            rep_effect(s, r, outs[0]),
            rep_effect(t, r, outs[0]),
            reps,
            outs.drop_first(),
            from + 1,
            to,
        );
    }
}

/// A valid call that needs the lock is valid in every state that's alike, with the same outputs, if
/// the VP that it holds is idle there. Of that VP, it reads only the CPUID table besides.
#[verifier::spinoff_prover]
proof fn lemma_valid_alike(s: State, t: State, call: Call, out: Output)
    requires
        guarded_alike(s, t),
        call_needs_lock(s, call),
        valid(s, call),
        output(s, call, out),
        held_vp(Hypercall::Simple { call }) matches Some(v) ==> t.vp(v).run is Idle,
    ensures
        valid(t, call),
        output(t, call, out),
{
    match call {
        Call::CreateVp { vp, run_page } => {
            assert forall|f: Frame| #[trigger] run_page.contains(f) implies t.frames.contains_key(f)
                && t.frames[f] is Root && !t.in_run_page(f) by {
                lemma_run_pages_alike(s, t, f);
            }
        },
        Call::DeleteVp { vp } | Call::SetVpState { vp, .. } => {
            let p = vp.partition;
            reveal(values_valid);
            assert(partition_alike(p, s.partitions[p], t.partitions[p]));
            assert(vp_alike(s.vp(vp), t.vp(vp)));
        },
        Call::DeletePartition { partition: p } => {
            assert(partition_alike(p, s.partitions[p], t.partitions[p]));
        },
        Call::SetProperty { partition: p, .. } => {
            reveal(property_valid);
            assert(partition_alike(p, s.partitions[p], t.partitions[p]));
        },
        _ => {},
    }
}

/// A call that needs the lock, which takes the system from `s` to `s2`, takes it from every state
/// `t` that's alike `s` to some `t2`, with the same outcome, and `t2` is alike `s2`. CPU `cpu` has
/// to be in its root VP at CPL 0 there, too, and the VP that the call holds has to be idle.
#[verifier::spinoff_prover]
pub proof fn lemma_call_allowed(
    s: State,
    s2: State,
    t: State,
    cpu: CpuId,
    call: Hypercall,
    outcome: Outcome,
    len: nat,
) -> (t2: State)
    requires
        inv(s),
        inv(t),
        guarded_alike(s, t),
        hypercall(s, s2, cpu, call, outcome, len),
        needs_lock(s, Step::Hypercall { cpu, call, outcome, len }),
        root_caller(t, cpu),
        held_vp(call) matches Some(v) ==> t.vp(v).run is Idle,
    ensures
        hypercall(t, t2, cpu, call, outcome, len),
        guarded_alike(s2, t2),
{
    lemma_running(s, cpu);
    let t2 = match call {
        Hypercall::Simple { call } => {
            let out = outcome.out[0];
            lemma_valid_alike(s, t, call, out);
            returned(effect(t, cpu, call, out, len), cpu, outcome, len)
        },
        Hypercall::Rep { reps, start } => {
            let (outs, end) = (outcome.out, outcome.reps);
            lemma_reps_allowed(s, t, reps, outs, start, end);
            lemma_reps_alike(s, t, reps, outs, start, end);
            let (a, b) = (
                after_reps(s, reps, outs, start, end),
                after_reps(t, reps, outs, start, end),
            );
            if end < reps.len() {
                let r = reps[end as int];
                match outcome.status {
                    Some(Status::Invalid { code }) => {
                        lemma_rep_explains_alike(a, b, r, code);
                        if rep_valid(b, r) {
                            lemma_alike_sym(a, b);
                            lemma_rep_valid_alike(b, a, r);
                        }
                    },
                    Some(Status::InsufficientMemory) => lemma_rep_valid_alike(a, b, r),
                    _ => {},
                }
            }
            returned(b, cpu, outcome, len)
        },
        Hypercall::Malformed { .. } => returned(t, cpu, outcome, len),
    };
    lemma_call_alike(s, s2, t, t2, cpu, call, outcome, len);
    t2
}

} // verus!
