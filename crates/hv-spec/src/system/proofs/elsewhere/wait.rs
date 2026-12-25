// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-spec never gets stuck at a child's flush (`exit::flush`): whatever the flush's targets do, there are
//! steps from elsewhere after which it can complete. Each target that a CPU still runs returns to its root
//! (`exit::Exit::Yield`), which hv-spec always allows. That those are the steps that hv's wait saw isn't
//! said here.
use vstd::prelude::*;

use crate::exit::flush::flushed;
use crate::exit::{Exit, ExitInfo, to_root};
use crate::invariant::*;
use crate::prim::*;
use crate::state::proofs::lemma_running;
use crate::state::*;
use crate::system::proofs::lemma_next;
use crate::system::*;

verus! {

/// The targets that the flush of VP `v` of partition `part` still waits for (`exit::flush::flushed`).
pub open spec fn waiting(part: Partition, v: VpIndex) -> Set<VpIndex> {
    part.flushes[v].targets.filter(
        |t: VpIndex|
            part.vps.contains_key(t) && part.vps[t].run is Running && !part.flushes.contains_key(t),
    )
}

/// `t` keeps the child VP on CPU `cpu` of `s` as it is, with the flush that it waits for.
pub open spec fn unmoved(s: State, t: State, cpu: CpuId) -> bool {
    let v = s.running(cpu);
    &&& t.cpus.contains_key(cpu) && t.cpus[cpu] == s.cpus[cpu]
    &&& t.vp(v) == s.vp(v)
    &&& t.partitions[v.partition].flushes == s.partitions[v.partition].flushes
}

/// A target that a flush waits for, `t`, returns to its root, in one step of its own CPU, to the state
/// returned: then the flush waits for the others alone.
#[verifier::spinoff_prover]
proof fn lemma_yields(s: State, cpu: CpuId, t: VpIndex) -> (r: (Step, State))
    requires
        inv(s),
        s.cpus.contains_key(cpu),
        s.cpus[cpu].mode is Child,
        waits(s, s.running(cpu)),
        waiting(s.partitions[s.running(cpu).partition], s.running(cpu).index).contains(t),
    ensures
        inv(r.1),
        next(s, r.1, r.0),
        elsewhere(r.0, cpu),
        unmoved(s, r.1, cpu),
        waiting(r.1.partitions[s.running(cpu).partition], s.running(cpu).index) == waiting(
            s.partitions[s.running(cpu).partition],
            s.running(cpu).index,
        ).remove(t),
{
    let v = s.running(cpu);
    let part = s.partitions[v.partition];
    let w = VpRef { partition: v.partition, index: t };
    lemma_running(s, cpu);
    assert(s.has_vp(w) && s.vp(w).run is Running);
    let c = s.vp(w).run->cpu;
    let info: ExitInfo = arbitrary();
    let step = Step::Exit { cpu: c, exit: Exit::Yield, info };
    let mid = to_root(s, c, Exit::Yield, info);
    assert(next(s, mid, step));
    lemma_next(s, mid, step);
    assert(waiting(mid.partitions[v.partition], v.index) =~= waiting(part, v.index).remove(t));
    (step, mid)
}

/// From a state `s` in which the child VP on CPU `cpu` waits for its flush's targets, hv-spec has steps from
/// elsewhere (`system::elsewhere`) to a state in which the flush can complete. They keep the VP and its
/// flush as they are.
pub proof fn lemma_wait_ends(s: State, cpu: CpuId) -> (r: (Seq<Step>, State))
    requires
        inv(s),
        s.cpus.contains_key(cpu),
        s.cpus[cpu].mode is Child,
        waits(s, s.running(cpu)),
    ensures
        runs(s, r.0, r.1),
        forall|i: int| 0 <= i < r.0.len() ==> elsewhere(#[trigger] r.0[i], cpu),
        flushed(r.1.partitions[s.running(cpu).partition], s.running(cpu).index),
        unmoved(s, r.1, cpu),
    decreases waiting(s.partitions[s.running(cpu).partition], s.running(cpu).index).len(),
{
    let v = s.running(cpu);
    let part = s.partitions[v.partition];
    let left = waiting(part, v.index);
    if left.is_empty() {
        assert forall|t: VpIndex| #[trigger] part.flushes[v.index].targets.contains(t) implies {
            ||| !part.vps.contains_key(t)
            ||| part.vps[t].run is Idle
            ||| part.flushes.contains_key(t)
        } by {
            assert(!left.contains(t));
        }
        (Seq::empty(), s)
    } else {
        let t = left.choose();
        assert(left.contains(t));
        let (step, mid) = lemma_yields(s, cpu, t);
        let (others, end) = lemma_wait_ends(mid, cpu);
        let steps = seq![step] + others;
        assert(steps.drop_first() =~= others);
        assert(steps[0] == step);
        assert(next(s, mid, steps[0]) && runs(mid, steps.drop_first(), end));
        assert forall|i: int| 0 <= i < steps.len() implies elsewhere(#[trigger] steps[i], cpu) by {
            if i > 0 {
                assert(steps[i] == others[i - 1]);
            }
        }
        (steps, end)
    }
}

} // verus!
