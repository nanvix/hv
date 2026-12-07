// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::invariant::*;
use crate::state::proofs::*;
use crate::system::*;

verus! {

pub proof fn lemma_run(pre: State, post: State, cpu: CpuId, regs: Regs)
    requires
        inv(pre),
        run(pre, post, cpu, regs),
    ensures
        inv(post),
{
    lemma_running(pre, cpu);
    lemma_vp_update(pre, pre.running(cpu), Vp { regs, ..pre.vp(pre.running(cpu)) });
}

pub proof fn lemma_tlb_fill(pre: State, post: State, cpu: CpuId, gfn: Gfn)
    requires
        inv(pre),
        tlb_fill(pre, post, cpu, gfn),
    ensures
        inv(post),
{
    assert(post.cpus.dom() =~= pre.cpus.dom());
    assert forall|c: CpuId, p: PartitionId|
        post.cpus.contains_key(c) implies #[trigger] post.cpus[c].flushed_gen(p)
        == pre.cpus[c].flushed_gen(p) by {}
    lemma_running(pre, cpu);
    assert forall|c: CpuId, e: TlbEntry|
        post.cpus.contains_key(c) && #[trigger] post.cpus[c].tlb.contains(
            e,
        ) implies pre.partitions.contains_key(e.partition) by {
        if !pre.cpus[c].tlb.contains(e) {
            assert(e.partition == pre.running(cpu).partition);
        }
    }
    lemma_cpus_update(pre, post.cpus);
}

pub proof fn lemma_tlb_evict(pre: State, post: State, cpu: CpuId, e: TlbEntry)
    requires
        inv(pre),
        tlb_evict(pre, post, cpu, e),
    ensures
        inv(post),
{
    assert(post.cpus.dom() =~= pre.cpus.dom());
    assert forall|c: CpuId, p: PartitionId|
        post.cpus.contains_key(c) implies #[trigger] post.cpus[c].flushed_gen(p)
        == pre.cpus[c].flushed_gen(p) by {}
    assert forall|c: CpuId, x: TlbEntry|
        post.cpus.contains_key(c) && #[trigger] post.cpus[c].tlb.contains(
            x,
        ) implies pre.partitions.contains_key(x.partition) by {
        assert(pre.cpus[c].tlb.contains(x));
    }
    lemma_cpus_update(pre, post.cpus);
}

pub proof fn lemma_flush(pre: State, post: State, cpu: CpuId, p: PartitionId)
    requires
        inv(pre),
        flush(pre, post, cpu, p),
    ensures
        inv(post),
{
    assert(post.cpus.dom() =~= pre.cpus.dom());
    assert forall|c: CpuId, q: PartitionId|
        post.cpus.contains_key(c) implies #[trigger] post.cpus[c].flushed_gen(q)
        <= pre.last_gen by {
        assert(pre.cpus[c].flushed_gen(q) <= pre.last_gen);
    }
    assert forall|c: CpuId, e: TlbEntry|
        post.cpus.contains_key(c) && #[trigger] post.cpus[c].tlb.contains(
            e,
        ) implies pre.partitions.contains_key(e.partition) by {
        assert(pre.cpus[c].tlb.contains(e));
    }
    lemma_cpus_update(pre, post.cpus);
}

pub proof fn lemma_iotlb_fill(pre: State, post: State, d: DomainId, gfn: Gfn)
    requires
        inv(pre),
        iotlb_fill(pre, post, d, gfn),
    ensures
        inv(post),
{
}

pub proof fn lemma_iotlb_evict(pre: State, post: State, e: IotlbEntry)
    requires
        inv(pre),
        iotlb_evict(pre, post, e),
    ensures
        inv(post),
{
}

/// A new pending event with a permitted source preserves the invariant.
proof fn lemma_pend(s: State, v: VpRef, e: Event)
    requires
        inv(s),
        s.has_vp(v),
        s.permitted_source(v, e.source),
    ensures
        inv(pend(s, v, e)),
{
    lemma_vp_update(s, v, Vp { events: s.vp(v).events.insert(e), ..s.vp(v) });
}

pub proof fn lemma_device_interrupt(pre: State, post: State, r: IrqRoute)
    requires
        inv(pre),
        device_interrupt(pre, post, r),
    ensures
        inv(post),
{
    lemma_pend(
        pre,
        r.target,
        Event { source: IrqSource::Device { device: r.device }, vector: r.vector },
    );
}

pub proof fn lemma_platform_nmi(pre: State, post: State, cpu: CpuId)
    requires
        inv(pre),
        platform_nmi(pre, post, cpu),
    ensures
        inv(post),
{
    lemma_pend(
        pre,
        VpRef { partition: ROOT, index: cpu },
        Event { source: IrqSource::Platform, vector: 2 },
    );
}

pub proof fn lemma_ipi(pre: State, post: State, cpu: CpuId, target: VpRef, vector: nat)
    requires
        inv(pre),
        ipi(pre, post, cpu, target, vector),
    ensures
        inv(post),
{
    lemma_deliver(pre, target, Event { source: IrqSource::Vp { from: pre.running(cpu) }, vector });
}

/// A delivery keeps the invariant: a latch keeps some of the VP's events and may add `e`.
proof fn lemma_deliver(s: State, v: VpRef, e: Event)
    requires
        inv(s),
        s.has_vp(v),
        s.permitted_source(v, e.source),
    ensures
        inv(deliver(s, v, e)),
{
    if crate::exit::is_signal(e) {
        let events = latch(s.vp(v).events, e);
        assert forall|f: Event| #[trigger] events.contains(f) implies s.permitted_source(
            v,
            f.source,
        ) by {
            if f != e {
                assert(s.vp(v).events.contains(f));
            }
        }
        lemma_vp_update(s, v, Vp { events, ..s.vp(v) });
    } else {
        lemma_pend(s, v, e);
    }
}

pub proof fn lemma_pool_take(pre: State, post: State, p: PartitionId, f: Frame)
    requires
        inv(pre),
        pool_take(pre, post, p, f),
    ensures
        inv(post),
{
    assert(post.frames.dom() =~= pre.frames.dom());
    lemma_pool_update(pre, post.frames);
}

pub proof fn lemma_pool_release(pre: State, post: State, f: Frame)
    requires
        inv(pre),
        pool_release(pre, post, f),
    ensures
        inv(post),
{
    assert(post.frames.dom() =~= pre.frames.dom());
    lemma_pool_update(pre, post.frames);
}

/// Invalidating a partition preserves the invariant: its translations stay, the CPUs that run it
/// flush to its new generation, and the others are behind it.
pub proof fn lemma_invalidate(pre: State, post: State, p: PartitionId)
    requires
        inv(pre),
        invalidate(pre, post, p),
    ensures
        inv(post),
{
    assert(post.partitions.dom() =~= pre.partitions.dom());
    assert(post.cpus.dom() =~= pre.cpus.dom());
    assert(post.frames == pre.frames && post.domains == pre.domains && post.devices == pre.devices);
    lemma_shared_kept(pre, post);
    crate::hypercall::memory::proofs::lemma_children_kept(pre, post);
    // The VPs are unchanged, and so are their run pages and pending events.
    assert forall|v: VpRef, f: Frame|
        post.has_vp(v) && #[trigger] post.vp(v).run_page.contains(
            f,
        ) implies post.frames.contains_key(f) && post.frames[f] is Root by {
        assert(post.vp(v) == pre.vp(v));
        assert(pre.has_vp(v) && pre.vp(v).run_page.contains(f));
    }
    assert forall|v: VpRef, e: Event|
        post.has_vp(v) && #[trigger] post.vp(v).events.contains(e) implies post.permitted_source(
        v,
        e.source,
    ) by {
        assert(post.vp(v) == pre.vp(v));
        assert(pre.has_vp(v) && pre.vp(v).events.contains(e));
    }
    assert forall|c: CpuId, q: PartitionId|
        post.cpus.contains_key(c) implies #[trigger] post.cpus[c].flushed_gen(q)
        <= post.last_gen by {
        assert(pre.cpus[c].flushed_gen(q) <= pre.last_gen);
    }
}

/// Pool moves preserve the invariant.
pub proof fn lemma_pool_moves_inv(pre: State, post: State)
    requires
        inv(pre),
        pool_moves(pre, post),
    ensures
        inv(post),
{
    lemma_pool_update(pre, post.frames);
}

pub proof fn lemma_pool_moves_refl(s: State)
    ensures
        pool_moves(s, s),
{
}

pub proof fn lemma_pool_moves_trans(a: State, b: State, c: State)
    requires
        pool_moves(a, b),
        pool_moves(b, c),
    ensures
        pool_moves(a, c),
{
    assert forall|f: Frame| #[trigger]
        c.frames.contains_key(f) && c.frames[f] != a.frames[f] implies {
        &&& a.frames[f] is HvPool
        &&& match c.frames[f] {
            FrameState::HvPool { user: Some(p) } => a.partitions.contains_key(p),
            FrameState::HvPool { user: None } => true,
            _ => false,
        }
    } by {
        assert(b.frames.contains_key(f));
    }
}

/// `s` with frame `f` in state `st`.
spec fn set_frame(s: State, f: Frame, st: FrameState) -> State {
    State { frames: s.frames.insert(f, st), ..s }
}

/// Moving one more frame to its state in `b` keeps the rest of the moves from `a` to `b` pool
/// moves, with one frame fewer to move.
proof fn lemma_pool_moves_step(a: State, b: State, f: Frame, st: FrameState)
    requires
        pool_moves(a, b),
        moved(a, b).contains(f),
        st is HvPool,
        match st {
            FrameState::HvPool { user: Some(p) } => a.partitions.contains_key(p),
            _ => true,
        },
    ensures
        pool_moves(a, set_frame(a, f, st)),
        st == b.frames[f] ==> pool_moves(set_frame(a, f, st), b) && moved(set_frame(a, f, st), b)
            =~= moved(a, b).remove(f),
{
    let t = set_frame(a, f, st);
    assert(t.frames.dom() =~= a.frames.dom());
    if st == b.frames[f] {
        assert forall|g: Frame| #[trigger]
            b.frames.contains_key(g) && b.frames[g] != t.frames[g] implies {
            &&& t.frames[g] is HvPool
            &&& match b.frames[g] {
                FrameState::HvPool { user: Some(p) } => t.partitions.contains_key(p),
                FrameState::HvPool { user: None } => true,
                _ => false,
            }
        } by {
            assert(g != f);
        }
    }
}

/// Pool moves are a run of PoolTake and PoolRelease steps, so a handler that takes and returns
/// pool frames while it runs refines a hypercall step and such a run.
pub proof fn lemma_pool_moves_run(a: State, b: State) -> (steps: Seq<Step>)
    requires
        pool_moves(a, b),
    ensures
        runs(a, steps, b),
        forall|i: int|
            0 <= i < steps.len() ==> #[trigger] steps[i] is PoolTake || steps[i] is PoolRelease,
    decreases moved(a, b).len(),
{
    if moved(a, b).len() == 0 {
        assert forall|f: Frame| #[trigger] a.frames.contains_key(f) implies b.frames[f]
            == a.frames[f] by {
            if b.frames[f] != a.frames[f] {
                assert(moved(a, b).contains(f));
            }
        }
        assert(a.frames =~= b.frames);
        seq![]
    } else {
        let f = moved(a, b).choose();
        assert(moved(a, b).contains(f));
        let free = FrameState::HvPool { user: None };
        let released = set_frame(a, f, free);
        lemma_pool_moves_step(a, b, f, free);
        assert(next(a, released, Step::PoolRelease { frame: f }));
        if b.frames[f] == free {
            let rest = lemma_pool_moves_run(released, b);
            let steps = seq![Step::PoolRelease { frame: f }] + rest;
            assert(steps.drop_first() =~= rest);
            assert(steps[0] == Step::PoolRelease { frame: f });
            assert(next(a, released, steps[0]) && runs(released, steps.drop_first(), b));
            steps
        } else {
            let p = match b.frames[f] {
                FrameState::HvPool { user: Some(p) } => p,
                _ => 0,
            };
            let taken = set_frame(released, f, b.frames[f]);
            assert(set_frame(a, f, b.frames[f]) == taken) by {
                assert(a.frames.insert(f, b.frames[f]) =~= released.frames.insert(f, b.frames[f]));
            }
            lemma_pool_moves_step(a, b, f, b.frames[f]);
            assert(next(released, taken, Step::PoolTake { partition: p, frame: f }));
            let rest = lemma_pool_moves_run(taken, b);
            let tail = seq![Step::PoolTake { partition: p, frame: f }] + rest;
            assert(tail.drop_first() =~= rest);
            assert(tail[0] == Step::PoolTake { partition: p, frame: f });
            if a.frames[f] == free {
                assert(next(a, taken, tail[0]) && runs(taken, tail.drop_first(), b));
                tail
            } else {
                assert(next(released, taken, tail[0]) && runs(taken, tail.drop_first(), b));
                assert(runs(released, tail, b));
                let steps = seq![Step::PoolRelease { frame: f }] + tail;
                assert(steps.drop_first() =~= tail);
                assert(steps[0] == Step::PoolRelease { frame: f });
                assert(next(a, released, steps[0]) && runs(released, steps.drop_first(), b));
                steps
            }
        }
    }
}

/// The caches as the model's steps leave them have settled.
pub proof fn lemma_caches_settle_refl(s: State)
    requires
        inv(s),
    ensures
        caches_settle(s, s),
{
}

/// Settled caches preserve the invariant.
pub proof fn lemma_caches_settle_inv(pre: State, post: State)
    requires
        inv(pre),
        caches_settle(pre, post),
    ensures
        inv(post),
{
    // Only these clauses read the CPUs or the IOTLBs; `caches_settle` gives the last.
    assert(inv_platform(post));
    assert(inv_root(post));
    assert(inv_vps(post));
    assert(inv_tlbs(post));
}

/// Nothing having run settles: a state is its own quiescent view.
pub proof fn lemma_runs_settle_refl(s: State, cpu: CpuId)
    requires
        inv(s),
    ensures
        runs_settle(s, s, cpu),
{
    assert forall|p: PartitionId|
        #![trigger s.partitions[p]]
        s.partitions.contains_key(p) implies vps_run(s.partitions[p], s.partitions[p]) by {
        lemma_vps_run_refl(s.partitions[p]);
    }
}

/// Settling caches is one way for the other CPUs to run, from the view of any CPU.
pub proof fn lemma_caches_settle_runs(pre: State, post: State, cpu: CpuId)
    requires
        inv(pre),
        caches_settle(pre, post),
    ensures
        runs_settle(pre, post, cpu),
{
    lemma_caches_settle_inv(pre, post);
    // Settling caches changes only the CPUs and the IOTLBs: the partitions, and every VP with
    // them, stay as they are, and every CPU keeps its mode.
    assert(post.partitions == pre.partitions);
    assert forall|p: PartitionId|
        #![trigger post.partitions[p]]
        post.partitions.contains_key(p) implies vps_run(pre.partitions[p], post.partitions[p]) by {
        lemma_vps_run_refl(pre.partitions[p]);
    }
    if pre.cpus.contains_key(cpu) {
        assert(post.cpus[cpu].mode == pre.cpus[cpu].mode);
    }
}

/// VPs that don't run are one way for them to run.
proof fn lemma_vps_run_refl(a: Partition)
    ensures
        vps_run(a, a),
{
    assert forall|i: VpIndex| #![trigger a.vps[i]] a.vps.contains_key(i) implies a.vps[i] == Vp {
        run: a.vps[i].run,
        regs: a.vps[i].regs,
        activity: a.vps[i].activity,
        events: a.vps[i].events,
        window: a.vps[i].window,
        ..a.vps[i]
    } by {}
}

/// Two stretches of the other CPUs running make one.
pub proof fn lemma_runs_settle_trans(a: State, b: State, c: State, cpu: CpuId)
    requires
        runs_settle(a, b, cpu),
        runs_settle(b, c, cpu),
    ensures
        runs_settle(a, c, cpu),
{
    assert forall|p: PartitionId|
        #![trigger c.partitions[p]]
        c.partitions.contains_key(p) implies vps_run(a.partitions[p], c.partitions[p]) by {
        assert(b.partitions.contains_key(p));
        lemma_vps_run_trans(a.partitions[p], b.partitions[p], c.partitions[p]);
    }
}

proof fn lemma_vps_run_trans(a: Partition, b: Partition, c: Partition)
    requires
        vps_run(a, b),
        vps_run(b, c),
    ensures
        vps_run(a, c),
{
    // Runs keep the MSR policy, so whether hv keeps the hypercall page.
    assert(b.policy == a.policy);
    assert(crate::exit::keeps_page(b) == crate::exit::keeps_page(a));
    assert forall|i: VpIndex| #![trigger c.vps[i]] c.vps.contains_key(i) implies c.vps[i] == Vp {
        run: c.vps[i].run,
        regs: c.vps[i].regs,
        activity: c.vps[i].activity,
        events: c.vps[i].events,
        window: c.vps[i].window,
        ..a.vps[i]
    } by {
        assert(b.vps.contains_key(i));
        assert(b.vps[i] == Vp {
            run: b.vps[i].run,
            regs: b.vps[i].regs,
            activity: b.vps[i].activity,
            events: b.vps[i].events,
            window: b.vps[i].window,
            ..a.vps[i]
        });
    }
    // A shut-down idle VP stays so through both stretches, and only gains events.
    assert forall|i: VpIndex|
        #![trigger c.vps[i]]
        c.vps.contains_key(i) && a.vps[i].run is Idle && a.vps[i].activity is Shutdown implies {
        &&& c.vps[i] == Vp { events: c.vps[i].events, ..a.vps[i] }
        &&& a.vps[i].events.subset_of(c.vps[i].events)
    } by {
        assert(b.vps.contains_key(i));
        assert(b.vps[i] == Vp { events: b.vps[i].events, ..a.vps[i] });
    }
}

} // verus!
