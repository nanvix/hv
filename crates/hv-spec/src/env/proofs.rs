// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::invariant::*;
use crate::state::proofs::*;
use crate::system::*;

pub mod returned;
pub mod reverse;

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
    assert forall|c: CpuId, e: TlbEntry|
        post.cpus.contains_key(c) && #[trigger] post.cpus[c].tlb.contains(e) && !pre.tlb_current(
            e,
        ) implies {
        &&& pre.running(c).partition != e.partition
        &&& pre.partitions.contains_key(e.partition) ==> post.cpus[c].flushed_gen(e.partition)
            < pre.partitions[e.partition].ept_gen
    } by {
        // The filled translation is current, so a stale one was there before.
        assert(pre.cpus[c].tlb.contains(e));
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
    assert forall|c: CpuId, x: TlbEntry|
        post.cpus.contains_key(c) && #[trigger] post.cpus[c].tlb.contains(x) && !pre.tlb_current(
            x,
        ) implies {
        &&& pre.running(c).partition != x.partition
        &&& pre.partitions.contains_key(x.partition) ==> post.cpus[c].flushed_gen(x.partition)
            < pre.partitions[x.partition].ept_gen
    } by {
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
    assert forall|c: CpuId, e: TlbEntry|
        post.cpus.contains_key(c) && #[trigger] post.cpus[c].tlb.contains(e) && !pre.tlb_current(
            e,
        ) implies {
        &&& pre.running(c).partition != e.partition
        &&& pre.partitions.contains_key(e.partition) ==> post.cpus[c].flushed_gen(e.partition)
            < pre.partitions[e.partition].ept_gen
    } by {
        assert(pre.cpus[c].tlb.contains(e));
        // `cpu` keeps no translation of `p`, and records nothing new for the others.
        assert(c == cpu ==> e.partition != p);
        assert(post.cpus[c].flushed_gen(e.partition) == pre.cpus[c].flushed_gen(e.partition));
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

/// A new pending event with a permitted source, not the PIC's, preserves the invariant.
proof fn lemma_pend(s: State, v: VpRef, e: Event)
    requires
        inv(s),
        s.has_vp(v),
        s.permitted_source(v, e.source),
        !(e.source is Pic),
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

/// Dropping a legal fixed IPI must not change even the source or trigger mode of a pending vector.
pub proof fn lemma_disabled_fixed_ipi(
    pre: State,
    post: State,
    cpu: CpuId,
    target: VpRef,
    vector: u8,
    receipt: Receipt,
)
    requires
        ipi(pre, post, cpu, target, IpiKind::Fixed { vector }, receipt),
        pre.partitions[target.partition].apic,
        vector >= 16,
        !enabled(pre.vp(target).regs) || !software_enabled(apic_of(pre.vp(target)).ints),
    ensures
        post.vp(target) == pre.vp(target),
{
    reveal(fixed_receipt);
}

/// An enabled receiver accepts a legal vector with exactly the supplied trigger mode. This also
/// constructs a receipt: the relation cannot exclude a delivery just to satisfy an invariant.
pub proof fn lemma_legal_fixed(
    x: Vp,
    v: VpRef,
    source: IrqSource,
    vector: u8,
    level: bool,
    receipt: Receipt,
)
    requires
        enabled(x.regs),
        software_enabled(apic_of(x).ints),
        vector >= 16,
    ensures
        ({
            let a = apic_of(x);
            let ints = hv_hwspec::lapic::Lapic {
                irr: a.ints.irr.update(vector as int, true),
                tmr: a.ints.tmr.update(vector as int, level),
                ..a.ints
            };
            let want = Receipt::Fixed { apic: Apic { ints, ..a } };
            let e = Event { source, vector: vector as nat };
            &&& fixed_receipt(x, vector, level, receipt) <==> receipt == want
            &&& received(x, v, e, want).events.contains(e)
        }),
{
    reveal(fixed_receipt);
    let a = apic_of(x);
    let ints = hv_hwspec::lapic::Lapic {
        irr: a.ints.irr.update(vector as int, true),
        tmr: a.ints.tmr.update(vector as int, level),
        ..a.ints
    };
    let accepted = Apic { ints, ..a };
    assert(error_allows(a.ints.errors, accepted, accepted));
}

/// A fixed IPI carrying vector 2 records receive-illegal-vector, not a pending NMI. The error
/// interrupt, if raised, has its own vector and cannot consume an already-pending NMI either.
pub proof fn lemma_illegal_fixed_two(
    pre: State,
    post: State,
    cpu: CpuId,
    target: VpRef,
    receipt: Receipt,
)
    requires
        ipi(pre, post, cpu, target, IpiKind::Fixed { vector: 2 }, receipt),
        pre.partitions[target.partition].apic,
        enabled(pre.vp(target).regs),
    ensures
        receipt is Fixed,
        receipt->apic.ints.errors == apic_of(pre.vp(target)).ints.errors
            | hv_hwspec::lapic::RECEIVE_ILLEGAL_VECTOR,
        forall|e: Event|
            e.vector == 2 ==> (#[trigger] post.vp(target).events.contains(e) == pre.vp(
                target,
            ).events.contains(e)),
{
    reveal(fixed_receipt);
    let a = apic_of(pre.vp(target));
    let mid = choose|mid: Apic|
        #![trigger error_allows(a.ints.errors, mid, receipt->apic)]
        {
            &&& receive_fixed(a.ints, mid.ints, 2, false)
            &&& mid == (Apic { ints: mid.ints, ..a })
            &&& error_allows(a.ints.errors, mid, receipt->apic)
        };
    let errors = a.ints.errors;
    assert((errors | 0x40u32) | 0x40u32 == errors | 0x40u32) by (bit_vector);
}

pub proof fn lemma_ipi(
    pre: State,
    post: State,
    cpu: CpuId,
    target: VpRef,
    kind: IpiKind,
    receipt: Receipt,
)
    requires
        inv(pre),
        ipi(pre, post, cpu, target, kind, receipt),
    ensures
        inv(post),
{
    lemma_received(pre, target, ipi_event(pre.running(cpu), kind), receipt);
}

/// Every newly pending event is either the sender's, which isn't the PIC's, or the receiver's own
/// error interrupt.
pub proof fn lemma_received(s: State, v: VpRef, e: Event, receipt: Receipt)
    requires
        inv(s),
        s.has_vp(v),
        s.permitted_source(v, e.source),
        !(e.source is Pic),
    ensures
        inv(s.with_vp(v, received(s.vp(v), v, e, receipt))),
{
    let after = received(s.vp(v), v, e, receipt);
    assert forall|f: Event| #[trigger] after.events.contains(f) implies s.permitted_source(
        v,
        f.source,
    ) && (f.source is Pic ==> s.vp(v).events.contains(f)) by {
        if f != e && !s.vp(v).events.contains(f) {
            assert(f.source == IrqSource::Vp { from: v });
        }
    }
    lemma_vp_update(s, v, after);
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
    // The policies are unchanged.
    assert forall|q: PartitionId|
        #![trigger post.partitions[q].policy.msrs]
        post.is_child(q) implies handleable(post.partitions[q].policy.msrs) by {
        assert(handleable(pre.partitions[q].policy.msrs));
    }
    assert(inv_pic(post)) by {
        crate::invariant::pic::lemma_pic_vps(pre, post);
    }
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
    // A shut-down idle VP stays so through both stretches, in which only IPIs reach it.
    assert forall|i: VpIndex|
        #![trigger c.vps[i]]
        c.vps.contains_key(i) && a.vps[i].run is Idle
            && a.vps[i].activity is Shutdown implies shut_run(a.apic, a.vps[i], c.vps[i]) by {
        assert(b.vps.contains_key(i));
        assert(shut_run(a.apic, a.vps[i], b.vps[i]));
        assert(shut_run(b.apic, b.vps[i], c.vps[i]));
    }
}

/// An IPI changes the VP that it reaches only as `vps_run` lets other CPUs' runs change an idle VP
/// that a triple fault shut down (`shut_run`): in a stage A partition, it pends an event, and in a
/// stage B one, its receipt writes only the vLAPIC's registers (`abi::apic::written_regs`), and
/// keeps every pending event but a latched SIPI that an INIT's latch drops, adding none of the PIC's.
/// A fixed receipt keeps the IRR's bits (`lemma_fixed_irr`), so the events that they hold stay
/// (`exit::written_events`).
pub proof fn lemma_ipi_shut_run(
    pre: State,
    post: State,
    cpu: CpuId,
    target: VpRef,
    kind: IpiKind,
    receipt: Receipt,
)
    requires
        ipi(pre, post, cpu, target, kind, receipt),
    ensures
        shut_run(pre.partitions[target.partition].apic, pre.vp(target), post.vp(target)),
{
    let x = pre.vp(target);
    let y = post.vp(target);
    let e = ipi_event(pre.running(cpu), kind);
    // The IPI's event is its sender's, and a receipt's new vectors are the VP's own: neither is the
    // PIC's.
    assert forall|f: Event| #[trigger]
        y.events.contains(f) && f.source is Pic implies x.events.contains(f) by {
        if f != e && !x.events.contains(f) {
            assert(f.source == IrqSource::Vp { from: target });
        }
    }
    if let Receipt::Fixed { apic } = receipt {
        // The receipt writes the APIC's names but the IRR's, IA32_APIC_BASE, IA32_TSC_DEADLINE, and
        // the timer's count.
        let w = crate::abi::apic::regs_of(apic, false).remove_keys(
            Set::<nat>::range(crate::abi::apic::APIC_IRR0, crate::abi::apic::APIC_IRR0 + 8),
        );
        assert forall|n: nat| #[trigger] w.contains_key(n) implies vlapic_names().contains(n) by {}
        assert(y.regs.remove_keys(vlapic_names()) =~= x.regs.remove_keys(vlapic_names()));
        if let IpiKind::Fixed { vector } = kind {
            lemma_fixed_irr(x, vector, false, apic);
            assert forall|f: Event| #[trigger]
                x.events.contains(f) && !is_sipi(f) implies y.events.contains(f) by {
                if !(f.source is Pic) && 16 <= f.vector < 256 {
                    assert(crate::abi::apic::vlapic_events(x.events).contains(f));
                    assert(apic_of(x).ints.irr[f.vector as int]);
                }
            }
        }
    }
}

/// A fixed receipt at VP `x` keeps each bit of its IRR: the receipt (hv-hwspec's `receive_fixed`)
/// and the error interrupt that it may raise (`error_allows`) set IRR bits and clear none. So an
/// IPI keeps a VP's pending events that the IRR holds (`exit::written_events`), as `shut_run`'s
/// bound on a shut-down stage B VP's events needs.
pub proof fn lemma_fixed_irr(x: Vp, vector: u8, level: bool, apic: Apic)
    requires
        fixed_receipt(x, vector, level, Receipt::Fixed { apic }),
    ensures
        forall|v: int| 0 <= v < 256 && #[trigger] apic_of(x).ints.irr[v] ==> apic.ints.irr[v],
{
    reveal(fixed_receipt);
    let a = apic_of(x);
    if software_enabled(a.ints) {
        let mid = choose|mid: Apic|
            #![trigger error_allows(a.ints.errors, mid, apic)]
            {
                &&& receive_fixed(a.ints, mid.ints, vector, level)
                &&& mid == (Apic { ints: mid.ints, ..a })
                &&& error_allows(a.ints.errors, mid, apic)
            };
        assert forall|v: int| 0 <= v < 256 && #[trigger] a.ints.irr[v] implies apic.ints.irr[v] by {
            assert(mid.ints.irr[v]);
        }
    }
}

} // verus!
