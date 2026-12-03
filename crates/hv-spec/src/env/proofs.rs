// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::invariant::*;
use crate::state::proofs::*;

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
    lemma_pend(pre, target, Event { source: IrqSource::Vp { from: pre.running(cpu) }, vector });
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

} // verus!
