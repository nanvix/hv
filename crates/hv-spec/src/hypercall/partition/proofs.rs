// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::invariant::*;
use crate::state::proofs::*;

verus! {

pub proof fn lemma_create(s: State, id: PartitionId)
    requires
        inv(s),
        unused(s, id),
    ensures
        inv(create(s, id)),
{
    let t = create(s, id);
    lemma_shared_kept(s, t);
    lemma_run_pages_kept(s, t);
    assert forall|c: CpuId| #[trigger] s.cpus.contains_key(c) implies s.running(c).partition
        != id by {
        lemma_running(s, c);
    }
    assert forall|c: CpuId, e: TlbEntry|
        s.cpus.contains_key(c) && #[trigger] s.cpus[c].tlb.contains(e) implies e.partition
        != id by {}
}

pub proof fn lemma_delete(s: State, p: PartitionId)
    requires
        inv(s),
        deletable(s, p),
    ensures
        inv(delete(s, p)),
{
    let t = delete(s, p);
    assert(t.frames.dom() =~= s.frames.dom());
    lemma_root_identity_eq(s.frames, t.frames, Perms::all());
    lemma_root_identity_eq(s.frames, t.frames, Perms::dma());
    lemma_run_pages_kept(s, t);
    assert forall|g: Gfn| !#[trigger] s.aspace(p).contains_key(g) by {
        assert(!s.aspace(p).dom().contains(g));
    }
    assert forall|i: VpIndex| !#[trigger] s.partitions[p].vps.contains_key(i) by {
        assert(!s.partitions[p].vps.dom().contains(i));
    }
    assert forall|f: Frame| #[trigger] s.frames.contains_key(f) implies s.frames[f] != (
    FrameState::Shared { child: p }) by {
        if s.frames[f] == (FrameState::Shared { child: p }) {
            let g = choose|g: Gfn| #[trigger]
                s.aspace(p).contains_key(g) && s.aspace(p)[g].frame == f;
            assert(s.aspace(p).contains_key(g));
        }
    }
    lemma_shared_kept(s, t);
    assert forall|c: CpuId| #[trigger] s.cpus.contains_key(c) implies s.running(c).partition
        != p by {
        lemma_running(s, c);
    }
    assert(t.cpus.dom() =~= s.cpus.dom());
    assert forall|c: CpuId| #[trigger] t.cpus.contains_key(c) implies t.cpus[c].mode
        == s.cpus[c].mode by {}
    assert forall|c: CpuId, q: PartitionId|
        t.cpus.contains_key(c) implies #[trigger] t.cpus[c].flushed_gen(q) <= t.last_gen by {
        assert(s.cpus[c].flushed_gen(q) <= s.last_gen);
    }
    assert forall|c: CpuId, e: TlbEntry|
        t.cpus.contains_key(c) && #[trigger] t.cpus[c].tlb.contains(e) implies {
        &&& s.cpus[c].tlb.contains(e)
        &&& e.partition != p
        &&& t.tlb_current(e) == s.tlb_current(e)
        &&& t.cpus[c].flushed_gen(e.partition) == s.cpus[c].flushed_gen(e.partition)
    } by {}
    assert forall|r: IrqRoute| #[trigger] t.routes.contains(r) implies {
        &&& t.devices.contains_key(r.device)
        &&& t.has_vp(r.target)
        &&& t.device_owner(r.device) == r.target.partition
    } by {
        assert(s.partitions[r.target.partition].vps.contains_key(r.target.index));
        assert(s.domains.contains_key(s.devices[r.device]));
    }
    assert forall|v: VpRef, e: Event|
        t.has_vp(v) && #[trigger] t.vp(v).events.contains(e) implies t.permitted_source(
        v,
        e.source,
    ) by {
        if let IrqSource::Device { device } = e.source {
            assert(s.domains.contains_key(s.devices[device]));
        }
    }
    assert forall|e: IotlbEntry| #[trigger] t.iotlb.contains(e) implies t.iotlb_current(e) by {
        assert(s.domains[e.domain].map.contains_key(e.gfn));
        assert(s.aspace(s.domains[e.domain].owner).contains_key(e.gfn));
    }
    // A domain that stays has an owner that stays, with the same address space.
    assert forall|d: DomainId, g: Gfn|
        #![trigger t.domains[d].map.contains_key(g)]
        t.domains.contains_key(d) && t.domains[d].map.contains_key(g) implies {
        let a = t.aspace(t.domains[d].owner);
        &&& a.contains_key(g)
        &&& a[g].frame == t.domains[d].map[g].frame
        &&& t.domains[d].map[g].perms.within(a[g].perms)
    } by {
        assert(s.domains[d].map.contains_key(g));
        assert(t.aspace(t.domains[d].owner) == s.aspace(s.domains[d].owner));
    }
}

/// Configuring a child in setup (its properties, its policy, or its phase, as SetProperty,
/// SetPolicy, and FinalizePartition do) preserves the invariant.
pub proof fn lemma_configure(s: State, p: PartitionId, part: Partition)
    requires
        inv(s),
        in_setup(s, p),
        part.aspace == s.partitions[p].aspace,
        part.large == s.partitions[p].large,
        part.vps == s.partitions[p].vps,
        part.ept_gen == s.partitions[p].ept_gen,
    ensures
        inv(s.with_partition(p, part)),
{
    let t = s.with_partition(p, part);
    assert(t.partitions.dom() =~= s.partitions.dom());
    lemma_shared_kept(s, t);
    lemma_run_pages_kept(s, t);
}

} // verus!
