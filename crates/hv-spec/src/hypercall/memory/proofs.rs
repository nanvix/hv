// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::invariant::*;
use crate::state::proofs::*;

verus! {

pub proof fn lemma_deposit(s: State, f: Frame)
    requires
        inv(s),
        deposit_valid(s, f),
    ensures
        inv(deposit(s, f)),
{
    let t = deposit(s, f);
    assert(t.frames.dom() =~= s.frames.dom());
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.cpus.dom() =~= s.cpus.dom());
    assert(t.aspace(ROOT) =~= root_identity(t.frames, Perms::all()));
    assert(t.domains[ROOT_DOMAIN].map =~= root_identity(t.frames, Perms::dma()));
    lemma_shared_kept(s, t);
    assert forall|c: CpuId, p: PartitionId|
        t.cpus.contains_key(c) implies #[trigger] t.cpus[c].flushed_gen(p) <= t.last_gen by {
        assert(s.cpus[c].flushed_gen(p) <= s.last_gen);
    }
}

pub proof fn lemma_withdraw(s: State, f: Frame)
    requires
        inv(s),
        withdraw_valid(s, f),
    ensures
        inv(withdraw(s, f)),
{
    let t = withdraw(s, f);
    assert(t.frames.dom() =~= s.frames.dom());
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.domains.dom() =~= s.domains.dom());
    assert(t.aspace(ROOT) =~= root_identity(t.frames, Perms::all()));
    assert(t.domains[ROOT_DOMAIN].map =~= root_identity(t.frames, Perms::dma()));
    lemma_shared_kept(s, t);
}

pub proof fn lemma_map(s: State, p: PartitionId, g: Gfn, f: Frame, perms: Perms)
    requires
        inv(s),
        map_valid(s, p, g, f, perms),
    ensures
        inv(map(s, p, g, f, perms)),
{
    let t = map(s, p, g, f, perms);
    assert(t.frames.dom() =~= s.frames.dom());
    assert(t.partitions.dom() =~= s.partitions.dom());
    lemma_root_identity_eq(s.frames, t.frames, Perms::all());
    lemma_root_identity_eq(s.frames, t.frames, Perms::dma());
    assert forall|h: Frame| #[trigger]
        t.frames.contains_key(h) && t.frames[h] is Shared implies t.cpu_reaches(
        t.frames[h]->child,
        h,
    ) by {
        if h == f {
            assert(t.aspace(p).contains_key(g) && t.aspace(p)[g].frame == f);
        } else {
            let child = s.frames[h]->child;
            let k = choose|k: Gfn| #[trigger]
                s.aspace(child).contains_key(k) && s.aspace(child)[k].frame == h;
            assert(t.aspace(child).contains_key(k) && t.aspace(child)[k].frame == h);
        }
    }
}

pub proof fn lemma_unmap(s: State, p: PartitionId, g: Gfn)
    requires
        inv(s),
        unmap_valid(s, p, g),
    ensures
        inv(unmap(s, p, g)),
{
    let a = s.aspace(p);
    let t = unmap(s, p, g);
    assert(t.frames.dom() =~= s.frames.dom());
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.cpus.dom() =~= s.cpus.dom());
    lemma_root_identity_eq(s.frames, t.frames, Perms::all());
    lemma_root_identity_eq(s.frames, t.frames, Perms::dma());
    assert forall|f: Frame| #[trigger]
        t.frames.contains_key(f) && t.frames[f] is Shared implies t.cpu_reaches(
        t.frames[f]->child,
        f,
    ) by {
        let child = s.frames[f]->child;
        let k = choose|k: Gfn| #[trigger]
            s.aspace(child).contains_key(k) && s.aspace(child)[k].frame == f;
        if child == p {
            assert(k != g);
        }
        assert(t.aspace(child).contains_key(k) && t.aspace(child)[k].frame == f);
    }
    assert forall|k: Gfn| #[trigger] t.aspace(p).contains_key(k) implies a[k].frame
        != a[g].frame by {
        assert(a[k] == s.aspace(p)[k]);
    }
    assert(t.domains.dom() =~= s.domains.dom());
    assert forall|v: VpRef, e: Event|
        t.has_vp(v) && #[trigger] t.vp(v).events.contains(e) implies t.permitted_source(
        v,
        e.source,
    ) by {
        assert(s.vp(v).events.contains(e));
        if let IrqSource::Device { device } = e.source {
            assert(t.domains[t.devices[device]].owner == s.domains[s.devices[device]].owner);
        }
    }
    assert forall|c: CpuId, q: PartitionId|
        t.cpus.contains_key(c) implies #[trigger] t.cpus[c].flushed_gen(q) <= t.last_gen by {
        assert(s.cpus[c].flushed_gen(q) <= s.last_gen);
    }
}

pub proof fn lemma_protect(s: State, p: PartitionId, g: Gfn, perms: Perms)
    requires
        inv(s),
        unmap_valid(s, p, g),
        perms.wf(),
    ensures
        inv(protect(s, p, g, perms)),
{
    let t = protect(s, p, g, perms);
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.cpus.dom() =~= s.cpus.dom());
    assert forall|f: Frame| #[trigger]
        t.frames.contains_key(f) && t.frames[f] is Shared implies t.cpu_reaches(
        t.frames[f]->child,
        f,
    ) by {
        let child = s.frames[f]->child;
        let k = choose|k: Gfn| #[trigger]
            s.aspace(child).contains_key(k) && s.aspace(child)[k].frame == f;
        assert(t.aspace(child).contains_key(k) && t.aspace(child)[k].frame == f);
    }
    assert(t.domains.dom() =~= s.domains.dom());
    assert forall|v: VpRef, e: Event|
        t.has_vp(v) && #[trigger] t.vp(v).events.contains(e) implies t.permitted_source(
        v,
        e.source,
    ) by {
        assert(s.vp(v).events.contains(e));
        if let IrqSource::Device { device } = e.source {
            assert(t.domains[t.devices[device]].owner == s.domains[s.devices[device]].owner);
        }
    }
    assert forall|c: CpuId, q: PartitionId|
        t.cpus.contains_key(c) implies #[trigger] t.cpus[c].flushed_gen(q) <= t.last_gen by {
        assert(s.cpus[c].flushed_gen(q) <= s.last_gen);
    }
}

} // verus!
