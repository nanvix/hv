// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T6 over child `p`'s view (`observe`). `keeps_view` relates two states that `p` can't tell
//! apart, componentwise: exactly when they have the same view (`lemma_keeps_view`). The lemmas
//! here say which changes keep a state's view. Every step that `p` doesn't take part in keeps its
//! view (`unobserved`), changes that act alike on `p`'s part of two states that `p` can't tell
//! apart keep them so (`alike`), and so does every hypercall (`calls`) and every step
//! (`observed`).
use vstd::prelude::*;

use super::*;

pub mod alike;
pub mod calls;
pub mod observed;
pub mod unobserved;

verus! {

/// Device `dev` uses one of partition `p`'s device domains.
pub open spec fn device_of(s: State, dev: DeviceId, p: PartitionId) -> bool {
    s.devices.contains_key(dev) && domain_of(s, s.devices[dev], p)
}

/// `t` keeps child `p`'s view of `s`: its partition but for the generation, the CPUs that run
/// its VPs and their modes, its domains, the devices that use them, the routes to its VPs, and the
/// platform.
pub open spec fn keeps_view(s: State, t: State, p: PartitionId) -> bool {
    &&& t.partitions.contains_key(p) == s.partitions.contains_key(p)
    &&& s.partitions.contains_key(p) ==> t.partitions[p] == Partition {
        ept_gen: t.partitions[p].ept_gen,
        ..s.partitions[p]
    }
    &&& forall|c: CpuId| #[trigger] runs_vp_of(t, c, p) == runs_vp_of(s, c, p)
    &&& forall|c: CpuId| #[trigger] runs_vp_of(s, c, p) ==> t.cpus[c].mode == s.cpus[c].mode
    &&& forall|d: DomainId| #[trigger] domain_of(t, d, p) == domain_of(s, d, p)
    &&& forall|d: DomainId| #[trigger] domain_of(s, d, p) ==> t.domains[d] == s.domains[d]
    &&& forall|dev: DeviceId| #[trigger] device_of(t, dev, p) == device_of(s, dev, p)
    &&& forall|dev: DeviceId| #[trigger] device_of(s, dev, p) ==> t.devices[dev] == s.devices[dev]
    &&& forall|r: IrqRoute|
        r.target.partition == p ==> (#[trigger] t.routes.contains(r) == s.routes.contains(r))
    &&& t.platform == s.platform
}

/// A state that keeps `p`'s view has the same view.
pub proof fn lemma_keeps_view(s: State, t: State, p: PartitionId)
    requires
        keeps_view(s, t, p),
    ensures
        observe(t, p) == observe(s, p),
{
    let (v, w) = (observe(t, p), observe(s, p));
    assert forall|c: CpuId| #[trigger] v.cpus.contains_key(c) == w.cpus.contains_key(c) by {
        assert(runs_vp_of(t, c, p) == runs_vp_of(s, c, p));
    }
    assert forall|c: CpuId| #[trigger] v.cpus.contains_key(c) implies v.cpus[c] == w.cpus[c] by {
        assert(runs_vp_of(s, c, p));
    }
    assert(v.cpus =~= w.cpus);
    assert forall|d: DomainId| #[trigger]
        v.domains.contains_key(d) == w.domains.contains_key(d) by {
        assert(domain_of(t, d, p) == domain_of(s, d, p));
    }
    assert forall|d: DomainId| #[trigger] v.domains.contains_key(d) implies v.domains[d]
        == w.domains[d] by {
        assert(domain_of(s, d, p));
    }
    assert(v.domains =~= w.domains);
    assert forall|dev: DeviceId| #[trigger]
        v.devices.contains_key(dev) == w.devices.contains_key(dev) by {
        assert(device_of(t, dev, p) == device_of(s, dev, p));
    }
    assert forall|dev: DeviceId| #[trigger] v.devices.contains_key(dev) implies v.devices[dev]
        == w.devices[dev] by {
        assert(device_of(s, dev, p));
    }
    assert(v.devices =~= w.devices);
    assert(v.routes =~= w.routes);
}

/// Changing only another partition, frames, caches, generations, and the IOTLBs keeps `p`'s view.
pub proof fn lemma_keeps_view_other(s: State, t: State, p: PartitionId, q: PartitionId)
    requires
        q != p,
        t == (State {
            partitions: t.partitions,
            frames: t.frames,
            cpus: t.cpus,
            iotlb: t.iotlb,
            last_gen: t.last_gen,
            ..s
        }),
        t.partitions == s.partitions.insert(q, t.partitions[q]),
        t.cpus.dom() == s.cpus.dom(),
        forall|c: CpuId| #[trigger] t.cpus.contains_key(c) ==> t.cpus[c].mode == s.cpus[c].mode,
    ensures
        keeps_view(s, t, p),
{
    assert forall|c: CpuId| #[trigger] runs_vp_of(t, c, p) == runs_vp_of(s, c, p) by {
        if t.cpus.contains_key(c) {
            assert(t.cpus[c].mode == s.cpus[c].mode);
        }
    }
}

/// Replacing VP `v` of another partition keeps `p`'s view.
pub proof fn lemma_keeps_view_vp(s: State, p: PartitionId, v: VpRef, x: Vp)
    requires
        v.partition != p,
    ensures
        keeps_view(s, s.with_vp(v, x), p),
{
    lemma_keeps_view_other(s, s.with_vp(v, x), p, v.partition);
}

/// A step's effect on the caches, frames, generations, or the partitions' generations alone keeps
/// `p`'s view: the CPUs keep their modes.
pub proof fn lemma_keeps_view_caches(s: State, t: State, p: PartitionId)
    requires
        t == (State { frames: t.frames, cpus: t.cpus, iotlb: t.iotlb, last_gen: t.last_gen, ..s }),
        t.cpus.dom() == s.cpus.dom(),
        forall|c: CpuId| #[trigger] t.cpus.contains_key(c) ==> t.cpus[c].mode == s.cpus[c].mode,
    ensures
        keeps_view(s, t, p),
{
    assert forall|c: CpuId| #[trigger] runs_vp_of(t, c, p) == runs_vp_of(s, c, p) by {
        if t.cpus.contains_key(c) {
            assert(t.cpus[c].mode == s.cpus[c].mode);
        }
    }
}

/// Invalidating a partition keeps `p`'s view: only its generation changes, and the caches.
pub proof fn lemma_keeps_view_shrunk(
    s: State,
    p: PartitionId,
    q: PartitionId,
    aspace: Map<Gfn, Mapping>,
)
    requires
        s.partitions.contains_key(q),
        q == p ==> aspace == s.aspace(q),
    ensures
        keeps_view(s, s.shrunk(q, aspace), p),
{
    let t = s.shrunk(q, aspace);
    assert forall|c: CpuId| #[trigger] runs_vp_of(t, c, p) == runs_vp_of(s, c, p) by {
        if t.cpus.contains_key(c) {
            assert(t.cpus[c].mode == s.cpus[c].mode);
        }
    }
}

/// Keeping the view is transitive.
pub proof fn lemma_keeps_view_trans(a: State, b: State, c: State, p: PartitionId)
    requires
        keeps_view(a, b, p),
        keeps_view(b, c, p),
    ensures
        keeps_view(a, c, p),
{
    assert forall|x: CpuId| #[trigger] runs_vp_of(a, x, p) implies c.cpus[x].mode
        == a.cpus[x].mode by {
        assert(runs_vp_of(b, x, p));
    }
    assert forall|d: DomainId| #[trigger] domain_of(a, d, p) implies c.domains[d]
        == a.domains[d] by {
        assert(domain_of(b, d, p));
    }
    assert forall|dev: DeviceId| #[trigger] device_of(a, dev, p) implies c.devices[dev]
        == a.devices[dev] by {
        assert(device_of(b, dev, p));
    }
}

/// The root VP's return from a call keeps `p`'s view.
pub proof fn lemma_keeps_view_returned(s: State, p: PartitionId, cpu: CpuId, o: Outcome, len: nat)
    requires
        p != ROOT,
    ensures
        keeps_view(s, returned(s, cpu, o, len), p),
{
    let r = VpRef { partition: ROOT, index: cpu };
    lemma_keeps_view_vp(s, p, r, returned(s, cpu, o, len).vp(r));
}

/// Changing CPU `cpu`, which neither runs a VP of `p` nor comes to, keeps `p`'s view.
pub proof fn lemma_keeps_view_cpu(s: State, p: PartitionId, cpu: CpuId, x: Cpu)
    requires
        s.cpus.contains_key(cpu),
        !runs_vp_of(s, cpu, p),
        !(x.mode is Child && x.mode->vp.partition == p),
    ensures
        keeps_view(s, State { cpus: s.cpus.insert(cpu, x), ..s }, p),
{
}

/// A VP outside `p` that stops, returning its CPU to the root, keeps `p`'s view.
pub proof fn lemma_keeps_view_to_root(
    s: State,
    p: PartitionId,
    cpu: CpuId,
    exit: crate::exit::Exit,
    info: crate::exit::ExitInfo,
)
    requires
        p != ROOT,
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != p,
    ensures
        keeps_view(s, crate::exit::to_root(s, cpu, exit, info), p),
{
    let v = s.running(cpu);
    let r = VpRef { partition: ROOT, index: cpu };
    let t = crate::exit::to_root(s, cpu, exit, info);
    let stopped = s.with_vp(v, t.vp(v));
    let resumed = stopped.with_vp(r, t.vp(r));
    lemma_keeps_view_vp(s, p, v, t.vp(v));
    lemma_keeps_view_vp(stopped, p, r, t.vp(r));
    lemma_keeps_view_trans(s, stopped, resumed, p);
    lemma_keeps_view_cpu(resumed, p, cpu, t.cpus[cpu]);
    lemma_keeps_view_trans(s, resumed, t, p);
}

} // verus!
