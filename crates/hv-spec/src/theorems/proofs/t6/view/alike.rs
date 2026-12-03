// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T6 over child `p`'s view: states that `p` can't tell apart keep each other's view
//! (`keeps_view`), exactly when they have the same view (`lemma_view_keeps`), and changes that
//! act alike on `p`'s part of them keep them so.
use vstd::prelude::*;

use super::*;

verus! {

/// States with the same view keep each other's view.
pub proof fn lemma_view_keeps(s1: State, s2: State, p: PartitionId)
    requires
        observe(s1, p) == observe(s2, p),
    ensures
        keeps_view(s1, s2, p),
{
    let (v, w) = (observe(s1, p), observe(s2, p));
    if s1.partitions.contains_key(p) || s2.partitions.contains_key(p) {
        let (a, b) = (s1.partitions[p], s2.partitions[p]);
        assert(Partition { ept_gen: 0, ..a } == Partition { ept_gen: 0, ..b });
    }
    assert forall|c: CpuId| #[trigger] runs_vp_of(s2, c, p) == runs_vp_of(s1, c, p) by {
        assert(v.cpus.contains_key(c) == runs_vp_of(s1, c, p));
        assert(w.cpus.contains_key(c) == runs_vp_of(s2, c, p));
    }
    assert forall|c: CpuId| #[trigger] runs_vp_of(s1, c, p) implies s2.cpus[c].mode
        == s1.cpus[c].mode by {
        assert(runs_vp_of(s2, c, p));
        assert(v.cpus[c] == s1.cpus[c].mode);
        assert(w.cpus[c] == s2.cpus[c].mode);
    }
    assert forall|d: DomainId| #[trigger] domain_of(s2, d, p) == domain_of(s1, d, p) by {
        assert(v.domains.contains_key(d) == domain_of(s1, d, p));
        assert(w.domains.contains_key(d) == domain_of(s2, d, p));
    }
    assert forall|d: DomainId| #[trigger] domain_of(s1, d, p) implies s2.domains[d]
        == s1.domains[d] by {
        assert(domain_of(s2, d, p));
        assert(v.domains[d] == s1.domains[d]);
        assert(w.domains[d] == s2.domains[d]);
    }
    assert forall|dev: DeviceId| #[trigger] device_of(s2, dev, p) == device_of(s1, dev, p) by {
        assert(v.devices.contains_key(dev) == device_of(s1, dev, p));
        assert(w.devices.contains_key(dev) == device_of(s2, dev, p));
    }
    assert forall|dev: DeviceId| #[trigger] device_of(s1, dev, p) implies s2.devices[dev]
        == s1.devices[dev] by {
        assert(device_of(s2, dev, p));
        assert(v.devices[dev] == s1.devices[dev]);
        assert(w.devices[dev] == s2.devices[dev]);
    }
    assert forall|r: IrqRoute| r.target.partition == p implies (#[trigger] s2.routes.contains(r)
        == s1.routes.contains(r)) by {
        assert(v.routes.contains(r) == s1.routes.contains(r));
        assert(w.routes.contains(r) == s2.routes.contains(r));
    }
}

/// Keeping the view is symmetric.
pub proof fn lemma_keeps_view_sym(s: State, t: State, p: PartitionId)
    requires
        keeps_view(s, t, p),
    ensures
        keeps_view(t, s, p),
{
    assert forall|c: CpuId| #[trigger] runs_vp_of(t, c, p) implies s.cpus[c].mode
        == t.cpus[c].mode by {
        assert(runs_vp_of(s, c, p));
    }
    assert forall|d: DomainId| #[trigger] domain_of(t, d, p) implies s.domains[d]
        == t.domains[d] by {
        assert(domain_of(s, d, p));
    }
    assert forall|dev: DeviceId| #[trigger] device_of(t, dev, p) implies s.devices[dev]
        == t.devices[dev] by {
        assert(device_of(s, dev, p));
    }
}

/// States `t1` and `t2` that keep the views of `s1` and `s2`, which keep each other's, keep each
/// other's.
pub proof fn lemma_keeps_view_both(s1: State, s2: State, t1: State, t2: State, p: PartitionId)
    requires
        keeps_view(s1, s2, p),
        keeps_view(s1, t1, p),
        keeps_view(s2, t2, p),
    ensures
        keeps_view(t1, t2, p),
{
    lemma_keeps_view_sym(s1, t1, p);
    lemma_keeps_view_trans(t1, s1, s2, p);
    lemma_keeps_view_trans(t1, s2, t2, p);
}

/// States that keep the CPUs' modes, the domains, the devices, the routes, and the platform of
/// states that keep each other's views, and whose partitions `p` are alike up to the generation,
/// keep each other's views.
pub proof fn lemma_view_parts(s1: State, s2: State, t1: State, t2: State, p: PartitionId)
    requires
        keeps_view(s1, s2, p),
        t1.cpus.dom() == s1.cpus.dom(),
        t2.cpus.dom() == s2.cpus.dom(),
        forall|c: CpuId| #[trigger] t1.cpus.contains_key(c) ==> t1.cpus[c].mode == s1.cpus[c].mode,
        forall|c: CpuId| #[trigger] t2.cpus.contains_key(c) ==> t2.cpus[c].mode == s2.cpus[c].mode,
        t1.domains == s1.domains,
        t2.domains == s2.domains,
        t1.devices == s1.devices,
        t2.devices == s2.devices,
        t1.routes == s1.routes,
        t2.routes == s2.routes,
        t1.platform == s1.platform,
        t2.platform == s2.platform,
        t1.partitions.contains_key(p) == t2.partitions.contains_key(p),
        t1.partitions.contains_key(p) ==> t2.partitions[p] == (Partition {
            ept_gen: t2.partitions[p].ept_gen,
            ..t1.partitions[p]
        }),
    ensures
        keeps_view(t1, t2, p),
{
    assert forall|c: CpuId| #[trigger] runs_vp_of(t2, c, p) == runs_vp_of(t1, c, p) by {
        assert(runs_vp_of(s2, c, p) == runs_vp_of(s1, c, p));
        if t1.cpus.contains_key(c) {
            assert(t1.cpus[c].mode == s1.cpus[c].mode);
        }
        if t2.cpus.contains_key(c) {
            assert(t2.cpus[c].mode == s2.cpus[c].mode);
        }
    }
    assert forall|c: CpuId| #[trigger] runs_vp_of(t1, c, p) implies t2.cpus[c].mode
        == t1.cpus[c].mode by {
        assert(t1.cpus[c].mode == s1.cpus[c].mode);
        assert(runs_vp_of(s1, c, p));
        assert(runs_vp_of(s2, c, p));
        assert(t2.cpus.contains_key(c));
        assert(t2.cpus[c].mode == s2.cpus[c].mode);
    }
    assert forall|d: DomainId| #[trigger] domain_of(t2, d, p) == domain_of(t1, d, p) by {
        assert(domain_of(s2, d, p) == domain_of(s1, d, p));
    }
    assert forall|d: DomainId| #[trigger] domain_of(t1, d, p) implies t2.domains[d]
        == t1.domains[d] by {
        assert(domain_of(s1, d, p));
    }
    assert forall|dev: DeviceId| #[trigger] device_of(t2, dev, p) == device_of(t1, dev, p) by {
        assert(device_of(s2, dev, p) == device_of(s1, dev, p));
    }
    assert forall|dev: DeviceId| #[trigger] device_of(t1, dev, p) implies t2.devices[dev]
        == t1.devices[dev] by {
        assert(device_of(s1, dev, p));
    }
    assert forall|r: IrqRoute| r.target.partition == p implies (#[trigger] t2.routes.contains(r)
        == t1.routes.contains(r)) by {
        assert(s2.routes.contains(r) == s1.routes.contains(r));
    }
}

/// Replacing VP `v` of `p` alike keeps states that `p` can't tell apart so.
pub proof fn lemma_view_with_vp(s1: State, s2: State, p: PartitionId, v: VpRef, x: Vp)
    requires
        keeps_view(s1, s2, p),
        v.partition == p,
        s1.partitions.contains_key(p),
    ensures
        keeps_view(s1.with_vp(v, x), s2.with_vp(v, x), p),
{
    let (a, b) = (s1.partitions[p], s2.partitions[p]);
    assert(b.vps == a.vps);
    lemma_view_parts(s1, s2, s1.with_vp(v, x), s2.with_vp(v, x), p);
}

/// Replacing `p`'s partition with partitions that differ only in their generations keeps states
/// that `p` can't tell apart so.
pub proof fn lemma_view_with_partition(
    s1: State,
    s2: State,
    p: PartitionId,
    a: Partition,
    b: Partition,
)
    requires
        keeps_view(s1, s2, p),
        b == (Partition { ept_gen: b.ept_gen, ..a }),
    ensures
        keeps_view(s1.with_partition(p, a), s2.with_partition(p, b), p),
{
    lemma_view_parts(s1, s2, s1.with_partition(p, a), s2.with_partition(p, b), p);
}

/// Changing CPU `cpu` so that it runs the same VP of `p` in both states, or none, keeps states
/// that `p` can't tell apart so.
pub proof fn lemma_view_cpu(s1: State, s2: State, p: PartitionId, cpu: CpuId, x1: Cpu, x2: Cpu)
    requires
        keeps_view(s1, s2, p),
        x1.mode == x2.mode || !((x1.mode is Child && x1.mode->vp.partition == p) || (
        x2.mode is Child && x2.mode->vp.partition == p)),
    ensures
        keeps_view(
            State { cpus: s1.cpus.insert(cpu, x1), ..s1 },
            State { cpus: s2.cpus.insert(cpu, x2), ..s2 },
            p,
        ),
{
    let (t1, t2) = (
        State { cpus: s1.cpus.insert(cpu, x1), ..s1 },
        State { cpus: s2.cpus.insert(cpu, x2), ..s2 },
    );
    assert forall|c: CpuId| #[trigger] runs_vp_of(t2, c, p) == runs_vp_of(t1, c, p) by {
        if c != cpu {
            assert(runs_vp_of(s2, c, p) == runs_vp_of(s1, c, p));
        }
    }
    assert forall|c: CpuId| #[trigger] runs_vp_of(t1, c, p) implies t2.cpus[c].mode
        == t1.cpus[c].mode by {
        if c != cpu {
            assert(runs_vp_of(s1, c, p));
        }
    }
    assert forall|d: DomainId| #[trigger] domain_of(t2, d, p) == domain_of(t1, d, p) by {
        assert(domain_of(s2, d, p) == domain_of(s1, d, p));
    }
    assert forall|d: DomainId| #[trigger] domain_of(t1, d, p) implies t2.domains[d]
        == t1.domains[d] by {
        assert(domain_of(s1, d, p));
    }
    assert forall|dev: DeviceId| #[trigger] device_of(t2, dev, p) == device_of(t1, dev, p) by {
        assert(device_of(s2, dev, p) == device_of(s1, dev, p));
    }
    assert forall|dev: DeviceId| #[trigger] device_of(t1, dev, p) implies t2.devices[dev]
        == t1.devices[dev] by {
        assert(device_of(s1, dev, p));
    }
}

/// Invalidating `p` alike keeps states that `p` can't tell apart so.
pub proof fn lemma_view_shrunk(s1: State, s2: State, p: PartitionId, a: Map<Gfn, Mapping>)
    requires
        keeps_view(s1, s2, p),
        s1.partitions.contains_key(p),
    ensures
        keeps_view(s1.shrunk(p, a), s2.shrunk(p, a), p),
{
    lemma_view_parts(s1, s2, s1.shrunk(p, a), s2.shrunk(p, a), p);
}

/// Updating `p`'s domains alike, on top of states `h1` and `h2` that keep each other's views and
/// keep `s1`'s and `s2`'s domains and devices, keeps the states' views alike.
pub proof fn lemma_view_domains(
    s1: State,
    s2: State,
    h1: State,
    h2: State,
    t1: State,
    t2: State,
    p: PartitionId,
)
    requires
        keeps_view(s1, s2, p),
        keeps_view(h1, h2, p),
        h1.domains == s1.domains,
        h2.domains == s2.domains,
        h1.devices == s1.devices,
        h2.devices == s2.devices,
        t1 == (State { frames: t1.frames, domains: t1.domains, iotlb: t1.iotlb, ..h1 }),
        t2 == (State { frames: t2.frames, domains: t2.domains, iotlb: t2.iotlb, ..h2 }),
        t1.domains.dom() == s1.domains.dom(),
        t2.domains.dom() == s2.domains.dom(),
        forall|d: DomainId| #[trigger]
            t1.domains.contains_key(d) ==> t1.domains[d].owner == s1.domains[d].owner,
        forall|d: DomainId| #[trigger]
            t2.domains.contains_key(d) ==> t2.domains[d].owner == s2.domains[d].owner,
        forall|d: DomainId| #[trigger] domain_of(s1, d, p) ==> t2.domains[d] == t1.domains[d],
    ensures
        keeps_view(t1, t2, p),
{
    assert forall|d: DomainId| #[trigger] domain_of(t1, d, p) == domain_of(s1, d, p) by {
        if t1.domains.contains_key(d) {
            assert(t1.domains[d].owner == s1.domains[d].owner);
        }
    }
    assert forall|d: DomainId| #[trigger] domain_of(t2, d, p) == domain_of(s2, d, p) by {
        if t2.domains.contains_key(d) {
            assert(t2.domains[d].owner == s2.domains[d].owner);
        }
    }
    assert forall|d: DomainId| #[trigger] domain_of(t2, d, p) == domain_of(t1, d, p) by {
        assert(domain_of(s2, d, p) == domain_of(s1, d, p));
        assert(domain_of(t1, d, p) == domain_of(s1, d, p));
        assert(domain_of(t2, d, p) == domain_of(s2, d, p));
    }
    assert forall|d: DomainId| #[trigger] domain_of(t1, d, p) implies t2.domains[d]
        == t1.domains[d] by {
        assert(domain_of(t1, d, p) == domain_of(s1, d, p));
    }
    assert forall|dev: DeviceId| #[trigger] device_of(t2, dev, p) == device_of(t1, dev, p) by {
        assert(device_of(s2, dev, p) == device_of(s1, dev, p));
        if s1.devices.contains_key(dev) {
            assert(domain_of(t1, s1.devices[dev], p) == domain_of(s1, s1.devices[dev], p));
        }
        if s2.devices.contains_key(dev) {
            assert(domain_of(t2, s2.devices[dev], p) == domain_of(s2, s2.devices[dev], p));
        }
    }
    assert forall|dev: DeviceId| #[trigger] device_of(t1, dev, p) implies t2.devices[dev]
        == t1.devices[dev] by {
        assert(domain_of(t1, s1.devices[dev], p) == domain_of(s1, s1.devices[dev], p));
        assert(device_of(s1, dev, p));
    }
    assert forall|c: CpuId| #[trigger] runs_vp_of(t2, c, p) == runs_vp_of(t1, c, p) by {
        assert(runs_vp_of(h2, c, p) == runs_vp_of(h1, c, p));
    }
    assert forall|c: CpuId| #[trigger] runs_vp_of(t1, c, p) implies t2.cpus[c].mode
        == t1.cpus[c].mode by {
        assert(runs_vp_of(h1, c, p));
    }
    assert forall|r: IrqRoute| r.target.partition == p implies (#[trigger] t2.routes.contains(r)
        == t1.routes.contains(r)) by {
        assert(h2.routes.contains(r) == h1.routes.contains(r));
    }
}

} // verus!
