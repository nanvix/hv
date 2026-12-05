// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Every CPU at the end of a hold of the partition table's lock that changes EPTs (T4's O1, option
//! (B') of 2026-12-04): what each one caches is what hv-paging's model allows for the table that
//! the hold left (`lemma_hold_cpus`), from its own trace through the hold
//! (`call::lemma_hold_cpu`). With each EPT `settled` at the hold's end, which `kept` gives, the
//! hold keeps the machine between calls (`lemma_system_hold`).

use hv_hwspec::addr::PhysMem;
use hv_hwspec::ept::EptCaps;
use hv_hwspec::iotlb::VtdCache;
use hv_hwspec::tlb::{TlbContext, TlbState};
use hv_shootdown::protocol::{Phase, ShootdownProtocol};
use hv_shootdown::refinement::{abs_cpu, protocol_ok};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::State;
use vstd::prelude::*;

use super::super::call::{kept, lemma_settled_kept};
use super::super::*;
use super::{CpuTrace, Timeline};

verus! {

/// What each CPU caches at the end of its trace, `trs(c)` for CPU `c`.
pub open spec fn trace_ends(trs: spec_fn(CpuId) -> CpuTrace) -> spec_fn(CpuId) -> TlbState {
    |c: CpuId| (trs(c).tlbs)(trs(c).len)
}

impl<A: AddressSpace<F = Ept>, S: Shootdown, E: RootEpt<F = Ept>, I: Iommu, V: Vps> Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    /// CPU `c`'s trace `tr` through a hold from table `self` to table `t2`, with timeline `tl`, is
    /// one that `call::lemma_hold_cpu` takes: it starts where the protocol's state `s` and the
    /// caches `tlbs` leave the CPU, and ends where `s2` leaves it, under H1 and the timeline
    /// (`hold_ok`), and the CPU ends holding pairs only of partitions that the hold keeps.
    pub open(in crate::partition) spec fn hold_trace(
        &self,
        t2: Self,
        s: ShootdownProtocol::State,
        s2: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> TlbState,
        caps: EptCaps,
        eptp2: spec_fn(PartitionId) -> u64,
        dead2: spec_fn(PartitionId) -> Set<u64>,
        pms: spec_fn(PartitionId, int) -> PhysMem,
        c: CpuId,
        tr: CpuTrace,
        tl: Timeline,
    ) -> bool {
        &&& tr.ok(caps, eptp2)
        &&& tl.ok(tr)
        &&& self.hold_timeline(t2, s, tl)
        &&& self.hold_ok(t2, tr, tl, eptp2, dead2, pms)
        &&& (tr.tlbs)(0) == tlbs(c)
        &&& (tr.ls)(0) == s.local[c]
        &&& (tr.ls)(tr.len) == s2.local[c]
        &&& forall|q: nat, g: nat| #[trigger]
            s2.local[c].tlb.contains((q, g)) ==> t2.same_partition(*self, q)
    }

    /// What every CPU caches at the end of a hold, through which `trs(c)` traces CPU `c` with
    /// timeline `tls(c)`, is what hv-paging's model allows for the table that the hold left
    /// (`cpus_ok`): `call::lemma_hold_cpu` for each CPU, which the hold's protocol steps neither
    /// add nor remove.
    pub(in crate::partition) proof fn lemma_hold_cpus(
        &self,
        t2: Self,
        st: State,
        st2: State,
        s: ShootdownProtocol::State,
        s2: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> TlbState,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
        eptp2: spec_fn(PartitionId) -> u64,
        dead2: spec_fn(PartitionId) -> Set<u64>,
        pms: spec_fn(PartitionId, int) -> PhysMem,
        trs: spec_fn(CpuId) -> CpuTrace,
        tls: spec_fn(CpuId) -> Timeline,
    )
        requires
            self.hold_tables(t2, st, st2, s, s2, caps, eptp, eptp2),
            self.cpus_ok(s, tlbs, caps, eptp),
            s2.local.dom() == s.local.dom(),
            forall|c: CpuId| #[trigger]
                s.local.contains_key(c) ==> self.hold_trace(
                    t2,
                    s,
                    s2,
                    tlbs,
                    caps,
                    eptp2,
                    dead2,
                    pms,
                    c,
                    trs(c),
                    tls(c),
                ),
        ensures
            t2.cpus_ok(s2, trace_ends(trs), caps, eptp2),
    {
        assert forall|c: CpuId| #[trigger] s2.local.contains_key(c) implies t2.cpu_ok(
            s2.local[c],
            s2.gens,
            trace_ends(trs)(c),
            t2.dead(),
            caps,
            eptp2,
        ) by {
            assert(s.local.contains_key(c));
            assert(self.hold_trace(t2, s, s2, tlbs, caps, eptp2, dead2, pms, c, trs(c), tls(c)));
            self.lemma_hold_cpu(
                t2,
                st,
                st2,
                s,
                s2,
                caps,
                eptp,
                eptp2,
                c,
                trs(c),
                tls(c),
                dead2,
                pms,
            );
        }
    }

    /// A hold of the table's lock that changes EPTs, from table `self` to table `t2`, keeps the
    /// machine between calls (`system_ok`), with each CPU's caches at the end of its trace:
    /// - each EPT is `settled` at the hold's end: `kept` carries it from the hold's start for the
    ///   partitions that the hold keeps (`lemma_settled_kept`), and gives it for the children that
    ///   the hold creates;
    /// - what every CPU caches is what hv-paging's model allows (`lemma_hold_cpus`);
    /// - the rest are premises: the table and the protocol's state at the end, which the call and
    ///   the protocol give; the running clause, which the run loop's glue is to give, since it
    ///   takes hv-spec's steps for the CPUs' protocol steps during the hold; the EPT pointers,
    ///   which keep those of the partitions that the hold keeps; and `memory_ok`.
    pub(in crate::partition) proof fn lemma_system_hold(
        &self,
        t2: Self,
        st: State,
        st2: State,
        s: ShootdownProtocol::State,
        s2: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> TlbState,
        ctxs: spec_fn(CpuId) -> TlbContext,
        ctxs2: spec_fn(CpuId) -> TlbContext,
        pm: PhysMem,
        pm2: PhysMem,
        caches: spec_fn(nat) -> VtdCache,
        caches2: spec_fn(nat) -> VtdCache,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
        eptp2: spec_fn(PartitionId) -> u64,
        dead2: spec_fn(PartitionId) -> Set<u64>,
        pms: spec_fn(PartitionId, int) -> PhysMem,
        trs: spec_fn(CpuId) -> CpuTrace,
        tls: spec_fn(CpuId) -> Timeline,
    )
        requires
            self.system_ok(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            t2.refines(st2),
            inv(st2),
            protocol_ok(s2),
            t2.agrees(s2),
            forall|c: CpuId| #[trigger]
                st2.cpus.contains_key(c) ==> s2.local.contains_key(c) && (
                s2.local[c].phase is Inside ==> {
                    &&& st2.cpus[c] == abs_cpu(s2, t2.history(), c, st2.cpus[c].mode)
                    &&& s2.local[c].phase == (Phase::Inside { p: st2.running(c).partition })
                    &&& ctxs2(c).eptp == eptp2(st2.running(c).partition)
                }),
            t2.eptps_ok(eptp2, caps),
            t2.memory_ok(pm2, caches2),
            kept(t2, *self),
            forall|p: PartitionId| #[trigger] self.ept_partition(p) ==> eptp2(p) == eptp(p),
            s2.local.dom() == s.local.dom(),
            forall|c: CpuId| #[trigger]
                s.local.contains_key(c) ==> self.hold_trace(
                    t2,
                    s,
                    s2,
                    tlbs,
                    caps,
                    eptp2,
                    dead2,
                    pms,
                    c,
                    trs(c),
                    tls(c),
                ),
        ensures
            t2.system_ok(st2, s2, trace_ends(trs), ctxs2, pm2, caches2, caps, eptp2),
    {
        assert forall|p: PartitionId| #[trigger] t2.ept_partition(p) implies t2.settled(p) by {
            if t2.same_partition(*self, p) {
                assert(self.ept_partition(p));
                lemma_settled_kept(t2, *self, p);
            }
        }
        self.lemma_hold_cpus(t2, st, st2, s, s2, tlbs, caps, eptp, eptp2, dead2, pms, trs, tls);
    }
}

} // verus!
