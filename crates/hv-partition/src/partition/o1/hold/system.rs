// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Every CPU at the end of a hold of the partition table's lock that changes EPTs (T4's O1, option
//! (B') of 2026-12-04): what each one caches is what hv-paging's model allows for the table that
//! the hold left (`lemma_hold_cpus`), from its own trace through the hold
//! (`call::lemma_hold_cpu`).

use hv_hwspec::addr::PhysMem;
use hv_hwspec::ept::EptCaps;
use hv_hwspec::tlb::TlbState;
use hv_shootdown::protocol::ShootdownProtocol;
use hv_spec::prim::*;
use hv_spec::state::State;
use vstd::prelude::*;

use super::super::*;
use super::{CpuTrace, Timeline};

verus! {

/// What each CPU caches at the end of its trace, `trs(c)` for CPU `c`.
pub open spec fn trace_ends(trs: spec_fn(CpuId) -> CpuTrace) -> spec_fn(CpuId) -> TlbState {
    |c: CpuId| (trs(c).tlbs)(trs(c).len)
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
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
}

} // verus!
