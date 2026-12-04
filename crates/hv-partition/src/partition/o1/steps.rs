// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's own steps that keep `system_ok` between calls (T4's O1, decision (B) of 2026-12-03).
//!
//! - The run loop's protocol steps on a CPU: its publish of the partition that it dispatches next
//!   (`lemma_system_publish`), its check of that partition's generation (`lemma_system_check`),
//!   its flush of it (`lemma_system_flush`), and its enter (`lemma_system_enter`). Each changes
//!   only that CPU's protocol state and cache (`lemma_system_cpu`).
//! - Between its publish and its enter, and during the refresh before each re-entry, a CPU runs
//!   hv: `system_ok` asks only its protocol state. hv-spec switches the CPU's VP, with the catch-up
//!   for the new partition, at the enter, which takes hv-spec's new state as given: the
//!   linearization of DispatchVp and of a child's exit to the root, or hv-spec's state as it was at
//!   a re-entry.

use hv_hwspec::addr::PhysMem;
use hv_hwspec::ept::EptCaps;
use hv_hwspec::iotlb::VtdCache;
use hv_hwspec::tlb::{InveptType, TlbContext, TlbState, invept};
use hv_shootdown::protocol::{Local, Phase, ShootdownProtocol};
use hv_shootdown::refinement::{abs_cpu, protocol_ok};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::State;
use vstd::prelude::*;

use super::system::with_cpu;
use super::*;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// A step that changes only CPU `c`'s protocol state, to `l`, its cache, its context, and
    /// hv-spec's view of it, from `st` to `st2`, keeps `system_ok`: `l` is within hv-paging's model
    /// with c's new cache, and if `c` runs a partition after the step, hv-spec's CPU is the
    /// protocol's, it runs that partition, and its context is on that partition's EPT pointer.
    pub proof fn lemma_system_cpu(
        &self,
        st: State,
        st2: State,
        s: ShootdownProtocol::State,
        s2: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> TlbState,
        tlbs2: spec_fn(CpuId) -> TlbState,
        ctxs: spec_fn(CpuId) -> TlbContext,
        ctxs2: spec_fn(CpuId) -> TlbContext,
        pm: PhysMem,
        caches: spec_fn(nat) -> VtdCache,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
        l: Local,
    )
        requires
            self.system_ok(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            self.refines(st2),
            inv(st2),
            protocol_ok(s2),
            self.agrees(s2),
            s.local.contains_key(c),
            s2.local == s.local.insert(c, l),
            s2.gens == s.gens,
            st2.cpus.dom() == st.cpus.dom(),
            forall|d: CpuId| #[trigger]
                st2.cpus.contains_key(d) && d != c ==> st2.cpus[d] == st.cpus[d],
            forall|d: CpuId| d != c ==> #[trigger] tlbs2(d) == tlbs(d),
            forall|d: CpuId| d != c ==> #[trigger] ctxs2(d) == ctxs(d),
            self.cpu_ok(l, s.gens, tlbs2(c), self.dead(), caps, eptp),
            st2.cpus.contains_key(c) && l.phase is Inside ==> {
                &&& st2.cpus[c] == abs_cpu(s2, self.history(), c, st2.cpus[c].mode)
                &&& l.phase == (Phase::Inside { p: st2.running(c).partition })
                &&& ctxs2(c).eptp == eptp(st2.running(c).partition)
            },
        ensures
            self.system_ok(st2, s2, tlbs2, ctxs2, pm, caches, caps, eptp),
    {
        assert forall|d: CpuId| #[trigger] s2.local.contains_key(d) implies self.cpu_ok(
            s2.local[d],
            s2.gens,
            tlbs2(d),
            self.dead(),
            caps,
            eptp,
        ) by {
            if d != c {
                assert(s.local.contains_key(d));
                assert(s2.local[d] == s.local[d]);
                assert(tlbs2(d) == tlbs(d));
            }
        }
        assert forall|d: CpuId| #[trigger] st2.cpus.contains_key(d) implies s2.local.contains_key(d)
            && (s2.local[d].phase is Inside ==> {
            &&& st2.cpus[d] == abs_cpu(s2, self.history(), d, st2.cpus[d].mode)
            &&& s2.local[d].phase == (Phase::Inside { p: st2.running(d).partition })
            &&& ctxs2(d).eptp == eptp(st2.running(d).partition)
        }) by {
            assert(st.cpus.contains_key(d));
            if d != c {
                assert(st2.cpus[d] == st.cpus[d]);
                assert(s2.local[d] == s.local[d]);
                assert(ctxs2(d) == ctxs(d));
                assert(abs_cpu(s2, self.history(), d, st.cpus[d].mode) == abs_cpu(
                    s,
                    self.history(),
                    d,
                    st.cpus[d].mode,
                ));
            }
        }
    }

    /// CPU `c` publishes partition `q`, which it dispatches next (`lemma_cpu_publish`). It runs hv
    /// until it enters `q`.
    pub proof fn lemma_system_publish(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> TlbState,
        ctxs: spec_fn(CpuId) -> TlbContext,
        pm: PhysMem,
        caches: spec_fn(nat) -> VtdCache,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
        q: nat,
        s2: ShootdownProtocol::State,
    )
        requires
            self.system_ok(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            s.local.contains_key(c),
            s2.local == s.local.insert(c, Local { phase: Phase::Published { p: q }, ..s.local[c] }),
            s2.gens == s.gens,
            protocol_ok(s2),
            self.agrees(s2),
        ensures
            self.system_ok(st, s2, tlbs, ctxs, pm, caches, caps, eptp),
    {
        let l = Local { phase: Phase::Published { p: q }, ..s.local[c] };
        self.lemma_cpu_publish(s.local[c], s.gens, tlbs(c), q, self.dead(), caps, eptp);
        self.lemma_system_cpu(st, st, s, s2, tlbs, tlbs, ctxs, ctxs, pm, caches, caps, eptp, c, l);
    }

    /// CPU `c` reads generation `s.gens[p]` of partition `p`: the one that it published, or, in
    /// the refresh before a re-entry, the one that it runs (`lemma_cpu_check`).
    pub proof fn lemma_system_check(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> TlbState,
        ctxs: spec_fn(CpuId) -> TlbContext,
        pm: PhysMem,
        caches: spec_fn(nat) -> VtdCache,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
        p: nat,
        s2: ShootdownProtocol::State,
    )
        requires
            self.system_ok(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            s.local.contains_key(c),
            s2.local == s.local.insert(
                c,
                Local { phase: Phase::Checked { p, g: s.gens[p] }, ..s.local[c] },
            ),
            s2.gens == s.gens,
            protocol_ok(s2),
            self.agrees(s2),
        ensures
            self.system_ok(st, s2, tlbs, ctxs, pm, caches, caps, eptp),
    {
        let l = s.local[c];
        self.cpus.lemma_view();
        assert(l.ok(s.gens, s.last));
        assert forall|q: nat, t: nat| #[trigger] l.tlb.contains((q, t)) implies t <= s.gens[q] by {
            assert(l.tlb.contains((q, t)));
        }
        self.lemma_cpu_check(l, s.gens, tlbs(c), p, self.dead(), caps, eptp);
        let l2 = Local { phase: Phase::Checked { p, g: s.gens[p] }, ..l };
        self.lemma_system_cpu(st, st, s, s2, tlbs, tlbs, ctxs, ctxs, pm, caches, caps, eptp, c, l2);
    }

    /// CPU `c` flushes partition `p` at generation `g`, with INVEPT for p's EPT pointer, from its
    /// cache `tlbs(c)` to `tlb` (`lemma_cpu_flush`). It does so in hv, after its check and before
    /// its enter.
    pub proof fn lemma_system_flush(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> TlbState,
        ctxs: spec_fn(CpuId) -> TlbContext,
        pm: PhysMem,
        caches: spec_fn(nat) -> VtdCache,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
        p: PartitionId,
        g: nat,
        kind: InveptType,
        tlb: TlbState,
        s2: ShootdownProtocol::State,
    )
        requires
            self.system_ok(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            s.local.contains_key(c),
            !(s.local[c].phase is Inside),
            invept(tlbs(c), tlb, kind, eptp(p)),
            s2.local == s.local.insert(c, s.local[c].flush(p, g)),
            s2.gens == s.gens,
            protocol_ok(s2),
            self.agrees(s2),
        ensures
            self.system_ok(st, s2, with_cpu(tlbs, c, tlb), ctxs, pm, caches, caps, eptp),
    {
        let l = s.local[c];
        self.lemma_cpu_flush(l, s.gens, tlbs(c), tlb, kind, p, g, self.dead(), caps, eptp);
        let tlbs2 = with_cpu(tlbs, c, tlb);
        assert(tlbs2(c) == tlb);
        assert forall|d: CpuId| d != c implies #[trigger] tlbs2(d) == tlbs(d) by {}
        self.lemma_system_cpu(
            st,
            st,
            s,
            s2,
            tlbs,
            tlbs2,
            ctxs,
            ctxs,
            pm,
            caches,
            caps,
            eptp,
            c,
            l.flush(p, g),
        );
    }

    /// CPU `c` enters partition `p`, having read generation `g` of it and flushed it at `g` or
    /// later (`lemma_cpu_enter`). hv-spec's new state `st2` has `c` run a VP of `p`, as the
    /// protocol's CPU, with the other CPUs as they were, and the table refines it: the
    /// linearization of DispatchVp and of a child's exit to the root, or hv-spec's state as it was
    /// at a re-entry. c's context from then on, `ctxs2(c)`, is on p's EPT pointer.
    pub proof fn lemma_system_enter(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> TlbState,
        ctxs: spec_fn(CpuId) -> TlbContext,
        pm: PhysMem,
        caches: spec_fn(nat) -> VtdCache,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
        p: PartitionId,
        g: nat,
        s2: ShootdownProtocol::State,
        st2: State,
        ctxs2: spec_fn(CpuId) -> TlbContext,
    )
        requires
            self.system_ok(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            s.local.contains_key(c),
            s.local[c].phase == (Phase::Checked { p, g }),
            s.local[c].flushed_gen(p) >= g,
            self.ept_partition(p),
            s2.local == s.local.insert(
                c,
                Local {
                    phase: Phase::Inside { p },
                    tlb: s.local[c].tlb.insert((p, s.local[c].flushed_gen(p))),
                    ..s.local[c]
                },
            ),
            s2.gens == s.gens,
            protocol_ok(s2),
            self.agrees(s2),
            self.refines(st2),
            inv(st2),
            st2.cpus.dom() == st.cpus.dom(),
            forall|d: CpuId| #[trigger]
                st2.cpus.contains_key(d) && d != c ==> st2.cpus[d] == st.cpus[d],
            st2.cpus.contains_key(c) ==> {
                &&& st2.cpus[c] == abs_cpu(s2, self.history(), c, st2.cpus[c].mode)
                &&& st2.running(c).partition == p
            },
            forall|d: CpuId| d != c ==> #[trigger] ctxs2(d) == ctxs(d),
            ctxs2(c).eptp == eptp(p),
        ensures
            self.system_ok(st2, s2, tlbs, ctxs2, pm, caches, caps, eptp),
    {
        let l = s.local[c];
        self.cpus.lemma_view();
        assert(l.ok(s.gens, s.last));
        assert forall|t: nat| #[trigger] l.tlb.contains((p, t)) implies t == l.flushed_gen(p) by {
            assert(l.tlb.contains((p, t)));
        }
        self.lemma_cpu_enter(l, s.gens, tlbs(c), p, g, self.dead(), caps, eptp);
        let l2 = Local {
            phase: Phase::Inside { p },
            tlb: l.tlb.insert((p, l.flushed_gen(p))),
            ..l
        };
        self.lemma_system_cpu(
            st,
            st2,
            s,
            s2,
            tlbs,
            tlbs,
            ctxs,
            ctxs2,
            pm,
            caches,
            caps,
            eptp,
            c,
            l2,
        );
    }
}

} // verus!
