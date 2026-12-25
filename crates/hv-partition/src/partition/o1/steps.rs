// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's own steps that keep `system_ok` between calls (T4's O1, decision (B) of 2026-12-03).
//!
//! - The run loop's protocol steps on a CPU: its publish of the partition that it dispatches next
//!   (`lemma_system_publish`), its check of that partition's generation (`lemma_system_check`),
//!   its flush of it (`lemma_system_flush`), its enter (`lemma_system_enter`), and the two halves
//!   of a purge (`lemma_system_begin_purge`, `lemma_system_purge`). Each changes only that CPU's
//!   protocol state and cache (`lemma_system_cpu`).
//! - Between its publish and its enter, and during a refresh, before a re-entry or for an NMI, a
//!   CPU runs hv: `system_ok` asks only its protocol state.
//! - What happens without the table's lock (`lemma_system_unlocked`): a VP's run, an exit that hv
//!   handles, an injection, an IPI, and the two steps of hv-spec's that switch a CPU, a dispatch's
//!   DispatchVp step, to the child, and the exit that ends it, to the root. From each of those to
//!   the CPU's next enter, hv-spec and the protocol have the CPU in different partitions, and it
//!   runs hv, so `system_ok` asks only its protocol state (`running_ok`). hv-spec takes the exit by
//!   the park of the child's VP, so no other CPU's dispatch of the VP, or call on it, finds it
//!   running in hv-spec.
//! - hv's calls that change no EPT (`lemma_system_same`).

use hv_hwspec::addr::PhysMem;
use hv_shootdown::protocol::{Local, Phase, ShootdownProtocol};
use hv_shootdown::refinement::{abs_cpu, protocol_ok};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::State;
use hv_spec::system::lock::guarded_alike;
use vstd::prelude::*;

use super::system::with_cpu;
use super::*;
use crate::partition::t4::settle;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// A step that changes only CPU `c`'s protocol state, to `l`, its cache, its context, and
    /// hv-spec's view of it, from `st` to `st2`, keeps `system_ok`: `l` is within cache model `C`,
    /// with c's new cache, and if `c` runs a partition after the step, hv-spec's CPU is the
    /// protocol's, it runs that partition, and its context names that partition's pointer.
    pub proof fn lemma_system_cpu<C: CacheModel>(
        &self,
        st: State,
        st2: State,
        s: ShootdownProtocol::State,
        s2: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        tlbs2: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        ctxs2: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
        l: Local,
    )
        requires
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            self.runs(st2),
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
            self.cpu_ok::<C>(l, s.gens, tlbs2(c), self.dead(), caps, eptp),
            st2.cpus.contains_key(c) ==> self.running_ok::<C>(st2, s2, ctxs2, eptp, c),
        ensures
            self.system_ok::<C>(st2, s2, tlbs2, ctxs2, pm, caches, caps, eptp),
    {
        assert forall|d: CpuId| #[trigger] s2.local.contains_key(d) implies self.cpu_ok::<C>(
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
        assert forall|d: CpuId| #[trigger] st2.cpus.contains_key(d) implies self.running_ok::<C>(
            st2,
            s2,
            ctxs2,
            eptp,
            d,
        ) by {
            assert(st.cpus.contains_key(d));
            if d != c {
                assert(self.running_ok::<C>(st, s, ctxs, eptp, d));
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
    pub proof fn lemma_system_publish<C: CacheModel>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
        q: nat,
        s2: ShootdownProtocol::State,
    )
        requires
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            s.local.contains_key(c),
            s2.local == s.local.insert(c, Local { phase: Phase::Published { p: q }, ..s.local[c] }),
            s2.gens == s.gens,
            protocol_ok(s2),
            self.agrees(s2),
        ensures
            self.system_ok::<C>(st, s2, tlbs, ctxs, pm, caches, caps, eptp),
    {
        let l = Local { phase: Phase::Published { p: q }, ..s.local[c] };
        self.lemma_cpu_publish::<C>(s.local[c], s.gens, tlbs(c), q, self.dead(), caps, eptp);
        self.lemma_system_cpu::<C>(
            st,
            st,
            s,
            s2,
            tlbs,
            tlbs,
            ctxs,
            ctxs,
            pm,
            caches,
            caps,
            eptp,
            c,
            l,
        );
    }

    /// CPU `c` reads generation `s.gens[p]` of partition `p`: the one that it published, or, in
    /// the refresh before a re-entry, the one that it runs (`lemma_cpu_check`).
    pub proof fn lemma_system_check<C: CacheModel>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
        p: nat,
        s2: ShootdownProtocol::State,
    )
        requires
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            s.local.contains_key(c),
            s2.local == s.local.insert(
                c,
                Local { phase: Phase::Checked { p, g: s.gens[p] }, ..s.local[c] },
            ),
            s2.gens == s.gens,
            protocol_ok(s2),
            self.agrees(s2),
        ensures
            self.system_ok::<C>(st, s2, tlbs, ctxs, pm, caches, caps, eptp),
    {
        let l = s.local[c];
        self.cpus.lemma_view();
        assert(l.ok(s.gens, s.last));
        assert forall|q: nat, t: nat| #[trigger] l.tlb.contains((q, t)) implies t <= s.gens[q] by {
            assert(l.tlb.contains((q, t)));
        }
        self.lemma_cpu_check::<C>(l, s.gens, tlbs(c), p, self.dead(), caps, eptp);
        let l2 = Local { phase: Phase::Checked { p, g: s.gens[p] }, ..l };
        self.lemma_system_cpu::<C>(
            st,
            st,
            s,
            s2,
            tlbs,
            tlbs,
            ctxs,
            ctxs,
            pm,
            caches,
            caps,
            eptp,
            c,
            l2,
        );
    }

    /// CPU `c` flushes partition `p` at generation `g`: it flushes the root that p's pointer names
    /// (INVEPT under VMX), from its cache `tlbs(c)` to `tlb` (`lemma_cpu_flush`). It does so in hv, after its check and before
    /// its enter.
    pub proof fn lemma_system_flush<C: CacheModel>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
        p: PartitionId,
        g: nat,
        tlb: C::State,
        s2: ShootdownProtocol::State,
    )
        requires
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            s.local.contains_key(c),
            !(s.local[c].phase is Inside),
            C::flushes(tlbs(c), tlb, eptp(p)),
            s2.local == s.local.insert(c, s.local[c].flush(p, g)),
            s2.gens == s.gens,
            protocol_ok(s2),
            self.agrees(s2),
        ensures
            self.system_ok::<C>(st, s2, with_cpu(tlbs, c, tlb), ctxs, pm, caches, caps, eptp),
    {
        let l = s.local[c];
        self.lemma_cpu_flush::<C>(l, s.gens, tlbs(c), tlb, p, g, self.dead(), caps, eptp);
        let tlbs2 = with_cpu(tlbs, c, tlb);
        assert(tlbs2(c) == tlb);
        assert forall|d: CpuId| d != c implies #[trigger] tlbs2(d) == tlbs(d) by {}
        self.lemma_system_cpu::<C>(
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
    /// later (`lemma_cpu_enter`). The machine is then in `st` with each CPU's cache the protocol's
    /// where the CPU is inside the partition that hv-spec has it run (`settle`):
    /// - before an entry, that's `p`: at a dispatch's first enter, since DispatchVp's step; at each
    ///   re-entry; and as `c` enters the root again, since the exit that ended its dispatch
    ///   (`lemma_system_unlocked`). Then c's context, `ctxs2(c)`, names p's pointer;
    /// - an NMI's refresh enters the partition that `c` publishes, which may be another one: the
    ///   root's, after DispatchVp's step, or the child's, after that exit. hv runs on after it, so
    ///   nothing is asked of c's context (`running_ok`).
    pub proof fn lemma_system_enter<C: CacheModel>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
        p: PartitionId,
        g: nat,
        s2: ShootdownProtocol::State,
        ctxs2: spec_fn(CpuId) -> C::Ctx,
    )
        requires
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            s.local.contains_key(c),
            s.local[c].phase == (Phase::Checked { p, g }),
            s.local[c].flushed_gen(p) >= g,
            s2.local == s.local.insert(
                c,
                Local {
                    phase: Phase::Inside { p },
                    tlb: s.local[c].tlb.insert((p, s.local[c].flushed_gen(p))),
                    ..s.local[c]
                },
            ),
            protocol_ok(s2),
            self.agrees(s2),
            forall|d: CpuId| d != c ==> #[trigger] ctxs2(d) == ctxs(d),
            st.cpus.contains_key(c) && st.running(c).partition == p ==> C::ptr(ctxs2(c)) == eptp(p),
        ensures
            self.system_ok::<C>(
                settle(st, s2, self.history()),
                s2,
                tlbs,
                ctxs2,
                pm,
                caches,
                caps,
                eptp,
            ),
    {
        let st2 = settle(st, s2, self.history());
        // The partition that `c` enters is the root, or a live child.
        self.lemma_running(self.unrun(st), s2, c, p);
        // The other CPUs' caches are the protocol's already, or stay as they are.
        assert forall|d: CpuId| #[trigger] st.cpus.contains_key(d) implies s2.local.contains_key(d)
            && (d != c ==> st2.cpus[d] == st.cpus[d]) by {
            assert(self.running_ok::<C>(st, s, ctxs, eptp, d));
            if d != c {
                assert(s2.local[d] == s.local[d]);
                assert(abs_cpu(s2, self.history(), d, st.cpus[d].mode) == abs_cpu(
                    s,
                    self.history(),
                    d,
                    st.cpus[d].mode,
                ));
            }
        }
        self.lemma_settle(st, s2);
        let l = s.local[c];
        self.cpus.lemma_view();
        assert(l.ok(s.gens, s.last));
        assert forall|t: nat| #[trigger] l.tlb.contains((p, t)) implies t == l.flushed_gen(p) by {
            assert(l.tlb.contains((p, t)));
        }
        self.lemma_cpu_enter::<C>(l, s.gens, tlbs(c), p, g, self.dead(), caps, eptp);
        let l2 = Local {
            phase: Phase::Inside { p },
            tlb: l.tlb.insert((p, l.flushed_gen(p))),
            ..l
        };
        self.lemma_system_cpu::<C>(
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

    /// What happens without the table's lock keeps `system_ok`. It takes hv-spec's state from `st`
    /// to `st2`, leaves what the lock guards as it is (`guarded_alike`), and keeps hv-spec's
    /// invariant, as hv-spec's steps that don't need the lock do (hv-spec's
    /// `system::lock::proofs::lemma_runs_alike`). And it changes no CPU that the protocol has
    /// inside the partition that `st2` has the CPU run:
    /// - a VP's run, an exit that hv handles, an injection, or an IPI changes no CPU;
    /// - DispatchVp's step switches its CPU to the child's VP, by the dispatch's first enter, so
    ///   the protocol doesn't have the CPU in the child yet;
    /// - the exit that ends the dispatch, however it does (`exit::to_root` or `exit::halt_stop`),
    ///   switches the CPU to the root after that enter, so the protocol doesn't have the CPU in the
    ///   root any more, even if the enter found the child closing.
    ///
    /// A CPU that a step switched runs hv until its next enter (`lemma_system_enter`): it fills
    /// nothing, and writes as no guest. hv-spec takes both steps where hv decides them. That may be
    /// before the enter, or before the park of the child's VP, since another CPU may change what
    /// the step reads after that.
    pub proof fn lemma_system_unlocked<C: CacheModel>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        st2: State,
    )
        requires
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            guarded_alike(st, st2),
            inv(st2),
            forall|c: CpuId| #[trigger]
                st2.cpus.contains_key(c) && s.local[c].phase == (Phase::Inside {
                    p: st2.running(c).partition,
                }) ==> st2.cpus[c] == st.cpus[c],
        ensures
            self.system_ok::<C>(st2, s, tlbs, ctxs, pm, caches, caps, eptp),
    {
        self.lemma_runs_alike(st, st2);
        assert forall|c: CpuId| #[trigger] st2.cpus.contains_key(c) implies self.running_ok::<C>(
            st2,
            s,
            ctxs,
            eptp,
            c,
        ) by {
            assert(st.cpus.contains_key(c));
            assert(self.running_ok::<C>(st, s, ctxs, eptp, c));
        }
    }

    /// CPU `c` reads the last purge round, `r`, before it purges its TLB. Its pairs and its
    /// flushes stay, so `system_ok` does.
    pub proof fn lemma_system_begin_purge<C: CacheModel>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
        r: nat,
        s2: ShootdownProtocol::State,
    )
        requires
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            s.local.contains_key(c),
            s2.local == s.local.insert(c, Local { purging: Some(r), ..s.local[c] }),
            s2.gens == s.gens,
            protocol_ok(s2),
            self.agrees(s2),
        ensures
            self.system_ok::<C>(st, s2, tlbs, ctxs, pm, caches, caps, eptp),
    {
        let l = s.local[c];
        let l2 = Local { purging: Some(r), ..l };
        assert(self.cpu_ok::<C>(l, s.gens, tlbs(c), self.dead(), caps, eptp));
        cpu::lemma_paired_more::<C>(l, l2, tlbs(c), eptp);
        assert forall|p: PartitionId| #[trigger] l2.clean(p) implies l.clean(p) by {
            assert forall|t: nat| !#[trigger] l.tlb.contains((p, t)) by {
                assert(!l2.tlb.contains((p, t)));
            }
        }
        assert(self.cpu_ok::<C>(l2, s.gens, tlbs(c), self.dead(), caps, eptp));
        if st.cpus.contains_key(c) && l.phase is Inside {
            assert(abs_cpu(s2, self.history(), c, st.cpus[c].mode) == abs_cpu(
                s,
                self.history(),
                c,
                st.cpus[c].mode,
            ));
        }
        self.lemma_system_cpu::<C>(
            st,
            st,
            s,
            s2,
            tlbs,
            tlbs,
            ctxs,
            ctxs,
            pm,
            caches,
            caps,
            eptp,
            c,
            l2,
        );
    }

    /// CPU `c` purges its TLB, after a flush of every root (INVEPT all-context under VMX) that left
    /// its cache with nothing under any root (`lemma_cpu_empty`): it keeps only its pair for the partition that it runs,
    /// if any. hv-spec's view of it is `st2`, with the other CPUs as they were.
    pub proof fn lemma_system_purge<C: CacheModel>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
        s2: ShootdownProtocol::State,
        st2: State,
    )
        requires
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            s.local.contains_key(c),
            C::tagged(tlbs(c), |r: u64| false),
            s2.local == s.local.insert(
                c,
                Local { tlb: s.local[c].purged(), purging: None, ..s.local[c] },
            ),
            s2.gens == s.gens,
            protocol_ok(s2),
            self.agrees(s2),
            self.runs(st2),
            inv(st2),
            st2.cpus.dom() == st.cpus.dom(),
            forall|d: CpuId| #[trigger]
                st2.cpus.contains_key(d) && d != c ==> st2.cpus[d] == st.cpus[d],
            st2.cpus.contains_key(c) && s.local[c].phase is Inside ==> {
                &&& st2.cpus[c].mode == st.cpus[c].mode
                &&& s.local[c].phase == (Phase::Inside { p: st.running(c).partition })
                    ==> st2.cpus[c] == abs_cpu(s2, self.history(), c, st2.cpus[c].mode)
            },
        ensures
            self.system_ok::<C>(st2, s2, tlbs, ctxs, pm, caches, caps, eptp),
    {
        let l2 = Local { tlb: s.local[c].purged(), purging: None, ..s.local[c] };
        self.lemma_cpu_empty::<C>(l2, s.gens, tlbs(c), self.dead(), caps, eptp);
        self.lemma_system_cpu::<C>(
            st,
            st2,
            s,
            s2,
            tlbs,
            tlbs,
            ctxs,
            ctxs,
            pm,
            caches,
            caps,
            eptp,
            c,
            l2,
        );
    }

    /// A call that changes no EPT, from table `self` to `t2` and from hv-spec's `st` to `st2`, with
    /// the same CPUs, keeps `system_ok`: every partition with an EPT keeps it, with its root, its
    /// history, its bounds and each generation's start, and the quarantine's tables, the coverage
    /// history and the root's domain stay. Calls on properties, VPs and stats are such calls.
    pub proof fn lemma_system_same<C: CacheModel>(
        &self,
        t2: &Self,
        st: State,
        st2: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            t2.runs(st2),
            inv(st2),
            t2.agrees(s),
            st2.cpus == st.cpus,
            t2.history() == self.history(),
            t2.dead() == self.dead(),
            t2.domain() == self.domain(),
            forall|p: PartitionId| #[trigger] t2.ept_partition(p) == self.ept_partition(p),
            forall|p: PartitionId| #[trigger] t2.ept_history(p) == self.ept_history(p),
            forall|p: PartitionId| #[trigger] t2.ept_root(p) == self.ept_root(p),
            forall|p: PartitionId| #[trigger] t2.ept_max_leaf(p) == self.ept_max_leaf(p),
            forall|p: PartitionId| #[trigger] t2.ept_max_phys(p) == self.ept_max_phys(p),
            forall|p: PartitionId, g: nat| #[trigger] t2.start(p, g) == self.start(p, g),
        ensures
            t2.system_ok::<C>(st2, s, tlbs, ctxs, pm, caches, caps, eptp),
    {
        assert forall|c: CpuId| #[trigger] s.local.contains_key(c) implies t2.cpu_ok::<C>(
            s.local[c],
            s.gens,
            tlbs(c),
            t2.dead(),
            caps,
            eptp,
        ) by {
            assert(self.cpu_ok::<C>(s.local[c], s.gens, tlbs(c), self.dead(), caps, eptp));
        }
        assert(t2.mem_ok::<C>(pm));
        assert(t2.eptps_ok::<C>(eptp, caps));
        // Each EPT, its root and each generation's start stay, and so does each partition's
        // generation, which the same protocol state holds.
        self.cpus.lemma_view();
        t2.cpus.lemma_view();
        assert forall|p: PartitionId| #[trigger] t2.ept_partition(p) implies t2.settled(p) by {
            assert(self.ept_partition(p));
            assert(self.settled(p));
            assert(t2.generation(p) == self.generation(p));
            assert(t2.ept_rta(p) == self.ept_rta(p));
        }
    }
}

} // verus!
