// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Every CPU at the end of a hold of the partition table's lock that changes EPTs (T4's O1, option
//! (B') of 2026-12-04): what each one caches is what hv-paging's model allows for the table that
//! the hold left (`lemma_hold_cpus`), from its own trace through the hold (`call::lemma_hold_cpu`).
//! With each EPT `settled` at the hold's end, which `kept` gives, the hold keeps the machine
//! between calls (`lemma_system_hold`). Its running clause holds of hv-spec's state at the hold's
//! end with the CPUs inside the partition that it has them run taken to be the protocol's
//! (`lemma_running_hold`), given how each such CPU came to be inside it, or parked, which the run
//! loop's glue gives. `lemma_system_call` joins them into one step of the run loop's induction, a
//! whole hold, whatever VPs the other CPUs enter, run, and park meanwhile.

use hv_hwspec::addr::PhysMem;
use hv_shootdown::protocol::{Phase, ShootdownProtocol};
use hv_shootdown::refinement::{abs_cpu, protocol_ok};
use hv_spec::env::caches_settle;
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::State;
use hv_spec::system::Step;
use hv_spec::system::lock::proofs::{lemma_alike_trans, lemma_runs_alike};
use hv_spec::system::lock::{guarded_alike, runs_unlocked};
use vstd::prelude::*;

use super::super::call::{kept, lemma_settled_kept};
use super::super::*;
use super::{CpuTrace, Timeline};
use crate::partition::t4::settle;

verus! {

/// What each CPU caches at the end of its trace, `trs(c)` for CPU `c`.
pub open spec fn trace_ends<C: CacheModel>(trs: spec_fn(CpuId) -> CpuTrace<C>) -> spec_fn(
    CpuId,
) -> C::State {
    |c: CpuId| (trs(c).tlbs)(trs(c).len)
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt<F = A::F>, I: Iommu, V: Vps> Partitions<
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
    pub open(in crate::partition) spec fn hold_trace<C: CacheModel>(
        &self,
        t2: Self,
        s: ShootdownProtocol::State,
        s2: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        caps: C::Caps,
        eptp2: spec_fn(PartitionId) -> u64,
        dead2: spec_fn(PartitionId) -> Set<u64>,
        pms: spec_fn(PartitionId, int) -> PhysMem,
        c: CpuId,
        tr: CpuTrace<C>,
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
    pub(in crate::partition) proof fn lemma_hold_cpus<C: CacheModel<F = A::F>>(
        &self,
        t2: Self,
        st: State,
        st2: State,
        s: ShootdownProtocol::State,
        s2: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        eptp2: spec_fn(PartitionId) -> u64,
        dead2: spec_fn(PartitionId) -> Set<u64>,
        pms: spec_fn(PartitionId, int) -> PhysMem,
        trs: spec_fn(CpuId) -> CpuTrace<C>,
        tls: spec_fn(CpuId) -> Timeline,
    )
        requires
            self.hold_tables::<C>(t2, st, st2, s, s2, caps, eptp, eptp2),
            self.cpus_ok::<C>(s, tlbs, caps, eptp),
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
            t2.cpus_ok::<C>(s2, trace_ends(trs), caps, eptp2),
    {
        assert forall|c: CpuId| #[trigger] s2.local.contains_key(c) implies t2.cpu_ok::<C>(
            s2.local[c],
            s2.gens,
            trace_ends(trs)(c),
            t2.dead(),
            caps,
            eptp2,
        ) by {
            assert(s.local.contains_key(c));
            assert(self.hold_trace(t2, s, s2, tlbs, caps, eptp2, dead2, pms, c, trs(c), tls(c)));
            self.lemma_hold_cpu::<C>(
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
    ///   the protocol give; the running clause, which `lemma_running_hold` gives for hv-spec's state
    ///   with the CPUs inside the partition that it has them run settled to the protocol's view,
    ///   from how the run loop's glue has each of them come to be inside it or parked; the EPT
    ///   pointers, which keep those of the partitions that the hold keeps; and `memory_ok`.
    pub(in crate::partition) proof fn lemma_system_hold<C: CacheModel<F = A::F>>(
        &self,
        t2: Self,
        st: State,
        st2: State,
        s: ShootdownProtocol::State,
        s2: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        ctxs2: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        pm2: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
        caches2: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        eptp2: spec_fn(PartitionId) -> u64,
        dead2: spec_fn(PartitionId) -> Set<u64>,
        pms: spec_fn(PartitionId, int) -> PhysMem,
        trs: spec_fn(CpuId) -> CpuTrace<C>,
        tls: spec_fn(CpuId) -> Timeline,
    )
        requires
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            t2.runs(st2),
            inv(st2),
            protocol_ok(s2),
            t2.agrees(s2),
            forall|c: CpuId| #[trigger]
                st2.cpus.contains_key(c) ==> t2.running_ok::<C>(st2, s2, ctxs2, eptp2, c),
            t2.eptps_ok::<C>(eptp2, caps),
            t2.memory_ok::<C>(pm2, caches2),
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
            t2.system_ok::<C>(st2, s2, trace_ends(trs), ctxs2, pm2, caches2, caps, eptp2),
    {
        assert forall|p: PartitionId| #[trigger] t2.ept_partition(p) implies t2.settled(p) by {
            if t2.same_partition(*self, p) {
                assert(self.ept_partition(p));
                lemma_settled_kept(t2, *self, p);
            }
        }
        self.lemma_hold_cpus::<C>(
            t2,
            self.unrun(st),
            t2.unrun(st2),
            s,
            s2,
            tlbs,
            caps,
            eptp,
            eptp2,
            dead2,
            pms,
            trs,
            tls,
        );
    }

    /// `system_ok`'s running clause at the end of a hold from table `self` to table `t2`, which
    /// `lemma_system_hold` takes, for hv-spec's state `st2` there: the state `st_m` that the hold's
    /// call and the other CPUs' VP switches and parks during it give, with each CPU inside the
    /// partition that `st_m` has it run taken to be the protocol's (`settle`, `t4::lemma_settle`),
    /// which hv-spec allows when the call returns (`caches_settle`). The run loop's glue gives each
    /// CPU that is inside a partition at the hold's end as one that either:
    /// - stayed inside it through the hold, in the VP of the hold's start and with its context's EPT
    ///   pointer, as the holder does, inside the root, whose mode the call keeps, and as a CPU does
    ///   that is still in its dispatcher since an exit, or since its dispatch's park;
    /// - switched during the hold into a VP of that partition, with that partition's EPT pointer;
    /// - or parked during the hold: hv-spec took it back to the root at its dispatch's park, while
    ///   the protocol has it inside the child until its next enter.
    /// One that stayed keeps the start's case: inside the partition that it runs, which has an EPT
    /// (`caches::lemma_running`), whose pointer the hold keeps, or parked. A parked one isn't
    /// settled, and asks nothing of its context.
    pub(in crate::partition) proof fn lemma_running_hold<C: CacheModel>(
        &self,
        t2: Self,
        st: State,
        st_m: State,
        st2: State,
        s: ShootdownProtocol::State,
        s2: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        ctxs2: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        eptp2: spec_fn(PartitionId) -> u64,
    )
        requires
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            t2.runs(st_m),
            inv(st_m),
            protocol_ok(s2),
            t2.agrees(s2),
            st2 == settle(st_m, s2, t2.history()),
            st_m.cpus.dom() == st.cpus.dom(),
            forall|p: PartitionId| #[trigger] self.ept_partition(p) ==> eptp2(p) == eptp(p),
            forall|c: CpuId| #[trigger]
                st_m.cpus.contains_key(c) ==> s2.local.contains_key(c) && (
                s2.local[c].phase is Inside ==> {
                    ||| {
                        &&& s2.local[c].phase == s.local[c].phase
                        &&& st_m.cpus[c].mode == st.cpus[c].mode
                        &&& C::ptr(ctxs2(c)) == C::ptr(ctxs(c))
                    }
                    ||| {
                        &&& s2.local[c].phase == (Phase::Inside { p: st_m.running(c).partition })
                        &&& C::ptr(ctxs2(c)) == eptp2(st_m.running(c).partition)
                    }
                    ||| {
                        &&& st_m.cpus[c].mode is Root
                        &&& s2.local[c].phase != (Phase::Inside { p: ROOT })
                    }
                }),
        ensures
            caches_settle(st_m, st2),
            t2.runs(st2),
            inv(st2),
            forall|c: CpuId| #[trigger]
                st2.cpus.contains_key(c) ==> t2.running_ok::<C>(st2, s2, ctxs2, eptp2, c),
    {
        // A CPU that stayed inside its partition keeps the start's case: inside the partition that
        // it runs, with the same EPT pointer, which the hold keeps, or parked.
        assert forall|c: CpuId| #[trigger]
            st_m.cpus.contains_key(c) && s2.local[c].phase is Inside implies {
            ||| {
                &&& s2.local[c].phase == (Phase::Inside { p: st_m.running(c).partition })
                &&& C::ptr(ctxs2(c)) == eptp2(st_m.running(c).partition)
            }
            ||| {
                &&& st_m.cpus[c].mode is Root
                &&& s2.local[c].phase != (Phase::Inside { p: ROOT })
            }
        } by {
            if s2.local[c].phase == s.local[c].phase && st_m.cpus[c].mode == st.cpus[c].mode
                && C::ptr(ctxs2(c)) == C::ptr(ctxs(c)) {
                assert(st.cpus.contains_key(c));
                assert(self.running_ok::<C>(st, s, ctxs, eptp, c));
                let p = st.running(c).partition;
                assert(st_m.running(c) == st.running(c));
                if s.local[c].phase == (Phase::Inside { p }) {
                    self.lemma_running(self.unrun(st), s, c, p);
                }
            }
        }
        t2.lemma_settle(st_m, s2);
        assert forall|c: CpuId| #[trigger] st2.cpus.contains_key(c) implies t2.running_ok::<C>(
            st2,
            s2,
            ctxs2,
            eptp2,
            c,
        ) by {
            assert(st_m.cpus.contains_key(c));
            assert(st2.running(c) == st_m.running(c));
            if s2.local[c].phase != (Phase::Inside { p: st_m.running(c).partition }) {
                assert(st2.cpus[c] == st_m.cpus[c]);
            }
        }
    }

    /// A whole hold of the table's lock, from table `self` to table `t2`, keeps the machine between
    /// calls (`system_ok`), while the other CPUs run children, enter them, and park them. The hold
    /// finds the table's view `view`, and leaves `post`. In what the lock guards, the machine's
    /// state agrees with the first at its start, and with the second at its end, so the next hold
    /// can start from there (a VMCALL's from `t4::lemma_next_call`'s view). The premises are:
    /// - the machine's steps, from `st` to `st_m`: steps that need no lock (`runs_unlocked`), to
    ///   `st_a`; the holder's own, to `st_b`; and steps that need no lock again. Then each CPU
    ///   inside the partition that it runs is taken to be the protocol's (`settle`);
    /// - the holder's step: it leaves the machine's state alike `post` if it found it alike `view`.
    ///   Each call that a hold makes has a lemma that gives this from the call's contract: a VMCALL
    ///   (hv-hypercall's `vmcall::proofs::lock::lemma_alike`), a child's write of its pages' MSRs
    ///   (`lemma_page_write_alike`), and the root's MTRR write (`lemma_retyped_alike`). A hold that
    ///   changes nothing that the lock guards gives it at once;
    /// - the call's: `t2.refines(post)` and `kept`, which each call of the table ensures;
    /// - the run loop's: how each CPU that's inside a partition at the hold's end got there. It
    ///   stayed through the hold, in its VP and context; or it entered the partition during the
    ///   hold, for the VP that it runs, with that partition's pointer; or it parked its child's VP
    ///   during the hold, and hasn't entered the root since;
    /// - the protocol's state, the EPT pointers, physical memory, and each CPU's trace through the
    ///   hold, as `lemma_system_hold` takes them.
    pub(in crate::partition) proof fn lemma_system_call<C: CacheModel<F = A::F>>(
        &self,
        t2: Self,
        view: State,
        post: State,
        st: State,
        before: Seq<Step>,
        st_a: State,
        st_b: State,
        later: Seq<Step>,
        st_m: State,
        s: ShootdownProtocol::State,
        s2: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        ctxs2: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        pm2: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
        caches2: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        eptp2: spec_fn(PartitionId) -> u64,
        dead2: spec_fn(PartitionId) -> Set<u64>,
        pms: spec_fn(PartitionId, int) -> PhysMem,
        trs: spec_fn(CpuId) -> CpuTrace<C>,
        tls: spec_fn(CpuId) -> Timeline,
    )
        requires
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            guarded_alike(view, st),
            runs_unlocked(st, before, st_a),
            guarded_alike(view, st_a) && inv(st_a) ==> guarded_alike(post, st_b) && inv(st_b),
            runs_unlocked(st_b, later, st_m),
            t2.refines(post),
            post.cpus.dom() == view.cpus.dom(),
            kept(t2, *self),
            forall|c: CpuId| #[trigger]
                st_m.cpus.contains_key(c) && s2.local[c].phase is Inside ==> {
                    ||| {
                        &&& s2.local[c].phase == s.local[c].phase
                        &&& st_m.cpus[c].mode == st.cpus[c].mode
                        &&& C::ptr(ctxs2(c)) == C::ptr(ctxs(c))
                    }
                    ||| {
                        &&& s2.local[c].phase == (Phase::Inside { p: st_m.running(c).partition })
                        &&& C::ptr(ctxs2(c)) == eptp2(st_m.running(c).partition)
                    }
                    ||| {
                        &&& st_m.cpus[c].mode is Root
                        &&& s2.local[c].phase != (Phase::Inside { p: ROOT })
                    }
                },
            protocol_ok(s2),
            t2.agrees(s2),
            s2.local.dom() == s.local.dom(),
            t2.eptps_ok::<C>(eptp2, caps),
            forall|p: PartitionId| #[trigger] self.ept_partition(p) ==> eptp2(p) == eptp(p),
            t2.memory_ok::<C>(pm2, caches2),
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
            t2.system_ok::<C>(
                settle(st_m, s2, t2.history()),
                s2,
                trace_ends(trs),
                ctxs2,
                pm2,
                caches2,
                caps,
                eptp2,
            ),
            guarded_alike(post, settle(st_m, s2, t2.history())),
    {
        let st2 = settle(st_m, s2, t2.history());
        lemma_runs_alike(st, before, st_a);
        lemma_alike_trans(view, st, st_a);
        lemma_runs_alike(st_b, later, st_m);
        lemma_alike_trans(post, st_b, st_m);
        t2.lemma_unrun(post);
        t2.lemma_runs_alike(post, st_m);
        assert forall|c: CpuId| #[trigger] st_m.cpus.contains_key(c) implies s2.local.contains_key(
            c,
        ) by {
            assert(st.cpus.contains_key(c));
            assert(self.running_ok::<C>(st, s, ctxs, eptp, c));
        }
        self.lemma_running_hold::<C>(
            t2,
            st,
            st_m,
            st2,
            s,
            s2,
            tlbs,
            ctxs,
            ctxs2,
            pm,
            caches,
            caps,
            eptp,
            eptp2,
        );
        self.lemma_system_hold::<C>(
            t2,
            st,
            st2,
            s,
            s2,
            tlbs,
            ctxs,
            ctxs2,
            pm,
            pm2,
            caches,
            caches2,
            caps,
            eptp,
            eptp2,
            dead2,
            pms,
            trs,
            tls,
        );
    }
}

} // verus!
