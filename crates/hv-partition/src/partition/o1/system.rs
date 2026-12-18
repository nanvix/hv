// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The machine between calls, as the run loop sees it (T4's O1, option (ii) of 2026-12-03).
//!
//! `system_ok` gathers what hv-partition's lemmas take of the hardware:
//! - the table refines hv-spec's state, and the shootdown protocol's state agrees with it;
//! - each CPU runs the partition that hv-spec says, with that partition's EPT pointer, which
//!   locates its EPT (`eptps_ok`);
//! - what each CPU caches is what hv-paging's model allows (`cpus_ok`);
//! - physical memory holds every table that hardware walks, and each IOMMU's caches are within
//!   bounds (`memory_ok`);
//! - no table has left a partition's EPT since its current generation began (`settled`), so a
//!   CPU's current pair stands for no dropped table.
//!
//! Each hardware step between calls keeps it:
//! - hv's entry into a CPU's guest (`lemma_system_run`), after which the CPU's context's tags stand
//!   for its partition's root, as the guest's fills need;
//! - a CPU's fill of its cache (`lemma_system_fill`) or eviction from it (`lemma_system_evict`);
//! - a trace of hardware's writes, guests' and devices', each judged by its hardware model at the
//!   memory of its time (`lemma_system_writes`);
//! - an IOMMU's fill of its caches (`lemma_system_unit_fill`) or eviction from them
//!   (`lemma_system_unit_evict`).
//!
//! It holds at the run loop's start, where no CPU caches anything (`lemma_system_start`), and
//! from boot's state (`lemma_system_base`): the protocol at its start, and boot's takeover of
//! each IOMMU; and so at the state of boot's record (`lemma_system_boot`).

use hv_hwspec::addr::PhysMem;
use hv_paging::cache::lemma_dead_ok_none;
use hv_paging::table::spec::agrees;
use hv_shootdown::protocol::{Phase, ShootdownProtocol};
use hv_shootdown::refinement::proofs::lemma_start_state;
use hv_shootdown::refinement::{abs_cpu, protocol_ok, start_state};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::State;
use hv_spec::system::init;
use hv_spec::system::proofs::lemma_init;
use vstd::prelude::*;

use super::super::boot::Boot;
use super::super::boot::proofs::lemma_state;
use super::super::spec::pends;
use super::memory::{hardware_write, hardware_writes};
use super::takeover::{Takeover, taken};
use super::units::with_unit;
use super::*;

verus! {

/// `tlbs`, with CPU `c`'s cache replaced by `tlb`.
pub open spec fn with_cpu<T>(tlbs: spec_fn(CpuId) -> T, c: CpuId, tlb: T) -> spec_fn(CpuId) -> T {
    |d: CpuId|
        if d == c {
            tlb
        } else {
            tlbs(d)
        }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// No table has left partition `p`'s EPT since its current generation began: a call that
    /// drops tables gives the partition a new generation once they're gone, and a CPU whose pair
    /// is current may hold mappings only from the memories since then.
    pub open(super) spec fn settled(&self, p: PartitionId) -> bool {
        let s = self.start(p, self.generation(p));
        self.ept_undropped(p, self.ept_history(p), self.ept_rta(p), s, s)
    }

    /// CPU `c` of `st` has a state in `s`, and if it runs a partition in `s`, then either:
    /// - it runs the partition that `st` says, in context `ctxs(c)`, the one of its next or last VM
    ///   entry, with that partition's pointer, `eptp`, and hv-spec's CPU is the protocol's; or
    /// - hv-spec took it back to the root at its dispatch's park, while `s` still has it inside
    ///   the child, until its next enter. It runs hv then: it fills nothing and writes as no guest
    ///   (`hardware_wrote`), so nothing is asked of its context or of hv-spec's view of its cache
    ///   but hv-spec's invariant.
    pub open(super) spec fn running_ok<C: CacheModel>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
    ) -> bool {
        &&& s.local.contains_key(c)
        &&& s.local[c].phase is Inside ==> {
            ||| {
                &&& st.cpus[c] == abs_cpu(s, self.history(), c, st.cpus[c].mode)
                &&& s.local[c].phase == (Phase::Inside { p: st.running(c).partition })
                &&& C::ptr(ctxs(c)) == eptp(st.running(c).partition)
            }
            ||| {
                &&& st.cpus[c].mode is Root
                &&& s.local[c].phase != (Phase::Inside { p: ROOT })
            }
        }
    }

    /// The machine between calls:
    /// - the table `runs` `st`, whose invariant holds: `st` is the table's view with what the
    ///   dispatches run laid over it;
    /// - `s` is a state of the shootdown protocol whose fields that the table's lock holds are the
    ///   table's;
    /// - each CPU of `st` that runs a partition in `s` runs the partition that `st` says, or
    ///   hv-spec took it back to the root at its dispatch's park (`running_ok`). A CPU between two
    ///   partitions runs hv: it fills nothing with a nested root and writes as no guest, and
    ///   hv-spec catches it up when it enters the next one. The pointers `eptp` name each
    ///   partition's EPT;
    /// - what each CPU caches, `tlbs(c)`, is what its cache model `C` allows;
    /// - physical memory `pm` holds every table that hardware walks, and what each IOMMU caches,
    ///   `caches(i)`, is within bounds;
    /// - each partition with an EPT is `settled`.
    pub open(super) spec fn system_ok<C: CacheModel>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
    ) -> bool {
        &&& self.runs(st)
        &&& inv(st)
        &&& protocol_ok(s)
        &&& self.agrees(s)
        &&& forall|c: CpuId| #[trigger]
            st.cpus.contains_key(c) ==> self.running_ok::<C>(st, s, ctxs, eptp, c)
        &&& self.eptps_ok::<C>(eptp, caps)
        &&& self.cpus_ok::<C>(s, tlbs, caps, eptp)
        &&& self.memory_ok::<C>(pm, caches)
        &&& forall|p: PartitionId| #[trigger] self.ept_partition(p) ==> self.settled(p)
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt<F = A::F>, I: Iommu, V: Vps> Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    /// CPU `c`'s fill of its cache, from `tlbs(c)` to `tlb`, while it runs its guest in a context
    /// whose tags stand for its partition's root, keeps `system_ok`. `lemma_cpu_fill` takes what
    /// the run loop's hypotheses give of the partition that `c` runs (`lemma_cache_ok`): its pair,
    /// its pointer, the walks of its EPT's memories and what physical memory holds of them.
    /// Distinct partitions' roots differ (`lemma_fill_tags`), and the protocol keeps one pair per
    /// partition on each CPU.
    pub proof fn lemma_system_fill<C: CacheModel<F = A::F>>(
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
        tlb: C::State,
    )
        requires
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            st.cpus.contains_key(c),
            s.local[c].phase == (Phase::Inside { p: st.running(c).partition }),
            C::fill(pm, caps, ctxs(c), tlbs(c), tlb),
            C::current(tlbs(c), ctxs(c)),
        ensures
            self.system_ok::<C>(st, s, with_cpu(tlbs, c, tlb), ctxs, pm, caches, caps, eptp),
    {
        let p = st.running(c).partition;
        let l = s.local[c];
        self.lemma_running(self.unrun(st), s, c, p);
        self.lemma_cache_ok::<C>(self.unrun(st), s, tlbs, pm, caps, eptp, c, p);
        self.lemma_fill_tags::<C>(s, c, p, caps, eptp);
        self.cpus.lemma_view();
        assert(l.ok(s.gens, s.last));
        assert forall|t: nat| #[trigger] l.tlb.contains((p, t)) implies t == l.flushed_gen(p) by {
            assert(l.tlb.contains((p, t)));
        }
        self.lemma_cpu_fill::<C>(
            l,
            s.gens,
            tlbs(c),
            tlb,
            ctxs(c),
            p,
            pm,
            self.dead(),
            caps,
            eptp,
            self.ept_max_leaf(p),
            self.ept_max_phys(p),
        );
        let tlbs2 = with_cpu(tlbs, c, tlb);
        assert forall|d: CpuId| #[trigger] s.local.contains_key(d) implies self.cpu_ok::<C>(
            s.local[d],
            s.gens,
            tlbs2(d),
            self.dead(),
            caps,
            eptp,
        ) by {
            if d != c {
                assert(tlbs2(d) == tlbs(d));
            }
        }
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// CPU `c`'s evictions from its cache, from `tlbs(c)` to `tlb`, keep `system_ok`: they only
    /// remove mappings (`lemma_cpu_evict`).
    pub proof fn lemma_system_evict<C: CacheModel>(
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
        tlb: C::State,
    )
        requires
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            C::evicts(tlbs(c), tlb),
        ensures
            self.system_ok::<C>(st, s, with_cpu(tlbs, c, tlb), ctxs, pm, caches, caps, eptp),
    {
        let tlbs2 = with_cpu(tlbs, c, tlb);
        assert forall|d: CpuId| #[trigger] s.local.contains_key(d) implies self.cpu_ok::<C>(
            s.local[d],
            s.gens,
            tlbs2(d),
            self.dead(),
            caps,
            eptp,
        ) by {
            if d == c {
                self.lemma_cpu_evict::<C>(
                    s.local[d],
                    s.gens,
                    tlbs(c),
                    tlb,
                    self.dead(),
                    caps,
                    eptp,
                );
            } else {
                assert(tlbs2(d) == tlbs(d));
            }
        }
    }

    /// CPU `c`'s entry into its guest in context `ctx`, from `tlbs(c)` to `tlb`, keeps
    /// `system_ok` with `ctx` as c's context, whose pointer is that of the partition that `c`
    /// runs: what the CPU caches only shrinks (`lemma_system_evict`), and the context's tags stand
    /// for the partition's root after it (`current`), as the guest's fills (`lemma_system_fill`)
    /// need. The guest's fills and the processor's own evictions keep them so
    /// (`CacheModel::lemma_current_fill`, `CacheModel::lemma_current_drop`) up to its exit.
    pub proof fn lemma_system_run<C: CacheModel>(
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
        tlb: C::State,
        ctx: C::Ctx,
    )
        requires
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            st.cpus.contains_key(c),
            s.local[c].phase == (Phase::Inside { p: st.running(c).partition }),
            C::ptr(ctx) == eptp(st.running(c).partition),
            C::enters(tlbs(c), tlb, ctx),
        ensures
            self.system_ok::<C>(
                st,
                s,
                with_cpu(tlbs, c, tlb),
                with_cpu(ctxs, c, ctx),
                pm,
                caches,
                caps,
                eptp,
            ),
            C::current(tlb, ctx),
    {
        let l = s.local[c];
        assert(s.local.contains_key(c));
        assert(self.cpu_ok::<C>(l, s.gens, tlbs(c), self.dead(), caps, eptp));
        assert(cpu::tags_paired::<C>(l, tlbs(c), eptp));
        C::lemma_enters(tlbs(c), tlb, ctx, |r: u64| cpu::paired::<C>(l, eptp, r));
        self.lemma_system_evict::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp, c, tlb);
        let ctxs2 = with_cpu(ctxs, c, ctx);
        assert forall|d: CpuId| #[trigger] st.cpus.contains_key(d) implies self.running_ok::<C>(
            st,
            s,
            ctxs2,
            eptp,
            d,
        ) by {
            if d != c {
                assert(ctxs2(d) == ctxs(d));
            }
        }
    }

    /// IOMMU `i`'s fill of its caches, from the tables that physical memory holds, keeps
    /// `system_ok` (`lemma_unit_fill`).
    pub proof fn lemma_system_unit_fill<C: CacheModel>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        i: nat,
        cache: I::Cache,
    )
        requires
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            i < self.domain().units(),
            I::Model::fill(pm, self.domain().unit_caps(i), caches(i), cache),
        ensures
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, with_unit(caches, i, cache), caps, eptp),
    {
        self.lemma_unit_fill::<C>(pm, caches, i, cache);
    }

    /// IOMMU `i`'s evictions from its caches keep `system_ok` (`lemma_unit_evict`).
    pub proof fn lemma_system_unit_evict<C: CacheModel>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        i: nat,
        cache: I::Cache,
    )
        requires
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp),
            i < self.domain().units(),
            I::Model::evicts(caches(i), cache),
        ensures
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, with_unit(caches, i, cache), caps, eptp),
    {
        self.lemma_unit_evict::<C>(pm, caches, i, cache);
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt<F = A::F>, I: Iommu, V: Vps> Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    /// A trace of hardware's writes between calls (`hardware_writes`), from physical memory
    /// `pms[0]`, keeps `system_ok`. Each step changes only what `hardware_wrote` allows at the
    /// memory before it (`lemma_hardware_write`): guests' and devices' writes miss every table, and
    /// a processor's own writes to the tables that it walks leave them as they are
    /// (`lemma_writes`), and what the CPUs cache doesn't depend on memory.
    pub proof fn lemma_system_writes<C: CacheModel<F = A::F>>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        caches: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        pms: Seq<PhysMem>,
    )
        requires
            self.system_ok::<C>(st, s, tlbs, ctxs, pms[0], caches, caps, eptp),
            hardware_writes::<C, I>(st, s, self.domain(), pms, caps, tlbs, ctxs, caches),
        ensures
            self.system_ok::<C>(st, s, tlbs, ctxs, pms.last(), caches, caps, eptp),
        decreases pms.len(),
    {
        if pms.len() > 1 {
            let n = pms.len() - 1;
            let pre = pms.subrange(0, n);
            assert forall|k: int| 0 <= k < pre.len() - 1 implies #[trigger] hardware_write::<C, I>(
                st,
                s,
                self.domain(),
                pre[k],
                pre[k + 1],
                caps,
                tlbs,
                ctxs,
                caches,
            ) by {
                assert(hardware_write::<C, I>(
                    st,
                    s,
                    self.domain(),
                    pms[k],
                    pms[k + 1],
                    caps,
                    tlbs,
                    ctxs,
                    caches,
                ));
            }
            assert(pre[0] == pms[0]);
            self.lemma_system_writes::<C>(st, s, tlbs, ctxs, caches, caps, eptp, pre);
            let pm = pms[n - 1];
            assert(pre.last() == pm);
            assert(hardware_write::<C, I>(
                st,
                s,
                self.domain(),
                pms[n - 1],
                pms[(n - 1) + 1],
                caps,
                tlbs,
                ctxs,
                caches,
            ));
            self.lemma_hardware_write::<C>(st, s, tlbs, pm, pms[n], caps, eptp, ctxs, caches);
            self.lemma_writes::<C>(st, s, tlbs, pm, pms[n], caps, eptp, ctxs, caches);
        }
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Partition `p`'s EPT is `settled` while its current generation begins at its last memory,
    /// as the root's does in the table that `new` builds.
    pub(in crate::partition) proof fn lemma_settled_fresh(&self, p: PartitionId)
        requires
            self.ept_history(p).len() - 1 <= self.start(p, self.generation(p)),
        ensures
            self.settled(p),
    {
    }

    /// Physical memory `pm` holds every table that hardware walks (`mem_ok`), for any cache model,
    /// while no child is live and nothing is quarantined, as in the table that `new` builds, once it
    /// holds the root's current EPT memory.
    pub(in crate::partition) proof fn lemma_mem_ok_fresh<C: CacheModel>(&self, pm: PhysMem)
        requires
            forall|p: PartitionId| !#[trigger] self.live(p),
            forall|f: Frame| !#[trigger] self.quarantine@.contains_key(f),
            agrees(pm, self.ept_history(ROOT).last()),
        ensures
            self.mem_ok::<C>(pm),
    {
        assert forall|p: PartitionId| #[trigger] self.ept_partition(p) implies agrees(
            pm,
            self.ept_history(p).last(),
        ) && C::dead_ok(pm, self.dead()(p)) by {
            assert forall|t: u64| !#[trigger] self.dead()(p).contains(t) by {
                if self.dead()(p).contains(t) {
                    assert(self.quarantine@.contains_key((t / 4096) as nat));
                }
            }
            lemma_dead_ok_none::<C>(pm, self.dead()(p));
        }
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// The machine at the run loop's start, where no CPU caches anything, is between calls
    /// (`system_ok`): the table that `new` built refines `st`, an initial state of hv-spec, which
    /// has no child, and the root's EPT is `settled`, which `new` gives. No CPU is in a partition
    /// or holds a pair in the shootdown protocol's state `s`, and each CPU's cache holds nothing
    /// under any root, as its cache model `C` says (`tagged(.., |r| false)`). The protocol's
    /// state, the pointers `eptp`, and `memory_ok` are boot's to give.
    pub proof fn lemma_system_start<C: CacheModel>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            self.refines(st),
            init(st),
            protocol_ok(s),
            self.agrees(s),
            self.settled(ROOT),
            forall|c: CpuId| #[trigger] st.cpus.contains_key(c) ==> s.local.contains_key(c),
            forall|c: CpuId| #[trigger]
                s.local.contains_key(c) ==> {
                    &&& !(s.local[c].phase is Inside)
                    &&& s.local[c].tlb == Set::<(nat, nat)>::empty()
                    &&& C::tagged(tlbs(c), |r: u64| false)
                },
            self.eptps_ok::<C>(eptp, caps),
            self.memory_ok::<C>(pm, caches),
        ensures
            self.system_ok::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp),
    {
        lemma_init(st);
        self.lemma_unrun(st);
        // hv-spec's initial state has the root alone, so the table has no child.
        assert forall|p: PartitionId| #[trigger] self.ept_partition(p) implies self.settled(p) by {
            if p != ROOT {
                assert(st.partitions.contains_key(p) <==> self.live(p));
                assert(!st.partitions.contains_key(p));
            }
        }
        // No CPU holds a pair or caches anything.
        assert forall|c: CpuId| #[trigger] s.local.contains_key(c) implies self.cpu_ok::<C>(
            s.local[c],
            s.gens,
            tlbs(c),
            self.dead(),
            caps,
            eptp,
        ) by {
            let l = s.local[c];
            assert forall|p: PartitionId, t: nat| !#[trigger] l.tlb.contains((p, t)) by {}
            assert forall|p: PartitionId| #[trigger]
                l.clean(p) && self.ept_partition(p) implies cpu::tlb_clean::<C>(
                tlbs(c),
                eptp(p),
            ) by {
                C::lemma_tagged_more(tlbs(c), |r: u64| false, |r: u64| r != C::root(eptp(p)));
            }
            C::lemma_tagged_more(tlbs(c), |r: u64| false, |r: u64| cpu::paired::<C>(l, eptp, r));
        }
    }

    /// The machine at the run loop's start, from boot's state, is between calls (`system_ok`),
    /// with the shootdown protocol at its start on CPUs 0 to `cpus - 1` and the partition
    /// identifiers 0 to `ids - 1` (`start_state`): the table that `new` built refines `st`, an
    /// initial state of hv-spec, whose CPUs are the protocol's, and its port's view is the
    /// protocol's (`agrees`, which `new` gives for the port that hv-vp's `Table::new` built); every
    /// CPU is idle, so none is in a partition or holds a pair, and none caches anything under any
    /// root, as its cache model `C` says; the pointers `eptp` locate the EPTs; physical memory
    /// holds the root's current EPT memory, so every table (`mem_ok`), since the table has no child
    /// and nothing quarantined; and boot took over each IOMMU of domain `d`, the one that boot
    /// built, while physical memory held every table (`lemma_memory_start`).
    pub proof fn lemma_system_base<C: CacheModel>(
        &self,
        st: State,
        cpus: nat,
        ids: nat,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        d: I,
        tks: spec_fn(nat) -> Takeover<I>,
    )
        requires
            self.refines(st),
            init(st),
            self.settled(ROOT),
            1 <= ids,
            self.agrees(start_state(cpus, ids)),
            forall|c: CpuId| #[trigger] st.cpus.contains_key(c) ==> c < cpus,
            forall|c: CpuId| c < cpus ==> C::tagged(#[trigger] tlbs(c), |r: u64| false),
            self.eptps_ok::<C>(eptp, caps),
            d.wf(),
            agrees(pm, self.ept_history(ROOT).last()),
            agrees(pm, self.domain().memory()),
            taken(tks, d, self.domain(), pm, caches),
        ensures
            self.system_ok::<C>(st, start_state(cpus, ids), tlbs, ctxs, pm, caches, caps, eptp),
    {
        broadcast use vstd::set_lib::range_set_properties;

        let s = start_state(cpus, ids);
        lemma_start_state(cpus, ids);
        lemma_init(st);
        // hv-spec's initial state has the root alone, so the table has no child, and between
        // calls nothing is quarantined.
        assert forall|p: PartitionId| !#[trigger] self.live(p) by {
            if p != ROOT {
                assert(st.partitions.contains_key(p) <==> self.live(p));
                assert(!st.partitions.contains_key(p));
            }
        }
        assert forall|f: Frame| !#[trigger] self.quarantine@.contains_key(f) by {
            if self.quarantine@.contains_key(f) {
                assert(pends(self.pending, self.quarantine@[f]));
            }
        }
        self.lemma_mem_ok_fresh::<C>(pm);
        self.lemma_memory_start::<C>(d, pm, caches, tks);
        assert forall|c: CpuId| #[trigger] st.cpus.contains_key(c) implies s.local.contains_key(
            c,
        ) by {
            assert(c < cpus);
        }
        assert forall|c: CpuId| #[trigger] s.local.contains_key(c) implies {
            &&& !(s.local[c].phase is Inside)
            &&& s.local[c].tlb == Set::<(nat, nat)>::empty()
            &&& C::tagged(tlbs(c), |r: u64| false)
        } by {
            assert(c < cpus);
        }
        self.lemma_system_start::<C>(st, s, tlbs, ctxs, pm, caches, caps, eptp);
    }

    /// The machine at the run loop's start is between calls (`system_ok`) at the state of boot's
    /// record `b` (`boot::Boot`), with the shootdown protocol at its start on the record's CPUs:
    /// where boot's checks passed, the CPUs' x2APIC IDs number their cores as the SDM says, and the
    /// record holds the root vCPU of each CPU that runs guests, the record's state is one of
    /// hv-spec's initial states with the parameters that `new`'s refinement takes
    /// (`boot::proofs::lemma_state`), so the table that `new` built from the record's parameters
    /// refines it, and `lemma_system_base` gives the rest. The refinement that this lemma takes is
    /// `new`'s ensures where `new` took the record's parameters: both state those parameters by
    /// `spec::boot_params`.
    pub proof fn lemma_system_boot<C: CacheModel>(
        &self,
        b: Boot,
        ids: nat,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        d: I,
        tks: spec_fn(nat) -> Takeover<I>,
    )
        requires
            b.checked(),
            b.topology(),
            b.recorded(),
            forall|s: State| #![trigger self.refines(s)] init(s) && b.starts(s) ==> self.refines(s),
            self.settled(ROOT),
            1 <= ids,
            self.agrees(start_state(b.ids.len(), ids)),
            forall|c: CpuId| c < b.ids.len() ==> C::tagged(#[trigger] tlbs(c), |r: u64| false),
            self.eptps_ok::<C>(eptp, caps),
            d.wf(),
            agrees(pm, self.ept_history(ROOT).last()),
            agrees(pm, self.domain().memory()),
            taken(tks, d, self.domain(), pm, caches),
        ensures
            init(b.state()),
            self.refines(b.state()),
            self.system_ok::<C>(
                b.state(),
                start_state(b.ids.len(), ids),
                tlbs,
                ctxs,
                pm,
                caches,
                caps,
                eptp,
            ),
    {
        lemma_state(b);
        assert(self.refines(b.state()));
        self.lemma_system_base::<C>(
            b.state(),
            b.ids.len(),
            ids,
            tlbs,
            ctxs,
            pm,
            caches,
            caps,
            eptp,
            d,
            tks,
        );
    }
}

} // verus!
