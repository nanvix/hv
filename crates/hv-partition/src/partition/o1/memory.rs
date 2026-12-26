// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What physical memory holds of every table of hv's that hardware walks, between calls: each EPT's
//! current memory (`mem_ok`, for T4's O1) and the IOMMUs' tables (what hv-iommu's DMA lemmas read).
//!
//! Between calls no table is dropped and unreleased. So writes that miss those tables (`misses`)
//! keep `memory_ok` (`lemma_missed_writes`): physical memory holds every table, and each IOMMU's
//! caches stay within bounds, since hv-iommu's invariant for them reads memory only through the
//! tables (the port's `lemma_dma_framed`). The CPUs' caches (`cpus_ok`) don't depend on memory, so
//! they stay too.
//!
//! Every one of those tables is in one of hv's frames (`lemma_unowned`): a child's EPT tables in
//! its pool frames, the root's EPT tables and the IOMMUs' tables in their reserves, which
//! `Partitions::new` checks are in hv's own memory. So guests' writes (`lemma_guest_write`) and
//! devices' writes (`lemma_device_write`), which reach no frame of hv's, miss them all, and
//! hardware's writes between calls keep `memory_ok` (`lemma_writes`). Both kinds of write rest on
//! the other kind's tables: a guest's write misses the IOMMUs' tables, and a device's write misses
//! the EPTs'.
//!
//! hv's frames change between calls, too: hv writes its own memory, a processor saves a guest's
//! state there at an exit, and an IOMMU may log an event. Such writes are asked to miss every
//! table. They do where they land in a VP's record, in a free pool frame, or in hv's own memory
//! outside the two reserves (`lemma_unwalked`). In hv, both reserves are the boot pool, where each
//! table has whole frames of its own (docs/TRUSTED.md, "hv's boot memory").
//!
//! The hardware models judge each write at the memory of its time, so `lemma_system_writes` takes
//! a trace of memory's changes (`memory_steps`): each step one CPU's write, as its backend's model
//! says (`cpu_wrote`), devices' writes (`devices_wrote`), or a write that misses every table. A
//! step of hardware's changes only what `hardware_wrote` allows at the memory before it
//! (`lemma_hardware_write`). That memory changes in no other way is trusted (docs/TRUSTED.md, "hv's
//! run loop through a hold", its clause (5)), so nothing calls `lemma_system_writes`.

use hv_hwspec::addr::{PhysAddr, PhysMem, frame_number};
use hv_paging::cache::{lemma_dead_ok_none, written_within};
use hv_paging::table::spec::agrees;
use hv_shootdown::protocol::{Phase, ShootdownProtocol};
use hv_shootdown::refinement::{abs_cpu, protocol_ok};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::{FrameState, State};
use vstd::prelude::*;

use super::dma::devices_wrote;
use super::writes::cpu_wrote;
use super::*;
use crate::ports::spec::pool_of;

verus! {

/// Whether physical memory `pm2` differs from `pm` only where hardware may write:
/// - the guests that the CPUs of `st` run, as their cache model `C` says, by what each CPU `c`
///   walks in `pm` and caches, `tlbs(c)`, in the context that it runs its guest in, `ctxs(c)`,
///   while it runs, in protocol state `s`, the partition that `st` has it run, and the context's
///   tags stand for its root: a CPU between two partitions runs hv, which writes no guest's memory
///   as a guest would, and so do a CPU that `s` has inside another partition than `st` does, for a
///   dispatch (`running_ok`), and a CPU whose context's tags stand for no root;
/// - the processor of such a CPU, through its walks of the tables (`C::walk_write`);
/// - devices, through the IOMMUs of `iommu`, by what each IOMMU `i` walks in `pm` and caches,
///   `caches(i)`.
pub open spec fn hardware_wrote<C: CacheModel, I: Iommu>(
    st: State,
    s: ShootdownProtocol::State,
    iommu: I,
    pm: PhysMem,
    pm2: PhysMem,
    caps: C::Caps,
    tlbs: spec_fn(CpuId) -> C::State,
    ctxs: spec_fn(CpuId) -> C::Ctx,
    caches: spec_fn(nat) -> I::Cache,
) -> bool {
    forall|a: PhysAddr| #[trigger]
        pm2(a) != pm(a) ==> {
            ||| exists|c: CpuId|
                st.cpus.contains_key(c) && s.local.contains_key(c) && s.local[c].phase == (
                Phase::Inside { p: st.running(c).partition }) && C::current(tlbs(c), ctxs(c))
                    && #[trigger] C::may_write(pm, caps, tlbs(c), ctxs(c), a)
            ||| exists|c: CpuId|
                st.cpus.contains_key(c) && s.local.contains_key(c) && s.local[c].phase == (
                Phase::Inside { p: st.running(c).partition }) && C::current(tlbs(c), ctxs(c))
                    && #[trigger] C::walk_write(pm, caps, tlbs(c), ctxs(c), a, pm2(a))
            ||| exists|i: nat|
                i < iommu.units() && #[trigger] I::Model::dma_reaches(
                    pm,
                    iommu.unit_caps(i),
                    caches(i),
                    a,
                )
        }
}

/// Whether physical memory `pm2` can follow `pm` through one step of hardware's writes between
/// calls, as the hardware models say at `pm`: one write of the processor of a CPU of `st` that runs
/// a partition in `s`, for its guest or by its walks, as its cache model `C` names the backend's
/// model (`cpu_wrote`), or devices' writes, through the IOMMUs of `iommu`, by what each IOMMU `i`
/// walks in `pm` and caches, `caches(i)` (`devices_wrote`).
pub open spec fn hardware_write<C: CacheModel, I: Iommu>(
    st: State,
    s: ShootdownProtocol::State,
    iommu: I,
    pm: PhysMem,
    pm2: PhysMem,
    caps: C::Caps,
    tlbs: spec_fn(CpuId) -> C::State,
    ctxs: spec_fn(CpuId) -> C::Ctx,
    caches: spec_fn(nat) -> I::Cache,
) -> bool {
    ||| cpu_wrote::<C>(st, s, pm, pm2, caps, tlbs, ctxs)
    ||| devices_wrote(iommu, pm, pm2, caches)
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Physical memory `pm` holds every table that hardware walks, each EPT's current memory, with
    /// the dropped tables reading as not present to a processor of cache model `C`, and the
    /// IOMMUs' tables; and what each IOMMU `i` caches, `caches(i)`, is within bounds.
    pub open(super) spec fn memory_ok<C: CacheModel>(
        &self,
        pm: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
    ) -> bool {
        &&& self.mem_ok::<C>(pm)
        &&& agrees(pm, self.domain().memory())
        &&& forall|i: nat|
            i < self.domain().units() ==> #[trigger] self.domain().dma_ok(pm, i, caches(i))
    }

    /// Frame `f` holds a table of hv's that hardware walks between calls: one of the root's EPT or
    /// of a child's, or one of the IOMMUs'.
    pub open(super) spec fn walked(&self, f: Frame) -> bool {
        ||| self.root.ept.tables().contains(f)
        ||| exists|p: PartitionId| #[trigger] self.table_frames(p).contains(f)
        ||| self.domain().tables().contains(f)
    }

    /// Whether physical memory `pm2` differs from `pm` only in frames that hold no table of hv's
    /// that hardware walks.
    pub open(super) spec fn misses(&self, pm: PhysMem, pm2: PhysMem) -> bool {
        forall|a: PhysAddr| #[trigger] pm2(a) != pm(a) ==> !self.walked(frame_number(a) as nat)
    }

    /// Whether physical memory `pm2` can follow `pm` between calls, through one change of either
    /// kind:
    /// - one step of hardware's writes, as the hardware models say at `pm` (`hardware_write`);
    /// - writes that miss every table of hv's that hardware walks (`misses`), whoever makes them:
    ///   hv, in its own memory or in the root's pages, such as a VP's run page; a processor by
    ///   itself, such as its save of a guest's state at an exit; or an IOMMU by itself, such as an
    ///   event in its log. `lemma_unowned` and `lemma_unwalked` say of most frames that they hold
    ///   none of these tables.
    pub open(super) spec fn memory_step<C: CacheModel>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        pm: PhysMem,
        pm2: PhysMem,
        caps: C::Caps,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        caches: spec_fn(nat) -> I::Cache,
    ) -> bool {
        ||| hardware_write::<C, I>(st, s, self.domain(), pm, pm2, caps, tlbs, ctxs, caches)
        ||| self.misses(pm, pm2)
    }

    /// Whether physical memories `pms` are a trace of memory's changes between two calls, or from
    /// the run loop's start to the first: each memory follows the one before it through one change
    /// (`memory_step`), judged at that memory. What the CPUs and the IOMMUs cache stays as it is
    /// through the trace: fills and evictions are steps of their own.
    pub open(super) spec fn memory_steps<C: CacheModel>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        pms: Seq<PhysMem>,
        caps: C::Caps,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        caches: spec_fn(nat) -> I::Cache,
    ) -> bool {
        &&& pms.len() > 0
        &&& forall|k: int|
            0 <= k < pms.len() - 1 ==> #[trigger] self.memory_step::<C>(
                st,
                s,
                pms[k],
                pms[k + 1],
                caps,
                tlbs,
                ctxs,
                caches,
            )
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt<F = A::F>, I: Iommu, V: Vps> Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    /// Between calls, hardware's writes, guests' and devices', keep `memory_ok`, as the CPUs' cache
    /// model `C` says. Each reaches a frame that isn't one of hv's (`lemma_guest_write`,
    /// `lemma_device_write`), so it misses every table (`lemma_unowned`, `lemma_missed_writes`),
    /// and a processor's own writes to the tables that it walks leave them as they are (the model's
    /// `lemma_walk_write`). Only the CPUs that run a partition write as guests, so a CPU between
    /// two partitions needs only a protocol state.
    pub proof fn lemma_writes<C: CacheModel<F = A::F>>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        pm: PhysMem,
        pm2: PhysMem,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        caches: spec_fn(nat) -> I::Cache,
    )
        requires
            self.runs(st),
            inv(st),
            protocol_ok(s),
            self.agrees(s),
            forall|c: CpuId| #[trigger]
                st.cpus.contains_key(c) ==> self.running_ok::<C>(st, s, ctxs, eptp, c),
            self.eptps_ok::<C>(eptp, caps),
            self.cpus_ok::<C>(s, tlbs, caps, eptp),
            self.memory_ok::<C>(pm, caches),
            hardware_wrote::<C, I>(st, s, self.domain(), pm, pm2, caps, tlbs, ctxs, caches),
        ensures
            self.memory_ok::<C>(pm2, caches),
    {
        assert forall|a: PhysAddr| #[trigger] pm2(a) != pm(a) implies !self.walked(
            frame_number(a) as nat,
        ) by {
            if exists|c: CpuId|
                st.cpus.contains_key(c) && s.local.contains_key(c) && s.local[c].phase == (
                Phase::Inside { p: st.running(c).partition }) && C::current(tlbs(c), ctxs(c))
                    && #[trigger] C::may_write(pm, caps, tlbs(c), ctxs(c), a) {
                let c = choose|c: CpuId|
                    st.cpus.contains_key(c) && s.local.contains_key(c) && s.local[c].phase == (
                    Phase::Inside { p: st.running(c).partition }) && C::current(tlbs(c), ctxs(c))
                        && #[trigger] C::may_write(pm, caps, tlbs(c), ctxs(c), a);
                self.lemma_guest_write::<C>(st, s, tlbs, pm, caps, eptp, c, ctxs(c), a);
            } else if exists|c: CpuId|
                st.cpus.contains_key(c) && s.local.contains_key(c) && s.local[c].phase == (
                Phase::Inside { p: st.running(c).partition }) && C::current(tlbs(c), ctxs(c))
                    && #[trigger] C::walk_write(pm, caps, tlbs(c), ctxs(c), a, pm2(a)) {
                // The processor's own write leaves the entry as it was, so it isn't this one.
                let c = choose|c: CpuId|
                    st.cpus.contains_key(c) && s.local.contains_key(c) && s.local[c].phase == (
                    Phase::Inside { p: st.running(c).partition }) && C::current(tlbs(c), ctxs(c))
                        && #[trigger] C::walk_write(pm, caps, tlbs(c), ctxs(c), a, pm2(a));
                let q = st.running(c).partition;
                let h = self.ept_history(q);
                self.lemma_cache_ok::<C>(self.unrun(st), s, tlbs, pm, caps, eptp, c, q);
                assert(C::root(C::ptr(ctxs(c))) == C::root(eptp(q)));
                C::lemma_walk_write(
                    tlbs(c),
                    h,
                    h.len() - 1,
                    self.start(q, s.local[c].flushed_gen(q)),
                    self.dead()(q),
                    caps,
                    ctxs(c),
                    self.ept_max_leaf(q),
                    self.ept_max_phys(q),
                    pm,
                    a,
                    pm2(a),
                );
            } else {
                let i = choose|i: nat|
                    i < self.domain().units() && #[trigger] I::Model::dma_reaches(
                        pm,
                        self.domain().unit_caps(i),
                        caches(i),
                        a,
                    );
                self.lemma_device_write(st, pm, i, caches(i), a);
            }
            self.lemma_unowned(self.unrun(st), frame_number(a) as nat);
        }
        self.lemma_missed_writes::<C>(pm, pm2, caches);
    }

    /// Between calls, one step of hardware's writes (`hardware_write`) changes only what
    /// `hardware_wrote` allows: a CPU's write by its guest clause (`lemma_cpus_wrote`, over the
    /// trace of that one write), and devices' writes by its device clause.
    pub proof fn lemma_hardware_write<C: CacheModel<F = A::F>>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        pm: PhysMem,
        pm2: PhysMem,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        caches: spec_fn(nat) -> I::Cache,
    )
        requires
            self.runs(st),
            inv(st),
            protocol_ok(s),
            self.agrees(s),
            forall|c: CpuId| #[trigger]
                st.cpus.contains_key(c) ==> self.running_ok::<C>(st, s, ctxs, eptp, c),
            self.eptps_ok::<C>(eptp, caps),
            self.cpus_ok::<C>(s, tlbs, caps, eptp),
            self.mem_ok::<C>(pm),
            hardware_write::<C, I>(st, s, self.domain(), pm, pm2, caps, tlbs, ctxs, caches),
        ensures
            hardware_wrote::<C, I>(st, s, self.domain(), pm, pm2, caps, tlbs, ctxs, caches),
    {
        if cpu_wrote::<C>(st, s, pm, pm2, caps, tlbs, ctxs) {
            let pms = seq![pm, pm2];
            assert(pms[0] == pm && pms[1] == pm2);
            self.lemma_cpus_wrote::<C>(st, s, tlbs, pms, caps, eptp, ctxs);
            assert(pms[0] == pm && pms.last() == pm2);
        }
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Between calls, a frame that isn't one of hv's holds no table of hv's that hardware walks: a
    /// child's EPT tables are in its pool frames, which hold its metadata, and the root's and the
    /// IOMMUs' in their reserves, which the table's invariant keeps in hv's own memory.
    pub proof fn lemma_unowned(&self, st: State, f: Frame)
        requires
            self.refines(st),
        ensures
            self.walked(f) ==> st.hv_owned(f),
    {
        self.root.ept.lemma_tables();
        self.domain().lemma_tables();
        if self.root.ept.tables().contains(f) {
            assert(self.root.ept.reserve().contains(f));
        } else if self.domain().tables().contains(f) {
            assert(self.domain().reserve().contains(f));
        } else if exists|p: PartitionId| #[trigger] self.table_frames(p).contains(f) {
            let p = choose|p: PartitionId| #[trigger] self.table_frames(p).contains(f);
            assert(self.metadata(p).contains(f));
            assert(pool_of(self.frames@, p).contains(f));
            assert(self.frames@[f] == (FrameState::HvPool { user: Some(p) }));
        }
    }

    /// Between calls, these frames of hv's hold no table that hardware walks either, so any write
    /// there misses them all (`misses`): a VP's record, a free pool frame, and hv's own memory
    /// outside the reserves of the root's EPT and of the IOMMUs' tables. It says nothing of the
    /// reserves' other frames, which hv may use for something else.
    pub(in crate::partition) proof fn lemma_unwalked(&self, f: Frame)
        requires
            self.wf(),
        ensures
            forall|p: PartitionId|
                self.live(p) && #[trigger] self.vps.metadata(p).contains(f) ==> !self.walked(f),
            self.frames@.contains_key(f) && self.frames@[f] == (FrameState::HvPool { user: None })
                ==> !self.walked(f),
            self.frames@.contains_key(f) && self.frames@[f] is Hv
                && !self.root.ept.reserve().contains(f) && !self.domain().reserve().contains(f)
                ==> !self.walked(f),
    {
        self.root.ept.lemma_tables();
        self.domain().lemma_tables();
        assert(self.root.ept.tables().contains(f) ==> self.root.ept.reserve().contains(f));
        assert(self.domain().tables().contains(f) ==> self.domain().reserve().contains(f));
        assert forall|q: PartitionId| #[trigger] self.table_frames(q).contains(f) implies self.live(
            q,
        ) && self.frames@.contains_key(f) && self.frames@[f] == (FrameState::HvPool {
            user: Some(q),
        }) by {
            assert(self.metadata(q).contains(f));
            assert(pool_of(self.frames@, q).contains(f));
        }
        assert forall|p: PartitionId|
            self.live(p) && #[trigger] self.vps.metadata(p).contains(f) implies !self.walked(f) by {
            assert(self.metadata(p).contains(f));
            assert(pool_of(self.frames@, p).contains(f));
            assert(self.frames@[f] == (FrameState::HvPool { user: Some(p) }));
            if exists|q: PartitionId| #[trigger] self.table_frames(q).contains(f) {
                let q = choose|q: PartitionId| #[trigger] self.table_frames(q).contains(f);
                assert(q == p);
                assert(self.child(p).space.tables().disjoint(self.vps.metadata(p)));
            }
        }
    }

    /// Between calls, writes that miss every table of hv's that hardware walks keep `memory_ok`:
    /// what a processor of cache model `C` reads of each EPT, with no table dropped and unreleased
    /// (`lemma_missed_ept_writes`), what the IOMMUs read of their tables, and each IOMMU's
    /// invariant, which reads memory only through those (`lemma_dma_framed`).
    pub proof fn lemma_missed_writes<C: CacheModel>(
        &self,
        pm: PhysMem,
        pm2: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
    )
        requires
            self.wf(),
            self.quiet(),
            self.caches_safe(),
            self.memory_ok::<C>(pm, caches),
            self.misses(pm, pm2),
        ensures
            self.memory_ok::<C>(pm2, caches),
    {
        let written = |f: u64| !self.walked(f as nat);
        self.lemma_missed_ept_writes::<C>(pm, pm2);
        assert(written_within(pm, pm2, written));
        self.domain().lemma_tables();
        assert forall|t: u64| #[trigger] self.domain().memory().contains_key(t) implies t % 0x1000
            == 0 && !written(t >> 12) by {
            assert(self.domain().tables().contains((t / 4096) as nat));
            assert(t >> 12 == t / 4096) by (bit_vector);
        }
        lemma_dead_ok_none::<C>(pm, Set::empty());
        C::lemma_mem_kept(pm, pm2, self.domain().memory(), Set::empty(), written);
        assert forall|i: nat| i < self.domain().units() implies #[trigger] self.domain().dma_ok(
            pm2,
            i,
            caches(i),
        ) by {
            self.domain().lemma_dma_framed(pm, pm2, i, caches(i));
        }
    }
}

} // verus!
