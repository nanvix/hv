// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What physical memory holds of every table that hardware walks, between calls: each EPT's
//! current memory (`mem_ok`, for T4's O1) and the IOMMUs' tables (what hv-iommu's DMA lemmas read).
//!
//! Every one of those tables is in one of hv's frames: a child's EPT tables in its pool frames,
//! the root's EPT tables and the IOMMUs' tables in their reserves, which `Partitions::new` checks
//! are in hv's own memory. Between calls no table is dropped and unreleased. So writes to frames
//! that aren't hv's keep what physical memory holds of every table (`lemma_unowned_writes`):
//! guests' writes (`lemma_guest_write`) and devices' writes (`lemma_device_write`) are such
//! writes.
//!
//! Together (`lemma_writes`), hardware's writes between calls keep `memory_ok`: physical memory
//! holds every table, and each IOMMU's caches stay within bounds, since hv-iommu's invariant for
//! them reads memory only through the tables (the port's `lemma_dma_framed`). The CPUs' caches
//! (`cpus_ok`) don't depend on memory, so they stay too. Both kinds of write rest on the other
//! kind's tables: a guest's write misses the IOMMUs' tables, and a device's write misses the EPTs'.

use hv_hwspec::addr::{AccessKind, PhysAddr, PhysMem, frame_number};
use hv_hwspec::ept::EptCaps;
use hv_hwspec::iotlb::{VtdCache, dma_may_access};
use hv_hwspec::tlb::{TlbContext, TlbState, may_access};
use hv_hwspec::vtd::DmaRequest;
use hv_paging::ept::cache::{dead_ok, lemma_mem_kept, written_within};
use hv_paging::table::spec::agrees;
use hv_shootdown::protocol::{Phase, ShootdownProtocol};
use hv_shootdown::refinement::{abs_cpu, protocol_ok};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::State;
use vstd::prelude::*;

use super::super::spec::pends;
use super::*;

verus! {

/// Whether physical memory `pm2` differs from `pm` only where hardware may write:
/// - the guests that the CPUs of `st` run, by what each CPU `c` walks in `pm` and caches,
///   `tlbs(c)`, in the context that it runs its guest in, `ctxs(c)`, while it runs a partition
///   in protocol state `s`: a CPU between two partitions runs hv, which writes no guest's memory
///   as a guest would;
/// - devices, through the IOMMUs of `iommu`, by what each IOMMU `i` walks in `pm` and caches,
///   `caches(i)`.
pub open spec fn hardware_wrote<I: Iommu>(
    st: State,
    s: ShootdownProtocol::State,
    iommu: I,
    pm: PhysMem,
    pm2: PhysMem,
    caps: EptCaps,
    tlbs: spec_fn(CpuId) -> TlbState,
    ctxs: spec_fn(CpuId) -> TlbContext,
    caches: spec_fn(nat) -> VtdCache,
) -> bool {
    forall|a: PhysAddr| #[trigger]
        pm2(a) != pm(a) ==> {
            ||| exists|c: CpuId|
                st.cpus.contains_key(c) && s.local.contains_key(c) && s.local[c].phase is Inside
                    && #[trigger] may_access(pm, caps, tlbs(c), ctxs(c), a, AccessKind::Write)
            ||| exists|i: nat, req: DmaRequest, did: u64|
                i < iommu.units() && #[trigger] dma_may_access(
                    pm,
                    iommu.unit_caps(i),
                    iommu.unit_root(i),
                    caches(i),
                    req,
                    did,
                    a,
                )
        }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Physical memory `pm` holds every table that hardware walks, each EPT's current memory, with
    /// the dropped tables reading as not present to a processor of cache model `C`, and the
    /// IOMMUs' tables; and what each IOMMU `i` caches, `caches(i)`, is within bounds.
    pub open(super) spec fn memory_ok<C: CacheModel>(
        &self,
        pm: PhysMem,
        caches: spec_fn(nat) -> VtdCache,
    ) -> bool {
        &&& self.mem_ok::<C>(pm)
        &&& agrees(pm, self.domain().memory())
        &&& forall|i: nat|
            i < self.domain().units() ==> #[trigger] self.domain().dma_ok(pm, i, caches(i))
    }
}

impl<A: AddressSpace<F = Ept>, S: Shootdown, E: RootEpt<F = Ept>, I: Iommu, V: Vps> Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    /// Between calls, hardware's writes, guests' and devices', keep `memory_ok`. Each reaches a
    /// frame that isn't one of hv's (`lemma_guest_write`, `lemma_device_write`), so it misses every
    /// table (`lemma_unowned_writes`). Each IOMMU's invariant reads memory only through the
    /// tables (`lemma_dma_framed`). Only the CPUs that run a partition write as guests, so a CPU
    /// between two partitions needs only a protocol state.
    pub proof fn lemma_writes(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> TlbState,
        pm: PhysMem,
        pm2: PhysMem,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
        ctxs: spec_fn(CpuId) -> TlbContext,
        caches: spec_fn(nat) -> VtdCache,
    )
        requires
            self.refines(st),
            inv(st),
            protocol_ok(s),
            self.agrees(s),
            forall|c: CpuId| #[trigger]
                st.cpus.contains_key(c) ==> s.local.contains_key(c) && (s.local[c].phase is Inside
                    ==> {
                    &&& st.cpus[c] == abs_cpu(s, self.history(), c, st.cpus[c].mode)
                    &&& s.local[c].phase == (Phase::Inside { p: st.running(c).partition })
                    &&& ctxs(c).eptp == eptp(st.running(c).partition)
                }),
            self.eptps_ok::<EptCache>(eptp, caps),
            self.cpus_ok::<EptCache>(s, tlbs, caps, eptp),
            self.memory_ok::<EptCache>(pm, caches),
            hardware_wrote(st, s, self.domain(), pm, pm2, caps, tlbs, ctxs, caches),
        ensures
            self.memory_ok::<EptCache>(pm2, caches),
    {
        assert forall|a: PhysAddr| #[trigger] pm2(a) != pm(a) implies !st.hv_owned(
            frame_number(a) as nat,
        ) by {
            if exists|c: CpuId|
                st.cpus.contains_key(c) && s.local.contains_key(c) && s.local[c].phase is Inside
                    && #[trigger] may_access(pm, caps, tlbs(c), ctxs(c), a, AccessKind::Write) {
                let c = choose|c: CpuId|
                    st.cpus.contains_key(c) && s.local.contains_key(c) && s.local[c].phase is Inside
                        && #[trigger] may_access(pm, caps, tlbs(c), ctxs(c), a, AccessKind::Write);
                self.lemma_guest_write(st, s, tlbs, pm, caps, eptp, c, ctxs(c), a);
            } else {
                let (i, req, did) = choose|i: nat, req: DmaRequest, did: u64|
                    i < self.domain().units() && #[trigger] dma_may_access(
                        pm,
                        self.domain().unit_caps(i),
                        self.domain().unit_root(i),
                        caches(i),
                        req,
                        did,
                        a,
                    );
                self.lemma_device_write(st, pm, i, caches(i), req, did, a);
            }
        }
        self.lemma_unowned_writes(st, pm, pm2);
        assert forall|i: nat| i < self.domain().units() implies #[trigger] self.domain().dma_ok(
            pm2,
            i,
            caches(i),
        ) by {
            self.domain().lemma_dma_framed(pm, pm2, i, caches(i));
        }
    }

    /// Between calls, writes to frames that aren't hv's keep what physical memory holds of every
    /// table: each EPT's current memory, with no table dropped and unreleased, and the IOMMUs'
    /// tables.
    pub proof fn lemma_unowned_writes(&self, st: State, pm: PhysMem, pm2: PhysMem)
        requires
            self.refines(st),
            self.mem_ok::<EptCache>(pm),
            agrees(pm, self.domain().memory()),
            forall|a: PhysAddr| #[trigger] pm2(a) != pm(a) ==> !st.hv_owned(frame_number(a) as nat),
        ensures
            self.mem_ok::<EptCache>(pm2),
            agrees(pm2, self.domain().memory()),
    {
        let written = |f: u64| !st.hv_owned(f as nat);
        assert(written_within(pm, pm2, written));
        assert forall|f: Frame| !#[trigger] self.quarantine@.contains_key(f) by {
            if self.quarantine@.contains_key(f) {
                assert(pends(self.pending, self.quarantine@[f]));
            }
        }
        assert forall|p: PartitionId| #[trigger] self.ept_partition(p) implies agrees(
            pm2,
            self.ept_history(p).last(),
        ) && dead_ok(pm2, self.dead()(p)) by {
            assert forall|t: u64| !#[trigger] self.dead()(p).contains(t) by {
                assert(!self.quarantine@.contains_key((t / 4096) as nat));
            }
            assert forall|t: u64| #[trigger] self.ept_history(p).last().contains_key(t) implies t
                % 0x1000 == 0 && !written(t >> 12) by {
                self.lemma_tables_hv(st, p, t);
                assert(t >> 12 == t / 4096) by (bit_vector);
            }
            lemma_mem_kept(pm, pm2, self.ept_history(p).last(), self.dead()(p), written);
        }
        assert forall|t: u64| #[trigger] self.domain().memory().contains_key(t) implies t % 0x1000
            == 0 && !written(t >> 12) by {
            self.lemma_iommu_tables_hv(st, t);
            assert(t >> 12 == t / 4096) by (bit_vector);
        }
        lemma_mem_kept(pm, pm2, self.domain().memory(), Set::empty(), written);
    }
}

} // verus!
