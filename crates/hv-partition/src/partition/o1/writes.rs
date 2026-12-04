// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What guests' writes do to the memory that hardware walks, between calls (T4's O1, `mem_ok`).
//!
//! A fill reads physical memory, so `cpu`'s lemmas take `mem_ok`: physical memory holds each
//! partition's current EPT memory, and reads the tables that hv dropped and hasn't released as not
//! present. No hardware model says how physical memory changes, but a guest's write reaches only a
//! frame that its CPU's walks and cached translations let it write (hv-hwspec's `may_access`).
//! Between calls, that's a frame of the address space of the partition that the CPU runs, so not
//! one of hv's (T2):
//! - the translation is among what `o1_read` allows the CPU (`lemma_o1_reads`' argument), so
//!   among what hv-spec's TLB holds (`lemma_t4_o1`);
//! - hv-spec's TLB holds only current translations of the partition that the CPU runs
//!   (`inv_tlbs`).
//!
//! Every table of every EPT is in one of hv's frames, and between calls no table is dropped and
//! unreleased. So guests' writes keep `mem_ok` (`lemma_guest_writes`). A child's tables are in its
//! pool frames (`wf`). The root's are in hv's own memory, but the root EPT's port doesn't name its
//! tables yet, so that's this module's hypothesis (`root_tables_hv`).

use hv_hwspec::addr::{AccessKind, PhysAddr, PhysMem, frame_number};
use hv_hwspec::ept::{EptCaps, EptResult, EptTranslation, ept_phys_addr};
use hv_hwspec::tlb::{
    CombinedCached, TlbContext, TlbState, combined_usable, ept_may_translate, may_access,
};
use hv_paging::ept::cache::{
    dead_ok, lemma_mem_kept, lemma_translate, translated, walks_ok, written_within,
};
use hv_paging::table::spec::agrees;
use hv_shootdown::protocol::{Phase, ShootdownProtocol};
use hv_shootdown::refinement::{abs_cpu, protocol_ok};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::{FrameState, State, TlbEntry};
use hv_spec::theorems::proofs::lemma_inv_t2;
use vstd::prelude::*;

use super::super::spec::pends;
use super::*;
use crate::ports::spec::pool_of;

verus! {

/// Whether physical memory `pm2` differs from `pm` only where the guests that the CPUs of `st` run
/// may write, by what each CPU `c` walks in `pm` and caches, `tlbs(c)`, in the context that it runs
/// its guest in, `ctxs(c)`.
pub open spec fn guests_wrote(
    st: State,
    pm: PhysMem,
    pm2: PhysMem,
    caps: EptCaps,
    tlbs: spec_fn(CpuId) -> TlbState,
    ctxs: spec_fn(CpuId) -> TlbContext,
) -> bool {
    forall|a: PhysAddr| #[trigger]
        pm2(a) != pm(a) ==> exists|c: CpuId|
            st.cpus.contains_key(c) && #[trigger] may_access(
                pm,
                caps,
                tlbs(c),
                ctxs(c),
                a,
                AccessKind::Write,
            )
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Every table of the root's EPT is in a frame of hv's own memory, as the root table is
    /// (#1023). The root's EPT takes its tables from hv's own memory, but its port doesn't name
    /// them yet, so this is a hypothesis.
    pub open(super) spec fn root_tables_hv(&self) -> bool {
        forall|a: u64| #[trigger]
            self.root.ept.history().last().contains_key(a) ==> {
                &&& a % 4096 == 0
                &&& self.frames@.contains_key((a / 4096) as nat)
                &&& self.frames@[(a / 4096) as nat] is Hv
            }
    }

    /// Between calls, every table of partition `p`'s current EPT memory is in one of hv's frames:
    /// a child's in its pool frames, which hold its metadata, and the root's in hv's own memory.
    pub proof fn lemma_tables_hv(&self, st: State, p: PartitionId, t: u64)
        requires
            self.refines(st),
            self.root_tables_hv(),
            self.ept_partition(p),
            self.ept_history(p).last().contains_key(t),
        ensures
            t % 4096 == 0,
            st.hv_owned((t / 4096) as nat),
    {
        if p != ROOT {
            let f = (t / 4096) as nat;
            self.child(p).space.lemma_tables();
            assert(self.child(p).space.tables().contains(f));
            assert(self.metadata(p).contains(f));
            assert(pool_of(self.frames@, p).contains(f));
            assert(self.frames@[f] == (FrameState::HvPool { user: Some(p) }));
        }
    }

    /// Between calls, what the guest that CPU `c` runs may write, by what `c` walks and caches, is
    /// in a translation that `o1_read` allows `c`, of the partition that it runs, to the written
    /// frame: by a walk or a cached guest-physical mapping, through `lemma_translate` and the
    /// translation's low 48 bits, or by a combined mapping, through `lemma_o1_reads`.
    proof fn lemma_guest_read(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> TlbState,
        pm: PhysMem,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
        ctx: TlbContext,
        a: PhysAddr,
    ) -> (e: TlbEntry)
        requires
            self.refines(st),
            protocol_ok(s),
            self.agrees(s),
            forall|c: CpuId| #[trigger]
                st.cpus.contains_key(c) ==> {
                    &&& s.local.contains_key(c)
                    &&& s.local[c].phase == (Phase::Inside { p: st.running(c).partition })
                },
            self.eptps_ok(eptp, caps),
            self.mem_ok(pm),
            self.cpus_ok(s, tlbs, caps, eptp),
            st.cpus.contains_key(c),
            ctx.eptp == eptp(st.running(c).partition),
            may_access(pm, caps, tlbs(c), ctx, a, AccessKind::Write),
        ensures
            self.o1_read(s, c, e),
            e.partition == st.running(c).partition,
            e.mapping.frame == frame_number(a) as nat,
    {
        let q = st.running(c).partition;
        if exists|gpa: u64, tr: EptTranslation| #[trigger]
            ept_may_translate(
                pm,
                caps,
                tlbs(c).guest_phys,
                ctx.eptp,
                gpa,
                EptResult::Translated(tr),
            ) && tr.perms.allows(AccessKind::Write) && frame_number(ept_phys_addr(tr, gpa))
                == frame_number(a) {
            let (gpa, tr) = choose|gpa: u64, tr: EptTranslation| #[trigger]
                ept_may_translate(
                    pm,
                    caps,
                    tlbs(c).guest_phys,
                    ctx.eptp,
                    gpa,
                    EptResult::Translated(tr),
                ) && tr.perms.allows(AccessKind::Write) && frame_number(ept_phys_addr(tr, gpa))
                    == frame_number(a);
            self.lemma_cache_ok(st, s, tlbs, pm, caps, eptp, c, q);
            let f = s.local[c].flushed_gen(q);
            let h = self.ept_history(q);
            let ml = self.ept_max_leaf(q);
            let mp = self.ept_max_phys(q);
            lemma_translate(
                tlbs(c),
                h,
                h.len() - 1,
                self.start(q, f),
                self.dead()(q),
                caps,
                eptp(q),
                ml,
                mp,
                pm,
                gpa,
                tr,
            );
            let k = choose|k: int|
                self.start(q, f) <= k <= h.len() - 1 && #[trigger] translated(
                    h[k],
                    eptp(q),
                    gpa,
                    tr,
                );
            assert(walks_ok(h[k], eptp(q), ml, mp));
            lemma_bound(caps.maxphyaddr, mp);
            lemma_low(h[k], eptp(q), gpa, tr, ml, mp);
            let x = gpa & 0xffff_ffff_ffff;
            assert(walked(h[k], eptp(q), x, tr));
            let e = TlbEntry { partition: q, gfn: x as nat / 4096, mapping: cached_mapping(tr, x) };
            assert(s.local[c].tlb.contains((e.partition, f)));
            assert(walked(self.ept_history(e.partition)[k], eptp(q), x, tr));
            e
        } else {
            let cc = choose|cc: CombinedCached| #[trigger]
                tlbs(c).combined.contains(cc) && combined_usable(cc, ctx) && cc.perms.allows(
                    AccessKind::Write,
                ) && frame_number(cc.frame) == frame_number(a);
            self.lemma_o1_reads(st, s, |d: CpuId| Set::<TlbEntry>::empty(), tlbs, pm, caps, eptp);
            choose|e: TlbEntry|
                {
                    &&& #[trigger] self.o1_read(s, c, e)
                    &&& e.partition == q
                    &&& e.mapping.frame == frame_number(cc.frame) as nat
                }
        }
    }

    /// Between calls, a write that the guest that CPU `c` runs may make, by what `c` walks and
    /// caches, reaches a frame that isn't one of hv's. The translation that it goes through is one
    /// that `o1_read` allows `c` (`lemma_guest_read`), so one that hv-spec's TLB holds
    /// (`lemma_t4_o1`). hv-spec's TLB holds only current translations of the partition that a CPU
    /// runs (`inv_tlbs`), and no address space translates to one of hv's frames (T2).
    pub proof fn lemma_guest_write(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> TlbState,
        pm: PhysMem,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
        ctx: TlbContext,
        a: PhysAddr,
    )
        requires
            self.refines(st),
            inv(st),
            protocol_ok(s),
            self.agrees(s),
            forall|c: CpuId| #[trigger]
                st.cpus.contains_key(c) ==> {
                    &&& s.local.contains_key(c)
                    &&& st.cpus[c] == abs_cpu(s, self.history(), c, st.cpus[c].mode)
                    &&& s.local[c].phase == (Phase::Inside { p: st.running(c).partition })
                },
            self.eptps_ok(eptp, caps),
            self.mem_ok(pm),
            self.cpus_ok(s, tlbs, caps, eptp),
            st.cpus.contains_key(c),
            ctx.eptp == eptp(st.running(c).partition),
            may_access(pm, caps, tlbs(c), ctx, a, AccessKind::Write),
        ensures
            !st.hv_owned(frame_number(a) as nat),
    {
        let e = self.lemma_guest_read(st, s, tlbs, pm, caps, eptp, c, ctx, a);
        let reads = |d: CpuId|
            if d == c {
                set![e]
            } else {
                Set::<TlbEntry>::empty()
            };
        assert forall|d: CpuId, x: TlbEntry|
            st.cpus.contains_key(d) && #[trigger] reads(d).contains(x) implies self.o1_read(
            s,
            d,
            x,
        ) by {
            assert(d == c && x == e);
        }
        self.lemma_t4_o1(st, s, reads);
        assert(reads(c).contains(e));
        assert(st.cpus[c].tlb.contains(e));
        assert(st.tlb_current(e));
        lemma_inv_t2(st);
        assert(!st.hv_owned(st.aspace(e.partition)[e.gfn].frame));
    }

    /// Between calls, guests' writes keep `mem_ok`. Each reaches a frame that isn't one of hv's
    /// (`lemma_guest_write`), and every table of every EPT is in one of hv's frames
    /// (`lemma_tables_hv`), so physical memory still holds each EPT's current memory
    /// (`lemma_mem_kept`). No table is dropped and unreleased between calls: the quarantine is
    /// empty while no invalidation is pending.
    pub proof fn lemma_guest_writes(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> TlbState,
        pm: PhysMem,
        pm2: PhysMem,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
        ctxs: spec_fn(CpuId) -> TlbContext,
    )
        requires
            self.refines(st),
            inv(st),
            protocol_ok(s),
            self.agrees(s),
            forall|c: CpuId| #[trigger]
                st.cpus.contains_key(c) ==> {
                    &&& s.local.contains_key(c)
                    &&& st.cpus[c] == abs_cpu(s, self.history(), c, st.cpus[c].mode)
                    &&& s.local[c].phase == (Phase::Inside { p: st.running(c).partition })
                    &&& ctxs(c).eptp == eptp(st.running(c).partition)
                },
            self.eptps_ok(eptp, caps),
            self.mem_ok(pm),
            self.cpus_ok(s, tlbs, caps, eptp),
            self.root_tables_hv(),
            guests_wrote(st, pm, pm2, caps, tlbs, ctxs),
        ensures
            self.mem_ok(pm2),
    {
        let written = |f: u64| !st.hv_owned(f as nat);
        assert forall|a: PhysAddr| #[trigger] pm2(a) != pm(a) implies written(frame_number(a)) by {
            let c = choose|c: CpuId|
                st.cpus.contains_key(c) && #[trigger] may_access(
                    pm,
                    caps,
                    tlbs(c),
                    ctxs(c),
                    a,
                    AccessKind::Write,
                );
            self.lemma_guest_write(st, s, tlbs, pm, caps, eptp, c, ctxs(c), a);
        }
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
    }
}

} // verus!
