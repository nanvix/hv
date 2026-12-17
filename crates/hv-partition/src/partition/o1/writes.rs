// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What guests' writes do to the memory that hardware walks, between calls (T4's O1, `mem_ok`).
//!
//! A fill reads physical memory, so `cpu`'s lemmas take `mem_ok`: physical memory holds each
//! partition's current EPT memory, and reads the tables that hv dropped and hasn't released as not
//! present. No hardware model says how physical memory changes, but a guest's write reaches only a
//! frame that its CPU's walks and cached translations let it write, in a context whose tags stand
//! for its root (the cache model's `may_write`, `lemma_may_write`; hv-hwspec's `may_access` for
//! EPT). Between calls, that's a frame of the address space of the partition that the CPU runs, so
//! not one of hv's (T2):
//! - the translation is among what `o1_read` allows the CPU (`lemma_o1_reads`' argument), so
//!   among what hv-spec's TLB holds (`lemma_t4_o1`);
//! - hv-spec's TLB holds only current translations of the partition that the CPU runs
//!   (`inv_tlbs`).
//!
//! Every table of every EPT is in one of hv's frames, and between calls no table is dropped and
//! unreleased. So guests' writes keep `mem_ok` (`lemma_guest_writes`). A child's tables are in its
//! pool frames, and the root's in its reserve, which `Partitions::new` checks is in hv's own memory
//! (`wf`).
//!
//! The hardware models judge each write at the memory of its time. The cache model names the
//! backend's relation for one write (`writes`): EPT's is hv-hwspec's `guest_writes`, and NPT's
//! `svm_may_access` and `npt_walk_may_write`. Over a trace of such writes (`cpus_wrote`), each
//! word that a write changes is one that the guest may write at its time, which it may write at
//! the trace's first memory too, since what a guest may write reads memory only through hv's
//! tables (`lemma_may_write_kept`): the walks' writes leave the words that they write as they
//! were. So the trace gives `guests_wrote` over its first and last memories (`lemma_cpus_wrote`).

use hv_hwspec::addr::{PhysAddr, PhysMem, frame_number};
use hv_paging::cache::written_within;
use hv_paging::table::spec::agrees;
use hv_shootdown::protocol::{Phase, ShootdownProtocol};
use hv_shootdown::refinement::proofs::lemma_reads_within;
use hv_shootdown::refinement::{abs_cpu, covered, holds, protocol_ok};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::{FrameState, State, TlbEntry};
use hv_spec::theorems::proofs::lemma_inv_t2;
use vstd::prelude::*;

use super::super::spec::pends;
use super::*;
use crate::partition::t4::unrun;
use crate::ports::spec::pool_of;

verus! {

/// Whether physical memory `pm2` differs from `pm` only where the guests that the CPUs of `st` run
/// may write, as their cache model `C` says, by what each CPU `c` walks in `pm` and caches,
/// `tlbs(c)`, in the context that it runs its guest in, `ctxs(c)`, whose tags stand for its root.
pub open spec fn guests_wrote<C: CacheModel>(
    st: State,
    pm: PhysMem,
    pm2: PhysMem,
    caps: C::Caps,
    tlbs: spec_fn(CpuId) -> C::State,
    ctxs: spec_fn(CpuId) -> C::Ctx,
) -> bool {
    forall|a: PhysAddr| #[trigger]
        pm2(a) != pm(a) ==> exists|c: CpuId|
            st.cpus.contains_key(c) && C::current(tlbs(c), ctxs(c)) && #[trigger] C::may_write(
                pm,
                caps,
                tlbs(c),
                ctxs(c),
                a,
            )
}

/// Whether physical memory `pm2` can follow `pm` through one write that the processor of a CPU `c`
/// of `st` makes while it runs a partition in protocol state `s`, as its cache model `C` names
/// the backend's hardware model (`C::writes`): by what `c` walks in `pm` and caches, `tlbs(c)`, in
/// the context that it runs its guest in, `ctxs(c)`, whose tags stand for its root.
pub open spec fn cpu_wrote<C: CacheModel>(
    st: State,
    s: ShootdownProtocol::State,
    pm: PhysMem,
    pm2: PhysMem,
    caps: C::Caps,
    tlbs: spec_fn(CpuId) -> C::State,
    ctxs: spec_fn(CpuId) -> C::Ctx,
) -> bool {
    exists|c: CpuId|
        st.cpus.contains_key(c) && s.local.contains_key(c) && s.local[c].phase is Inside
            && C::current(tlbs(c), ctxs(c)) && #[trigger] C::writes(pm, pm2, caps, tlbs(c), ctxs(c))
}

/// Whether physical memories `pms` are a trace of writes of the CPUs' processors: each memory
/// follows the one before it through one CPU's write as its model relates it, which may change
/// several words, judged at that memory (`cpu_wrote`). What the CPUs cache stays as it is through
/// the trace: a fill is a step of its own.
pub open spec fn cpus_wrote<C: CacheModel>(
    st: State,
    s: ShootdownProtocol::State,
    pms: Seq<PhysMem>,
    caps: C::Caps,
    tlbs: spec_fn(CpuId) -> C::State,
    ctxs: spec_fn(CpuId) -> C::Ctx,
) -> bool {
    &&& pms.len() > 0
    &&& forall|k: int|
        0 <= k < pms.len() - 1 ==> #[trigger] cpu_wrote::<C>(
            st,
            s,
            pms[k],
            pms[k + 1],
            caps,
            tlbs,
            ctxs,
        )
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Between calls, writes to frames that aren't hv's keep what physical memory holds of each
    /// EPT, as a processor of cache model `C` reads it: every table of it is in one of hv's frames
    /// (`lemma_tables_hv`), and no table is dropped and unreleased, since the quarantine is empty
    /// while no invalidation is pending.
    pub proof fn lemma_unowned_ept_writes<C: CacheModel>(
        &self,
        st: State,
        pm: PhysMem,
        pm2: PhysMem,
    )
        requires
            self.refines(st),
            self.mem_ok::<C>(pm),
            forall|a: PhysAddr| #[trigger] pm2(a) != pm(a) ==> !st.hv_owned(frame_number(a) as nat),
        ensures
            self.mem_ok::<C>(pm2),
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
        ) && C::dead_ok(pm2, self.dead()(p)) by {
            assert forall|t: u64| !#[trigger] self.dead()(p).contains(t) by {
                assert(!self.quarantine@.contains_key((t / 4096) as nat));
            }
            assert forall|t: u64| #[trigger] self.ept_history(p).last().contains_key(t) implies t
                % 0x1000 == 0 && !written(t >> 12) by {
                self.lemma_tables_hv(st, p, t);
                assert(t >> 12 == t / 4096) by (bit_vector);
            }
            C::lemma_mem_kept(pm, pm2, self.ept_history(p).last(), self.dead()(p), written);
        }
    }

    /// Between calls, every table of partition `p`'s current EPT memory is in one of hv's frames:
    /// a child's in its pool frames, which hold its metadata, and the root's in its reserve, which
    /// the table's invariant keeps in hv's own memory.
    pub proof fn lemma_tables_hv(&self, st: State, p: PartitionId, t: u64)
        requires
            self.refines(st),
            self.ept_partition(p),
            self.ept_history(p).last().contains_key(t),
        ensures
            t % 4096 == 0,
            st.hv_owned((t / 4096) as nat),
    {
        let f = (t / 4096) as nat;
        if p == ROOT {
            self.root.ept.lemma_tables();
            assert(self.root.ept.tables().contains(f));
            assert(self.root.ept.reserve().contains(f));
        } else {
            self.child(p).space.lemma_tables();
            assert(self.child(p).space.tables().contains(f));
            assert(self.metadata(p).contains(f));
            assert(pool_of(self.frames@, p).contains(f));
            assert(self.frames@[f] == (FrameState::HvPool { user: Some(p) }));
        }
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt<F = A::F>, I: Iommu, V: Vps> Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    /// Between calls, what the guest that CPU `c` runs may write, by what `c` walks and caches in
    /// context `ctx`, whose tags stand for its partition's root, is in a translation that
    /// `o1_read` allows `c`, of the partition that it runs, to the written frame, as its cache
    /// model `C` says (`lemma_may_write`): by a translation that `c` may use, through `lemma_used`
    /// and the translation's low 48 bits, or by a guest-linear mapping (`lemma_linear_cached`).
    proof fn lemma_guest_read<C: CacheModel<F = A::F>>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        pm: PhysMem,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
        ctx: C::Ctx,
        a: PhysAddr,
    ) -> (e: TlbEntry)
        requires
            self.refines(st),
            protocol_ok(s),
            self.agrees(s),
            s.local.contains_key(c),
            s.local[c].phase == (Phase::Inside { p: st.running(c).partition }),
            self.eptps_ok::<C>(eptp, caps),
            self.mem_ok::<C>(pm),
            self.cpus_ok::<C>(s, tlbs, caps, eptp),
            st.cpus.contains_key(c),
            C::ptr(ctx) == eptp(st.running(c).partition),
            C::current(tlbs(c), ctx),
            C::may_write(pm, caps, tlbs(c), ctx, a),
        ensures
            self.o1_read::<C>(s, c, e),
            e.partition == st.running(c).partition,
            e.mapping.frame == frame_number(a) as nat,
    {
        let q = st.running(c).partition;
        let f = s.local[c].flushed_gen(q);
        let h = self.ept_history(q);
        self.lemma_cache_ok::<C>(st, s, tlbs, pm, caps, eptp, c, q);
        assert(C::root(C::ptr(ctx)) == C::root(eptp(q)));
        C::lemma_may_write(pm, caps, tlbs(c), ctx, a);
        if exists|gpa: u64, tr: C::Tr| #[trigger]
            C::used(pm, caps, tlbs(c), ctx, gpa, tr) && C::rights(tr).write && frame_number(
                C::phys(tr, gpa),
            ) == frame_number(a) {
            let (gpa, tr) = choose|gpa: u64, tr: C::Tr| #[trigger]
                C::used(pm, caps, tlbs(c), ctx, gpa, tr) && C::rights(tr).write && frame_number(
                    C::phys(tr, gpa),
                ) == frame_number(a);
            C::lemma_used(
                tlbs(c),
                h,
                h.len() - 1,
                self.start(q, f),
                self.dead()(q),
                caps,
                ctx,
                self.ept_max_leaf(q),
                self.ept_max_phys(q),
                pm,
                gpa,
                tr,
            );
            let x = gpa & 0xffff_ffff_ffff;
            let k = choose|k: int|
                self.start(q, f) <= k <= h.len() - 1 && #[trigger] C::walked(
                    h[k],
                    C::ptr(ctx),
                    x,
                    tr,
                );
            let e = TlbEntry {
                partition: q,
                gfn: x as nat / 4096,
                mapping: cached_mapping::<C>(tr, x),
            };
            assert(s.local[c].tlb.contains((e.partition, f)));
            assert(C::walked(self.ept_history(e.partition)[k], C::ptr(ctx), x, tr));
            e
        } else {
            let (frame, r) = choose|frame: u64, rights: Rights| #[trigger]
                C::linear(tlbs(c), ctx, frame, rights) && rights.write && frame_number(frame)
                    == frame_number(a);
            self.lemma_linear_cached::<C>(
                s,
                c,
                q,
                f,
                tlbs(c),
                self.dead()(q),
                caps,
                ctx,
                self.ept_max_leaf(q),
                self.ept_max_phys(q),
                frame,
                r,
            );
            choose|e: TlbEntry|
                {
                    &&& #[trigger] self.o1_read::<C>(s, c, e)
                    &&& e.partition == q
                    &&& e.mapping.frame == frame_number(frame) as nat
                }
        }
    }

    /// Between calls, a write that the guest that CPU `c` runs may make, by what `c` walks and
    /// caches in context `ctx`, whose tags stand for its partition's root, reaches a frame that
    /// isn't one of hv's. The translation that it goes through is one that `o1_read` allows `c`
    /// (`lemma_guest_read`), so one that hv-spec's CPU `c` caches: `c`'s pairs are covered
    /// (`lemma_pairs_covered`), and hv-shootdown's `lemma_reads_within` puts the translation among
    /// them. hv-spec's TLB holds only current translations of the partition that a CPU runs
    /// (`inv_tlbs`), and no address space translates to one of hv's frames (T2). Only `c` needs to
    /// run its partition: the other CPUs may be between two partitions.
    pub proof fn lemma_guest_write<C: CacheModel<F = A::F>>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        pm: PhysMem,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
        ctx: C::Ctx,
        a: PhysAddr,
    )
        requires
            self.runs(st),
            inv(st),
            protocol_ok(s),
            self.agrees(s),
            st.cpus.contains_key(c),
            s.local.contains_key(c),
            st.cpus[c] == abs_cpu(s, self.history(), c, st.cpus[c].mode),
            s.local[c].phase == (Phase::Inside { p: st.running(c).partition }),
            self.eptps_ok::<C>(eptp, caps),
            self.mem_ok::<C>(pm),
            self.cpus_ok::<C>(s, tlbs, caps, eptp),
            C::ptr(ctx) == eptp(st.running(c).partition),
            C::current(tlbs(c), ctx),
            C::may_write(pm, caps, tlbs(c), ctx, a),
        ensures
            !st.hv_owned(frame_number(a) as nat),
    {
        let e = self.lemma_guest_read::<C>(unrun(st), s, tlbs, pm, caps, eptp, c, ctx, a);
        let mems = |p: PartitionId| self.memories(p);
        let from = |p: PartitionId, t: nat| self.start(p, t);
        self.lemma_pairs_covered(unrun(st), s, c);
        assert forall|p: PartitionId, t: nat| #[trigger]
            s.local[c].tlb.contains((p, t)) implies covered(
            mems(p),
            from(p, t),
            self.history(),
            p,
            t,
            s.gens[p],
        ) by {}
        // The read's pair and memory, which `o1_read` names (`lemma_reads`).
        self.lemma_reads::<C>(s);
        let (t, k) = choose|t: nat, k: int|
            #![trigger s.local[c].tlb.contains((e.partition, t)), self.memories(e.partition)[k]]
            {
                &&& s.local[c].tlb.contains((e.partition, t))
                &&& self.start(e.partition, t) <= k < self.memories(e.partition).len()
                &&& holds(self.memories(e.partition)[k], e.gfn, e.mapping)
            };
        assert forall|x: TlbEntry| #[trigger] set![e].contains(x) implies exists|u: nat, j: int|
            #![trigger s.local[c].tlb.contains((x.partition, u)), mems(x.partition)[j]]
            {
                &&& s.local[c].tlb.contains((x.partition, u))
                &&& from(x.partition, u) <= j < mems(x.partition).len()
                &&& holds(mems(x.partition)[j], x.gfn, x.mapping)
            } by {
            assert(x == e);
            assert(mems(x.partition)[k] == self.memories(e.partition)[k]);
            assert(s.local[c].tlb.contains((x.partition, t)));
            assert(from(x.partition, t) <= k < mems(x.partition).len());
            assert(holds(mems(x.partition)[k], x.gfn, x.mapping));
        }
        lemma_reads_within(s, self.history(), c, mems, from, set![e]);
        assert(set![e].contains(e));
        assert(st.cpus[c].tlb.contains(e));
        assert(st.tlb_current(e));
        lemma_inv_t2(st);
        assert(!st.hv_owned(st.aspace(e.partition)[e.gfn].frame));
    }

    /// Each pair that CPU `c` holds is of a live partition, at a generation up to its own, whose
    /// EPT is covered from the memory at which that generation began: `lemma_t4`'s premise, for one
    /// CPU. Between calls, no unmap or retirement is in progress.
    proof fn lemma_pairs_covered(&self, st: State, s: ShootdownProtocol::State, c: CpuId)
        requires
            self.refines(st),
            protocol_ok(s),
            self.agrees(s),
            s.local.contains_key(c),
        ensures
            forall|p: PartitionId, t: nat| #[trigger]
                s.local[c].tlb.contains((p, t)) ==> covered(
                    self.memories(p),
                    self.start(p, t),
                    self.history(),
                    p,
                    t,
                    s.gens[p],
                ),
    {
        self.cpus.lemma_view();
        let l = s.local[c];
        assert(l.ok(s.gens, s.last));
        assert forall|p: PartitionId, t: nat| #[trigger] l.tlb.contains((p, t)) implies covered(
            self.memories(p),
            self.start(p, t),
            self.history(),
            p,
            t,
            s.gens[p],
        ) by {
            assert(s.ops.contains_key(p));
            if s.ops[p] is Free {
                assert(l.clean(p));
            }
            assert(!self.cpus.pending(p));
            assert(self.cpus.generation(p) is Some);
            self.lemma_covered(st, p, 0);
            self.lemma_covered(st, p, t);
        }
    }

    /// Between calls, guests' writes, in contexts whose tags stand for their partitions' roots,
    /// keep `mem_ok`. Each reaches a frame that isn't one of hv's (`lemma_guest_write`), so it
    /// misses every table of every EPT (`lemma_unowned_ept_writes`).
    pub proof fn lemma_guest_writes<C: CacheModel<F = A::F>>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        pm: PhysMem,
        pm2: PhysMem,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        ctxs: spec_fn(CpuId) -> C::Ctx,
    )
        requires
            self.runs(st),
            inv(st),
            protocol_ok(s),
            self.agrees(s),
            forall|c: CpuId| #[trigger]
                st.cpus.contains_key(c) ==> {
                    &&& s.local.contains_key(c)
                    &&& st.cpus[c] == abs_cpu(s, self.history(), c, st.cpus[c].mode)
                    &&& s.local[c].phase == (Phase::Inside { p: st.running(c).partition })
                    &&& C::ptr(ctxs(c)) == eptp(st.running(c).partition)
                },
            self.eptps_ok::<C>(eptp, caps),
            self.mem_ok::<C>(pm),
            self.cpus_ok::<C>(s, tlbs, caps, eptp),
            guests_wrote::<C>(st, pm, pm2, caps, tlbs, ctxs),
        ensures
            self.mem_ok::<C>(pm2),
    {
        assert forall|a: PhysAddr| #[trigger] pm2(a) != pm(a) implies !st.hv_owned(
            frame_number(a) as nat,
        ) by {
            let c = choose|c: CpuId|
                st.cpus.contains_key(c) && C::current(tlbs(c), ctxs(c)) && #[trigger] C::may_write(
                    pm,
                    caps,
                    tlbs(c),
                    ctxs(c),
                    a,
                );
            self.lemma_guest_write::<C>(st, s, tlbs, pm, caps, eptp, c, ctxs(c), a);
        }
        self.lemma_unowned_ept_writes::<C>(unrun(st), pm, pm2);
    }

    /// Between calls, a word that one write of a CPU's processor (`cpu_wrote`), from physical
    /// memory `pm1` to `pm2`, changes is in a frame that the guest that some CPU runs may write in
    /// `pm`, while `pm` and `pm1` both hold every EPT's current memory. The backend's model puts
    /// the word in a frame that the guest may write in `pm1`, or among those that the processor's
    /// walks may write (the model's `lemma_writes`). The walks leave the word as it was
    /// (`lemma_walk_write`), and what the guest may write in `pm1`, it may write in `pm`
    /// (`lemma_may_write_kept`).
    proof fn lemma_cpu_write<C: CacheModel<F = A::F>>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        pm: PhysMem,
        pm1: PhysMem,
        pm2: PhysMem,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        a: PhysAddr,
    )
        requires
            self.runs(st),
            protocol_ok(s),
            self.agrees(s),
            forall|c: CpuId| #[trigger]
                st.cpus.contains_key(c) ==> s.local.contains_key(c) && (s.local[c].phase is Inside
                    ==> {
                    &&& s.local[c].phase == (Phase::Inside { p: st.running(c).partition })
                    &&& C::ptr(ctxs(c)) == eptp(st.running(c).partition)
                }),
            self.eptps_ok::<C>(eptp, caps),
            self.cpus_ok::<C>(s, tlbs, caps, eptp),
            self.mem_ok::<C>(pm),
            self.mem_ok::<C>(pm1),
            cpu_wrote::<C>(st, s, pm1, pm2, caps, tlbs, ctxs),
            pm2(a) != pm1(a),
        ensures
            exists|c: CpuId|
                st.cpus.contains_key(c) && s.local.contains_key(c) && s.local[c].phase is Inside
                    && C::current(tlbs(c), ctxs(c)) && #[trigger] C::may_write(
                    pm,
                    caps,
                    tlbs(c),
                    ctxs(c),
                    a,
                ),
    {
        let c = choose|c: CpuId|
            st.cpus.contains_key(c) && s.local.contains_key(c) && s.local[c].phase is Inside
                && C::current(tlbs(c), ctxs(c)) && #[trigger] C::writes(
                pm1,
                pm2,
                caps,
                tlbs(c),
                ctxs(c),
            );
        let q = st.running(c).partition;
        let h = self.ept_history(q);
        let fi = self.start(q, s.local[c].flushed_gen(q));
        self.lemma_cache_ok::<C>(unrun(st), s, tlbs, pm, caps, eptp, c, q);
        self.lemma_cache_ok::<C>(unrun(st), s, tlbs, pm1, caps, eptp, c, q);
        assert(C::root(C::ptr(ctxs(c))) == C::root(eptp(q)));
        C::lemma_writes(pm1, pm2, caps, tlbs(c), ctxs(c), a);
        if C::walk_write(pm1, caps, tlbs(c), ctxs(c), a, pm2(a)) {
            C::lemma_walk_write(
                tlbs(c),
                h,
                h.len() - 1,
                fi,
                self.dead()(q),
                caps,
                ctxs(c),
                self.ept_max_leaf(q),
                self.ept_max_phys(q),
                pm1,
                a,
                pm2(a),
            );
        } else {
            C::lemma_may_write_kept(
                tlbs(c),
                h,
                h.len() - 1,
                fi,
                self.dead()(q),
                caps,
                ctxs(c),
                self.ept_max_leaf(q),
                self.ept_max_phys(q),
                pm,
                pm1,
                a,
            );
        }
    }

    /// Between calls, a trace of writes of the CPUs' processors (`cpus_wrote`) changes only words
    /// in frames that the guests that the CPUs run may write in its first memory, which holds every
    /// EPT's current memory: `hardware_wrote`'s guest clause, and `guests_wrote`, over its first
    /// and last memories. Each write is judged at the memory of its time (`lemma_cpu_write`), and
    /// changes no word in one of hv's frames (`lemma_guest_write`), so each memory of the trace
    /// holds every EPT's current memory too (`lemma_unowned_ept_writes`).
    pub proof fn lemma_cpus_wrote<C: CacheModel<F = A::F>>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        pms: Seq<PhysMem>,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        ctxs: spec_fn(CpuId) -> C::Ctx,
    )
        requires
            self.runs(st),
            inv(st),
            protocol_ok(s),
            self.agrees(s),
            forall|c: CpuId| #[trigger]
                st.cpus.contains_key(c) ==> s.local.contains_key(c) && (s.local[c].phase is Inside
                    ==> {
                    &&& st.cpus[c] == abs_cpu(s, self.history(), c, st.cpus[c].mode)
                    &&& s.local[c].phase == (Phase::Inside { p: st.running(c).partition })
                    &&& C::ptr(ctxs(c)) == eptp(st.running(c).partition)
                }),
            self.eptps_ok::<C>(eptp, caps),
            self.cpus_ok::<C>(s, tlbs, caps, eptp),
            cpus_wrote::<C>(st, s, pms, caps, tlbs, ctxs),
            self.mem_ok::<C>(pms[0]),
        ensures
            self.mem_ok::<C>(pms.last()),
            forall|a: PhysAddr| #[trigger]
                pms.last()(a) != pms[0](a) ==> exists|c: CpuId|
                    st.cpus.contains_key(c) && s.local.contains_key(c) && s.local[c].phase is Inside
                        && C::current(tlbs(c), ctxs(c)) && #[trigger] C::may_write(
                        pms[0],
                        caps,
                        tlbs(c),
                        ctxs(c),
                        a,
                    ),
            guests_wrote::<C>(st, pms[0], pms.last(), caps, tlbs, ctxs),
        decreases pms.len(),
    {
        let pm = pms[0];
        if pms.len() > 1 {
            let n = pms.len() - 1;
            let pre = pms.subrange(0, n);
            assert forall|k: int| 0 <= k < pre.len() - 1 implies #[trigger] cpu_wrote::<C>(
                st,
                s,
                pre[k],
                pre[k + 1],
                caps,
                tlbs,
                ctxs,
            ) by {
                assert(cpu_wrote::<C>(st, s, pms[k], pms[k + 1], caps, tlbs, ctxs));
            }
            self.lemma_cpus_wrote::<C>(st, s, tlbs, pre, caps, eptp, ctxs);
            let pm1 = pms[n - 1];
            let pm2 = pms[n];
            assert(pre[0] == pm && pre.last() == pm1);
            assert(cpu_wrote::<C>(st, s, pms[n - 1], pms[(n - 1) + 1], caps, tlbs, ctxs));
            assert forall|a: PhysAddr| #[trigger] pm2(a) != pm(a) implies exists|c: CpuId|
                st.cpus.contains_key(c) && s.local.contains_key(c) && s.local[c].phase is Inside
                    && C::current(tlbs(c), ctxs(c)) && #[trigger] C::may_write(
                    pm,
                    caps,
                    tlbs(c),
                    ctxs(c),
                    a,
                ) by {
                if pm2(a) != pm1(a) {
                    self.lemma_cpu_write::<C>(st, s, tlbs, pm, pm1, pm2, caps, eptp, ctxs, a);
                }
            }
            assert forall|a: PhysAddr| #[trigger] pm2(a) != pm(a) implies !st.hv_owned(
                frame_number(a) as nat,
            ) by {
                let c = choose|c: CpuId|
                    st.cpus.contains_key(c) && s.local.contains_key(c) && s.local[c].phase is Inside
                        && C::current(tlbs(c), ctxs(c)) && #[trigger] C::may_write(
                        pm,
                        caps,
                        tlbs(c),
                        ctxs(c),
                        a,
                    );
                self.lemma_guest_write::<C>(st, s, tlbs, pm, caps, eptp, c, ctxs(c), a);
            }
            self.lemma_unowned_ept_writes::<C>(unrun(st), pm, pm2);
        }
    }
}

} // verus!
