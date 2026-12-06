// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the CPUs really cache, on the real table, for the run loop (T4's O1 and O2).
//!
//! `cpu`'s per-CPU model takes four things of the table and the machine. This module names them on
//! the real table:
//! - `dead`: the tables that hv dropped from a partition's EPT and hasn't released, the
//!   quarantine's frames. The root's EPT drops none.
//! - `eptps_ok`: the EPT pointers that hv's CPUs run each partition with locate its EPT's root,
//!   and hardware walks them as hv builds them.
//! - `mem_ok`: physical memory holds each partition's current EPT memory, and reads the dead
//!   tables as not present. That's the run loop's hypothesis, as `refines` is: no component can
//!   state it alone (composition.md).
//! - `cpus_ok`: what each CPU caches is what hv-paging's model allows for its live pairs
//!   (`cpu_ok`), which `cpu`'s lemmas keep step by step.
//!
//! `lemma_o1_reads` then puts each translation that a CPU may use for the partition that it runs
//! within what `o1_read` allows it, and `lemma_t4_o1` within hv-spec's TLB.

use hv_hwspec::addr::{PhysMem, frame_number};
use hv_hwspec::ept::{EptCaps, EptResult, EptTranslation, eptrta};
use hv_hwspec::tlb::{CombinedCached, TlbState, ept_may_translate};
use hv_paging::ept::cache::{dead_ok, eptp_ok};
use hv_paging::table::spec::agrees;
use hv_shootdown::protocol::{Phase, ShootdownProtocol};
use hv_shootdown::refinement::{abs_cpu, protocol_ok};
use hv_spec::prim::*;
use hv_spec::state::{FrameState, State, TlbEntry};
use vstd::prelude::*;

use super::*;
use crate::ports::spec::pool_of;

verus! {

/// Whether a CPU that runs a guest in context `ctx`, caching `s`, in physical memory `pm`, may use
/// translation `e`, as its cache model `C` says: it may translate a guest-physical address of `e`'s
/// guest frame, below 2^52, to `e`'s mapping, by walking memory or through what it caches.
pub open spec fn used<C: CacheModel>(
    pm: PhysMem,
    caps: C::Caps,
    s: C::State,
    ctx: C::Ctx,
    e: TlbEntry,
) -> bool {
    exists|gpa: u64, tr: C::Tr|
        {
            &&& gpa < 0x10_0000_0000_0000
            &&& e.gfn == gpa as nat / 4096
            &&& e.mapping == cached_mapping::<C>(tr, gpa)
            &&& #[trigger] C::used(pm, caps, s, ctx, gpa, tr)
        }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// The tables that hv dropped from partition `p`'s EPT and hasn't released: the quarantine's
    /// frames that left p's tables, as the addresses that entries name.
    pub open(super) spec fn dead(&self) -> spec_fn(PartitionId) -> Set<u64> {
        |p: PartitionId|
            self.quarantine@.dom().filter(|f: Frame| self.quarantine@[f] == p).map_by(
                |f: Frame| (f * 4096) as u64,
                |t: u64| (t / 4096) as nat,
            )
    }

    /// The pointers `eptp` name each partition's EPT root, and `caps` lets a processor of cache
    /// model `C` walk its tables as hv builds them.
    pub open(super) spec fn eptps_ok<C: CacheModel>(
        &self,
        eptp: spec_fn(PartitionId) -> u64,
        caps: C::Caps,
    ) -> bool {
        forall|p: PartitionId| #[trigger]
            self.ept_partition(p) ==> {
                &&& C::root(eptp(p)) as nat == self.ept_root(p)
                &&& C::ptr_ok(eptp(p), caps, self.ept_max_leaf(p), self.ept_max_phys(p))
            }
    }

    /// Physical memory `pm` holds each partition's current EPT memory, and a processor of cache
    /// model `C` reads the tables that hv dropped from it and hasn't released as not present.
    pub open(super) spec fn mem_ok<C: CacheModel>(&self, pm: PhysMem) -> bool {
        forall|p: PartitionId| #[trigger]
            self.ept_partition(p) ==> agrees(pm, self.ept_history(p).last()) && C::dead_ok(
                pm,
                self.dead()(p),
            )
    }

    /// What each CPU of protocol state `s` really caches, `tlbs(c)`, is what its cache model `C`
    /// allows for its live pairs, with the quarantine as the dead tables (`cpu_ok`).
    pub open(super) spec fn cpus_ok<C: CacheModel>(
        &self,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
    ) -> bool {
        forall|c: CpuId| #[trigger]
            s.local.contains_key(c) ==> self.cpu_ok::<C>(
                s.local[c],
                s.gens,
                tlbs(c),
                self.dead(),
                caps,
                eptp,
            )
    }

    /// A CPU that runs partition `p` between calls holds a pair for `p`, at the generation at which
    /// it last flushed `p`, which is live, and `p` is the root or a child.
    pub(super) proof fn lemma_running(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        c: CpuId,
        p: PartitionId,
    )
        requires
            self.refines(st),
            protocol_ok(s),
            self.agrees(s),
            s.local.contains_key(c),
            s.local[c].phase == (Phase::Inside { p }),
        ensures
            self.ept_partition(p),
            s.local[c].tlb.contains((p, s.local[c].flushed_gen(p))),
            s.local[c].flushed_gen(p) <= self.generation(p),
            cpu::live_pair(s.local[c], s.gens, p, s.local[c].flushed_gen(p)),
    {
        self.cpus.lemma_view();
        let l = s.local[c];
        assert(l.ok(s.gens, s.last));
        let f = l.flushed_gen(p);
        assert(l.tlb.contains((p, f)));
        assert(s.ops.contains_key(p));
        if s.ops[p] is Free {
            assert(l.clean(p));
        }
        assert(!self.cpus.pending(p));
        assert(self.cpus.generation(p) is Some);
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt<F = A::F>, I: Iommu, V: Vps> Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    /// Each translation that a CPU may use for the partition that it runs, by what it really
    /// caches, is one that `o1_read` allows it (`lemma_cached`), and each guest-linear mapping that
    /// it may use reaches the frame of one, with permissions within its own
    /// (`lemma_linear_cached`). Its hypotheses are the run loop's: the table refines `st` between
    /// calls, `s` is a state of the shootdown protocol whose fields that the table's lock holds are
    /// the table's, each CPU of `st` runs the partition that `st` says, in context `ctxs(c)`, whose
    /// pointer is that partition's, `eptp`, and whose tags stand for its root (`current`), physical
    /// memory is `pm` (`mem_ok`), and what each CPU caches is `tlbs(c)` (`cpus_ok`).
    pub proof fn lemma_o1_reads<C: CacheModel<F = A::F>>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        reads: spec_fn(CpuId) -> Set<TlbEntry>,
        tlbs: spec_fn(CpuId) -> C::State,
        ctxs: spec_fn(CpuId) -> C::Ctx,
        pm: PhysMem,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            self.refines(st),
            protocol_ok(s),
            self.agrees(s),
            forall|c: CpuId| #[trigger]
                st.cpus.contains_key(c) ==> {
                    &&& s.local.contains_key(c)
                    &&& s.local[c].phase == (Phase::Inside { p: st.running(c).partition })
                    &&& C::ptr(ctxs(c)) == eptp(st.running(c).partition)
                    &&& C::current(tlbs(c), ctxs(c))
                },
            self.eptps_ok::<C>(eptp, caps),
            self.mem_ok::<C>(pm),
            self.cpus_ok::<C>(s, tlbs, caps, eptp),
            forall|c: CpuId, e: TlbEntry|
                st.cpus.contains_key(c) && #[trigger] reads(c).contains(e) ==> {
                    &&& e.partition == st.running(c).partition
                    &&& used::<C>(pm, caps, tlbs(c), ctxs(c), e)
                },
        ensures
            forall|c: CpuId, e: TlbEntry|
                st.cpus.contains_key(c) && #[trigger] reads(c).contains(e) ==> self.o1_read::<C>(
                    s,
                    c,
                    e,
                ),
            forall|c: CpuId, frame: u64, rights: Rights|
                st.cpus.contains_key(c) && #[trigger] C::linear(tlbs(c), ctxs(c), frame, rights)
                    ==> exists|e: TlbEntry|
                    #![trigger self.o1_read::<C>(s, c, e)]
                    {
                        &&& self.o1_read::<C>(s, c, e)
                        &&& e.partition == st.running(c).partition
                        &&& e.mapping.frame == frame_number(frame) as nat
                        &&& rights.read ==> e.mapping.perms.read
                        &&& rights.write ==> e.mapping.perms.write
                        &&& rights.execute ==> e.mapping.perms.execute
                    },
    {
        assert forall|c: CpuId, e: TlbEntry|
            st.cpus.contains_key(c) && #[trigger] reads(c).contains(e) implies self.o1_read::<C>(
            s,
            c,
            e,
        ) by {
            let p = e.partition;
            let (gpa, tr) = choose|gpa: u64, tr: C::Tr|
                {
                    &&& gpa < 0x10_0000_0000_0000
                    &&& e.gfn == gpa as nat / 4096
                    &&& e.mapping == cached_mapping::<C>(tr, gpa)
                    &&& #[trigger] C::used(pm, caps, tlbs(c), ctxs(c), gpa, tr)
                };
            self.lemma_cache_ok::<C>(st, s, tlbs, pm, caps, eptp, c, p);
            assert(C::root(C::ptr(ctxs(c))) == C::root(eptp(p)));
            let f = s.local[c].flushed_gen(p);
            self.lemma_cached::<C>(
                s,
                c,
                p,
                f,
                tlbs(c),
                self.dead()(p),
                caps,
                ctxs(c),
                self.ept_max_leaf(p),
                self.ept_max_phys(p),
                pm,
                gpa,
                tr,
            );
        }
        assert forall|c: CpuId, frame: u64, rights: Rights|
            st.cpus.contains_key(c) && #[trigger] C::linear(
                tlbs(c),
                ctxs(c),
                frame,
                rights,
            ) implies exists|e: TlbEntry|
            #![trigger self.o1_read::<C>(s, c, e)]
            {
                &&& self.o1_read::<C>(s, c, e)
                &&& e.partition == st.running(c).partition
                &&& e.mapping.frame == frame_number(frame) as nat
                &&& rights.read ==> e.mapping.perms.read
                &&& rights.write ==> e.mapping.perms.write
                &&& rights.execute ==> e.mapping.perms.execute
            } by {
            let p = st.running(c).partition;
            self.lemma_cache_ok::<C>(st, s, tlbs, pm, caps, eptp, c, p);
            assert(C::root(C::ptr(ctxs(c))) == C::root(eptp(p)));
            let f = s.local[c].flushed_gen(p);
            self.lemma_linear_cached::<C>(
                s,
                c,
                p,
                f,
                tlbs(c),
                self.dead()(p),
                caps,
                ctxs(c),
                self.ept_max_leaf(p),
                self.ept_max_phys(p),
                frame,
                rights,
            );
        }
    }
}

impl<A: AddressSpace<F = Ept>, S: Shootdown, E: RootEpt<F = Ept>, I: Iommu, V: Vps> Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    /// What guests' writes take of a CPU `c` that runs partition `p`, from the run loop's
    /// hypotheses: `lemma_cache_ok` for EPT's cache model, with the walks from the root that p's
    /// EPT pointer locates.
    pub(super) proof fn lemma_ept_cache_ok(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> TlbState,
        pm: PhysMem,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
        p: PartitionId,
    )
        requires
            self.refines(st),
            protocol_ok(s),
            self.agrees(s),
            s.local.contains_key(c),
            s.local[c].phase == (Phase::Inside { p }),
            self.eptps_ok::<EptCache>(eptp, caps),
            self.mem_ok::<EptCache>(pm),
            self.cpus_ok::<EptCache>(s, tlbs, caps, eptp),
        ensures
            ({
                let f = s.local[c].flushed_gen(p);
                let h = self.ept_history(p);
                &&& s.local[c].tlb.contains((p, f))
                &&& eptrta(eptp(p)) as nat == self.ept_root(p)
                &&& eptp_ok(eptp(p), caps, self.ept_max_leaf(p), self.ept_max_phys(p))
                &&& self.ept_max_leaf(p) <= 3
                &&& 0 <= self.start(p, f) < h.len()
                &&& forall|k: int|
                    self.start(p, f) <= k < h.len() ==> #[trigger] walks_ok(
                        h[k],
                        eptp(p),
                        self.ept_max_leaf(p),
                        self.ept_max_phys(p),
                    )
                &&& tlb_ok(tlbs(c), h, h.len() - 1, self.start(p, f), self.dead()(p), caps, eptp(p))
                &&& agrees(pm, h.last())
                &&& dead_ok(pm, self.dead()(p))
            }),
    {
        self.lemma_cache_ok::<EptCache>(st, s, tlbs, pm, caps, eptp, c, p);
        let f = s.local[c].flushed_gen(p);
        let h = self.ept_history(p);
        let (ml, mp) = (self.ept_max_leaf(p), self.ept_max_phys(p));
        assert forall|k: int| self.start(p, f) <= k < h.len() implies #[trigger] walks_ok(
            h[k],
            eptp(p),
            ml,
            mp,
        ) by {
            assert(hv_paging::cache::walks_ok::<Ept>(h[k], EptCache::root(eptp(p)), ml, mp));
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
    /// What `cpu`'s lemmas take of a CPU `c` that runs partition `p`, from the run loop's
    /// hypotheses over cache model `C`: its pair for `p`, p's pointer, the walks of p's EPT's
    /// memories since the pair's generation began, what `c` caches of them, and what physical
    /// memory holds of them.
    pub(super) proof fn lemma_cache_ok<C: CacheModel<F = A::F>>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        tlbs: spec_fn(CpuId) -> C::State,
        pm: PhysMem,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        c: CpuId,
        p: PartitionId,
    )
        requires
            self.refines(st),
            protocol_ok(s),
            self.agrees(s),
            s.local.contains_key(c),
            s.local[c].phase == (Phase::Inside { p }),
            self.eptps_ok::<C>(eptp, caps),
            self.mem_ok::<C>(pm),
            self.cpus_ok::<C>(s, tlbs, caps, eptp),
        ensures
            ({
                let f = s.local[c].flushed_gen(p);
                let h = self.ept_history(p);
                &&& s.local[c].tlb.contains((p, f))
                &&& C::root(eptp(p)) as nat == self.ept_root(p)
                &&& C::root(eptp(p)) == self.ept_rta(p)
                &&& C::ptr_ok(eptp(p), caps, self.ept_max_leaf(p), self.ept_max_phys(p))
                &&& self.ept_max_leaf(p) <= 3
                &&& 0 <= self.start(p, f) < h.len()
                &&& forall|k: int|
                    self.start(p, f) <= k < h.len() ==> #[trigger] hv_paging::cache::walks_ok::<
                        C::F,
                    >(h[k], C::root(eptp(p)), self.ept_max_leaf(p), self.ept_max_phys(p))
                &&& C::ok(tlbs(c), h, h.len() - 1, self.start(p, f), self.dead()(p), caps, eptp(p))
                &&& agrees(pm, h.last())
                &&& C::dead_ok(pm, self.dead()(p))
            }),
    {
        self.lemma_running(st, s, c, p);
        let f = s.local[c].flushed_gen(p);
        assert(self.cpu_ok::<C>(s.local[c], s.gens, tlbs(c), self.dead(), caps, eptp));
        assert(C::root(eptp(p)) as nat == self.ept_root(p));
        assert(C::root(eptp(p)) == self.ept_rta(p));
        if p == ROOT {
            self.root.ept.lemma_history();
            self.root.ept.lemma_current();
        } else {
            self.child(p).space.lemma_history();
        }
        self.lemma_walks(p, f);
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// The frame of partition `p`'s EPT root table holds p's metadata if `p` is a child, since it's
    /// one of p's tables, and is one of hv's frames if `p` is the root.
    proof fn lemma_root_frame(&self, p: PartitionId)
        requires
            self.wf(),
            self.ept_partition(p),
        ensures
            p == ROOT ==> self.frames@.contains_key(self.root.ept.root_table())
                && self.frames@[self.root.ept.root_table()] is Hv,
            p != ROOT ==> self.frames@.contains_key(self.child(p).space.root_table())
                && self.frames@[self.child(p).space.root_table()] == (FrameState::HvPool {
                user: Some(p),
            }),
    {
        if p != ROOT {
            let rt = self.child(p).space.root_table();
            self.child(p).space.lemma_history();
            assert(pool_of(self.frames@, p) == self.metadata(p));
            assert(self.metadata(p).contains(rt));
            assert(pool_of(self.frames@, p).contains(rt));
        }
    }

    /// Distinct partitions with EPTs have distinct EPT roots, which CPUs tag what they cache with:
    /// a child's root table holds its metadata alone, and the root's is one of hv's frames.
    pub proof fn lemma_roots(&self)
        requires
            self.wf(),
        ensures
            forall|p: PartitionId, q: PartitionId|
                self.ept_partition(p) && self.ept_partition(q) && p != q
                    ==> #[trigger] self.ept_root(p) != #[trigger] self.ept_root(q),
    {
        assert forall|p: PartitionId, q: PartitionId|
            self.ept_partition(p) && self.ept_partition(q) && p
                != q implies #[trigger] self.ept_root(p) != #[trigger] self.ept_root(q) by {
            self.lemma_root_frame(p);
            self.lemma_root_frame(q);
            let a = if p == ROOT {
                self.root.ept.root_table()
            } else {
                self.child(p).space.root_table()
            };
            let b = if q == ROOT {
                self.root.ept.root_table()
            } else {
                self.child(q).space.root_table()
            };
            assert(a != b);
            assert(a * 4096 != b * 4096) by (nonlinear_arith)
                requires
                    a != b,
            ;
        }
    }

    /// What `lemma_cpu_fill` takes of the pointers of a CPU `c` that runs partition `q`: every
    /// other partition that it holds a pair for, and every other partition with an EPT, has
    /// another root in cache model `C`. A pair's partition is live or in an unmap, so it has an
    /// EPT: a free identifier's CPUs are clean, and no retirement is in progress while the lock is
    /// held.
    pub proof fn lemma_fill_tags<C: CacheModel>(
        &self,
        s: ShootdownProtocol::State,
        c: CpuId,
        q: PartitionId,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            self.wf(),
            protocol_ok(s),
            self.agrees(s),
            s.local.contains_key(c),
            self.eptps_ok::<C>(eptp, caps),
            self.ept_partition(q),
        ensures
            forall|p: PartitionId, t: nat| #[trigger]
                s.local[c].tlb.contains((p, t)) && p != q ==> C::root(eptp(p)) != C::root(eptp(q)),
            forall|p: PartitionId| #[trigger]
                self.ept_partition(p) && p != q ==> C::root(eptp(p)) != C::root(eptp(q)),
    {
        self.lemma_roots();
        self.cpus.lemma_view();
        let l = s.local[c];
        assert(l.ok(s.gens, s.last));
        assert forall|p: PartitionId, t: nat| #[trigger]
            l.tlb.contains((p, t)) && p != q implies self.ept_partition(p) by {
            assert(s.ops.contains_key(p));
            if s.ops[p] is Free {
                assert(l.clean(p));
            }
            assert(self.cpus.generation(p) is Some);
        }
        assert forall|p: PartitionId| #[trigger] self.ept_partition(p) && p != q implies C::root(
            eptp(p),
        ) != C::root(eptp(q)) by {
            assert(self.ept_root(p) != self.ept_root(q));
        }
    }
}

} // verus!
