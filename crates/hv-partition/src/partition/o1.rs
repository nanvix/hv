// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv's CPUs really cache of the partitions' EPTs, for T4 (O1 and O2). hv-paging's model of
//! a processor's cache (`hv_paging::cache::CacheModel`, VMX's over hv-hwspec's TLB model) puts
//! whatever a CPU may translate with what it caches of an EPT within the translations of the EPT's
//! memories since its flush (`ok`, `lemma_used`). The pair `(p, t)` that the shootdown protocol
//! gives a CPU for partition `p` stands for a flush at generation `t` or later (O2). So for a CPU
//! whose cache `ok` describes from the memory at which generation `t` began, `start(p, t)`, what it
//! may use is among the translations that `o1_read` allows it (`lemma_cached`,
//! `lemma_linear_cached`). Those are within what the EPT's memories hold from `start(p, t)` on
//! (`lemma_reads`), which is the reads hypothesis of `lemma_t4` for any reads that `o1_read`
//! allows.
//!
//! The run loop's side states each CPU's cache over a cache model (`hv_paging::cache::CacheModel`),
//! one per backend, and keeps VMX's names: a partition's `ept_*` tables and its pointer `eptp(p)`
//! are its nested tables and the pointer that names their root, EPT's or NPT's.

use hv_hwspec::addr::{PhysMem, frame_number};
use hv_hwspec::bits::mask;
use hv_hwspec::ept::{EptCaps, EptResult, EptTranslation, ept_phys_addr, eptrta};
use hv_hwspec::table::table_index;
use hv_hwspec::tlb::{CombinedCached, TlbState, ept_may_translate};
use hv_paging::cache::CacheModel;
use hv_paging::ept::Ept;
use hv_paging::ept::cache::{dead_ok, eptp_ok, lemma_translate, tlb_ok, translated, walks_ok};
use hv_paging::ept::model::EptCache;
use hv_paging::ept::proofs::{lemma_translated_walk, lemma_translation};
use hv_paging::format::{Entry, Format, MAX_PHYS};
use hv_paging::nested::Rights;
use hv_paging::table::proofs::lemma_walk_leaf;
use hv_paging::table::spec::{agrees, walk, walk_wf};
use hv_shootdown::protocol::{Local, Phase, ShootdownProtocol};
use hv_shootdown::refinement::{abs_cpu, holds, protocol_ok};
use hv_spec::invariant::inv_tlbs;
use hv_spec::prim::*;
use hv_spec::state::{IotlbEntry, State, TlbEntry};
use hv_virt::nested::spec::perms;
use vstd::prelude::*;

use super::*;

pub mod caches;
pub mod call;
pub mod cpu;
pub mod dma;
pub mod drops;
pub mod hold;
pub mod memory;
pub mod release;
pub mod steps;
pub mod system;
pub mod table;
pub mod takeover;
pub mod units;
pub mod writes;

verus! {

/// What translation `tr`, which a processor of cache model `C` may use for guest-physical address
/// `gpa`, maps `gpa`'s guest frame to: the frame that holds `gpa`'s address in `tr`'s page, with
/// `tr`'s rights.
pub open spec fn cached_mapping<C: CacheModel>(tr: C::Tr, gpa: u64) -> Mapping {
    Mapping { frame: frame_number(C::phys(tr, gpa)) as nat, perms: perms(C::rights(tr)) }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// The memories that hold partition `p`'s EPT, the root's or a child's, in the order of hv's
    /// writes: what hardware walks, of which `memories(p)` holds the translations.
    pub open(super) spec fn ept_history(&self, p: PartitionId) -> Seq<Map<u64, Seq<u64>>> {
        if p == ROOT {
            self.root.ept.history()
        } else {
            self.child(p).space.history()
        }
    }

    /// The physical address of partition `p`'s EPT root, which an EPT pointer for `p` names.
    pub open(super) spec fn ept_root(&self, p: PartitionId) -> nat {
        if p == ROOT {
            self.root.ept.root_table() * 4096
        } else {
            self.child(p).space.root_table() * 4096
        }
    }

    /// Partition `p` is the root or a child in the table: one with an EPT.
    pub open(super) spec fn ept_partition(&self, p: PartitionId) -> bool {
        p == ROOT || self.live(p)
    }

    /// Whether `tlb`, what a CPU whose protocol state is `l` really caches, is what its
    /// processor's cache model `C` allows (O1, with O2's flush index): for each of its live pairs
    /// `(p, t)` (`cpu::live_pair`), `C::ok` from `start(p, t)`, with `dead(p)` the tables that hv
    /// dropped from p's EPT and hasn't released, and `eptp(p)` the pointer that names p's root;
    /// nothing under the root of a partition that it caches nothing of; and nothing under a frame
    /// that isn't the root of a partition that it holds a pair of (`cpu::tags_paired`), which a
    /// new partition needs of its root. `cpu`'s lemmas keep it through each step.
    pub open(super) spec fn cpu_ok<C: CacheModel>(
        &self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: C::State,
        dead: spec_fn(PartitionId) -> Set<u64>,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
    ) -> bool {
        &&& forall|p: PartitionId, t: nat| #[trigger]
            l.tlb.contains((p, t)) && cpu::live_pair(l, gens, p, t) ==> C::ok(
                tlb,
                self.ept_history(p),
                self.ept_history(p).len() - 1,
                self.start(p, t),
                dead(p),
                caps,
                eptp(p),
            )
        &&& forall|p: PartitionId| #[trigger]
            l.clean(p) && self.ept_partition(p) ==> cpu::tlb_clean::<C>(tlb, eptp(p))
        &&& cpu::tags_paired::<C>(l, tlb, eptp)
    }

    /// Whether CPU `c` may read translation `e` of the partitions' EPTs by the pairs that protocol
    /// state `s` gives it, as a processor of cache model `C` walks them: for a pair `(p, t)`,
    /// `e` is a translation that a walk of a memory of p's EPT, from the one at which generation
    /// `t` began, finds from p's root.
    pub open(super) spec fn o1_read<C: CacheModel>(
        &self,
        s: ShootdownProtocol::State,
        c: CpuId,
        e: TlbEntry,
    ) -> bool {
        exists|t: nat, k: int, ptr: u64, gpa: u64, tr: C::Tr|
            {
                &&& #[trigger] s.local[c].tlb.contains((e.partition, t))
                &&& self.start(e.partition, t) <= k < self.ept_history(e.partition).len()
                &&& C::root(ptr) as nat == self.ept_root(e.partition)
                &&& #[trigger] C::walked(self.ept_history(e.partition)[k], ptr, gpa, tr)
                &&& e.gfn == gpa as nat / 4096
                &&& e.mapping == cached_mapping::<C>(tr, gpa)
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
    /// What `o1_read` allows a CPU is what `lemma_t4` needs of its reads: each translation is one
    /// that a memory of its partition's EPT holds, from the memory at which the generation of the
    /// CPU's pair began on. The model's `lemma_walked` takes what a processor translates to what
    /// the format's walk finds, and the ports' `lemma_walked` takes that to the memory's.
    pub proof fn lemma_reads<C: CacheModel<F = A::F>>(&self, s: ShootdownProtocol::State)
        ensures
            forall|c: CpuId, e: TlbEntry| #[trigger]
                self.o1_read::<C>(s, c, e) ==> exists|t: nat, k: int|
                    #![trigger s.local[c].tlb.contains((e.partition, t)), self.memories(e.partition)[k]]
                    {
                        &&& s.local[c].tlb.contains((e.partition, t))
                        &&& self.start(e.partition, t) <= k < self.memories(e.partition).len()
                        &&& holds(self.memories(e.partition)[k], e.gfn, e.mapping)
                    },
    {
        assert forall|c: CpuId, e: TlbEntry| #[trigger] self.o1_read::<C>(s, c, e) implies exists|
            t: nat,
            k: int,
        |
            #![trigger s.local[c].tlb.contains((e.partition, t)), self.memories(e.partition)[k]]
            {
                &&& s.local[c].tlb.contains((e.partition, t))
                &&& self.start(e.partition, t) <= k < self.memories(e.partition).len()
                &&& holds(self.memories(e.partition)[k], e.gfn, e.mapping)
            } by {
            let p = e.partition;
            let (t, k, ptr, gpa, tr) = choose|t: nat, k: int, ptr: u64, gpa: u64, tr: C::Tr|
                {
                    &&& #[trigger] s.local[c].tlb.contains((p, t))
                    &&& self.start(p, t) <= k < self.ept_history(p).len()
                    &&& C::root(ptr) as nat == self.ept_root(p)
                    &&& #[trigger] C::walked(self.ept_history(p)[k], ptr, gpa, tr)
                    &&& e.gfn == gpa as nat / 4096
                    &&& e.mapping == cached_mapping::<C>(tr, gpa)
                };
            let m = self.ept_history(p)[k];
            // A processor's walk finds what the format's walk does (the model's step), and the
            // memory holds what the format's walk finds (the port's walk statement).
            C::lemma_walked(m, ptr, gpa, tr);
            let (max_leaf, max_phys) = choose|max_leaf: nat, max_phys: u64|
                max_leaf <= 3 && max_phys <= MAX_PHYS && #[trigger] walk_wf::<C::F>(
                    m,
                    C::root(ptr),
                    4,
                    gpa,
                    max_leaf,
                    max_phys,
                );
            let pa = C::phys(tr, gpa);
            assert(pa >> 12u64 == pa / 0x1000) by (bit_vector);
            assert(C::root(ptr) == self.ept_rta(p));
            if p == ROOT {
                self.root.ept.lemma_walked(k, gpa, pa, max_leaf, max_phys);
            } else {
                self.child(p).space.lemma_walked(k, gpa, pa, max_leaf, max_phys);
            }
            assert(s.local[c].tlb.contains((p, t)) && self.memories(p)[k] == self.memories(p)[k]);
        }
    }

    /// What CPU `c` may translate through partition `p`'s EPT, in context `ctx`, for which its
    /// pair is `(p, t)`, is among what `o1_read` allows it, if what it caches, `tlb`, is what its
    /// cache model `C` allows since the memory at which generation `t` began (`ok`), and the
    /// context's tags stand for p's root (`current`). `pm` is physical memory, which holds the
    /// EPT's current memory, and reads the tables that hv dropped since as not present.
    pub proof fn lemma_cached<C: CacheModel<F = A::F>>(
        &self,
        s: ShootdownProtocol::State,
        c: CpuId,
        p: PartitionId,
        t: nat,
        tlb: C::State,
        dead: Set<u64>,
        caps: C::Caps,
        ctx: C::Ctx,
        max_leaf: nat,
        max_phys: u64,
        pm: PhysMem,
        gpa: u64,
        tr: C::Tr,
    )
        requires
            s.local[c].tlb.contains((p, t)),
            C::root(C::ptr(ctx)) as nat == self.ept_root(p),
            C::ptr_ok(C::ptr(ctx), caps, max_leaf, max_phys),
            max_leaf <= 3,
            0 <= self.start(p, t) < self.ept_history(p).len(),
            forall|k: int|
                self.start(p, t) <= k < self.ept_history(p).len()
                    ==> #[trigger] hv_paging::cache::walks_ok::<C::F>(
                    self.ept_history(p)[k],
                    C::root(C::ptr(ctx)),
                    max_leaf,
                    max_phys,
                ),
            C::ok(
                tlb,
                self.ept_history(p),
                self.ept_history(p).len() - 1,
                self.start(p, t),
                dead,
                caps,
                C::ptr(ctx),
            ),
            C::current(tlb, ctx),
            agrees(pm, self.ept_history(p).last()),
            C::dead_ok(pm, dead),
            C::used(pm, caps, tlb, ctx, gpa, tr),
            gpa < 0x10_0000_0000_0000,
        ensures
            self.o1_read::<C>(
                s,
                c,
                TlbEntry {
                    partition: p,
                    gfn: gpa as nat / 4096,
                    mapping: cached_mapping::<C>(tr, gpa),
                },
            ),
    {
        let h = self.ept_history(p);
        let n = h.len() - 1;
        let ptr = C::ptr(ctx);
        C::lemma_used(
            tlb,
            h,
            n,
            self.start(p, t),
            dead,
            caps,
            ctx,
            max_leaf,
            max_phys,
            pm,
            gpa,
            tr,
        );
        let k = choose|k: int|
            self.start(p, t) <= k <= n && #[trigger] C::walked(
                h[k],
                ptr,
                gpa & 0xffff_ffff_ffff,
                tr,
            );
        assert(gpa & 0xffff_ffff_ffff == gpa) by (bit_vector)
            requires
                gpa < 0x1_0000_0000_0000,
        ;
        assert(C::walked(h[k], ptr, gpa, tr));
        let e = TlbEntry {
            partition: p,
            gfn: gpa as nat / 4096,
            mapping: cached_mapping::<C>(tr, gpa),
        };
        assert(s.local[c].tlb.contains((e.partition, t)));
        assert(C::walked(self.ept_history(e.partition)[k], ptr, gpa, tr));
    }

    /// Each guest-linear mapping that CPU `c` may use in context `ctx` while it runs partition
    /// `p`, for which its pair is `(p, t)`, reaches the frame, with permissions within those, of a
    /// translation that `o1_read` allows the CPU, if what it caches, `tlb`, is what its cache model
    /// `C` allows since the memory at which generation `t` began (`ok`), and the context's tags
    /// stand for p's root (`current`).
    pub proof fn lemma_linear_cached<C: CacheModel<F = A::F>>(
        &self,
        s: ShootdownProtocol::State,
        c: CpuId,
        p: PartitionId,
        t: nat,
        tlb: C::State,
        dead: Set<u64>,
        caps: C::Caps,
        ctx: C::Ctx,
        max_leaf: nat,
        max_phys: u64,
        frame: u64,
        rights: Rights,
    )
        requires
            s.local[c].tlb.contains((p, t)),
            C::root(C::ptr(ctx)) as nat == self.ept_root(p),
            C::ptr_ok(C::ptr(ctx), caps, max_leaf, max_phys),
            max_leaf <= 3,
            0 <= self.start(p, t) < self.ept_history(p).len(),
            forall|k: int|
                self.start(p, t) <= k < self.ept_history(p).len()
                    ==> #[trigger] hv_paging::cache::walks_ok::<C::F>(
                    self.ept_history(p)[k],
                    C::root(C::ptr(ctx)),
                    max_leaf,
                    max_phys,
                ),
            C::ok(
                tlb,
                self.ept_history(p),
                self.ept_history(p).len() - 1,
                self.start(p, t),
                dead,
                caps,
                C::ptr(ctx),
            ),
            C::current(tlb, ctx),
            C::linear(tlb, ctx, frame, rights),
        ensures
            exists|e: TlbEntry|
                #![trigger self.o1_read::<C>(s, c, e)]
                {
                    &&& self.o1_read::<C>(s, c, e)
                    &&& e.partition == p
                    &&& e.mapping.frame == frame_number(frame) as nat
                    &&& rights.read ==> e.mapping.perms.read
                    &&& rights.write ==> e.mapping.perms.write
                    &&& rights.execute ==> e.mapping.perms.execute
                },
    {
        let h = self.ept_history(p);
        let n = h.len() - 1;
        let ptr = C::ptr(ctx);
        C::lemma_linear(
            tlb,
            h,
            n,
            self.start(p, t),
            dead,
            caps,
            ctx,
            max_leaf,
            max_phys,
            frame,
            rights,
        );
        let (k, gpa, tr) = choose|k: int, gpa: u64, tr: C::Tr|
            {
                &&& self.start(p, t) <= k <= n
                &&& #[trigger] C::walked(h[k], ptr, gpa, tr)
                &&& frame_number(C::phys(tr, gpa)) == frame_number(frame)
                &&& rights.read ==> C::rights(tr).read
                &&& rights.write ==> C::rights(tr).write
                &&& rights.execute ==> C::rights(tr).execute
            };
        let e = TlbEntry {
            partition: p,
            gfn: gpa as nat / 4096,
            mapping: cached_mapping::<C>(tr, gpa),
        };
        assert(s.local[c].tlb.contains((e.partition, t)));
        assert(C::walked(self.ept_history(e.partition)[k], ptr, gpa, tr));
        assert(self.o1_read::<C>(s, c, e));
    }

    /// T4 for the caches that hv's CPUs really hold, by O1: `lemma_t4`, for any reads that
    /// `o1_read` allows each CPU, as its cache model `C` reads them. What a CPU caches is within
    /// what its pairs allow it when its cache is what the model allows since its flushes
    /// (`lemma_cached`, `lemma_linear_cached`).
    pub proof fn lemma_t4_o1<C: CacheModel<F = A::F>>(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        reads: spec_fn(CpuId) -> Set<TlbEntry>,
    )
        requires
            self.refines(st),
            protocol_ok(s),
            self.agrees(s),
            forall|c: CpuId| #[trigger]
                st.cpus.contains_key(c) ==> {
                    &&& s.local.contains_key(c)
                    &&& st.cpus[c] == abs_cpu(s, self.history(), c, st.cpus[c].mode)
                    &&& s.local[c].phase == (Phase::Inside { p: st.running(c).partition })
                },
            forall|e: IotlbEntry| #[trigger] st.iotlb.contains(e) ==> st.iotlb_current(e),
            forall|c: CpuId, e: TlbEntry|
                st.cpus.contains_key(c) && #[trigger] reads(c).contains(e) ==> self.o1_read::<C>(
                    s,
                    c,
                    e,
                ),
        ensures
            inv_tlbs(st),
            forall|c: CpuId| #[trigger] st.cpus.contains_key(c) ==> reads(c) <= st.cpus[c].tlb,
    {
        self.lemma_reads::<C>(s);
        self.lemma_t4(st, s, reads);
    }
}

} // verus!
