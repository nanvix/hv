// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv's CPUs really cache of the partitions' EPTs, for T4 (O1 and O2). hv-paging's model of
//! a processor's cache (`hv_paging::ept::cache`) puts whatever a CPU may translate with what it
//! caches of an EPT within the translations of the EPT's memories since its flush (`tlb_ok`,
//! `lemma_translate`). The pair `(p, t)` that the shootdown protocol gives a CPU for partition `p`
//! stands for a flush at generation `t` or later (O2). So for a CPU whose cache `tlb_ok` describes
//! from the memory at which generation `t` began, `start(p, t)`, what it may use is among the
//! translations that `o1_read` allows it (`lemma_cached`, `lemma_combined`). Those are within what
//! the EPT's memories hold from `start(p, t)` on (`lemma_reads`), which is the reads hypothesis of
//! `lemma_t4` for any reads that `o1_read` allows.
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
use hv_paging::table::proofs::lemma_walk_leaf;
use hv_paging::table::spec::{agrees, walk, walk_wf};
use hv_shootdown::protocol::{Local, Phase, ShootdownProtocol};
use hv_shootdown::refinement::{abs_cpu, holds, protocol_ok};
use hv_spec::invariant::inv_tlbs;
use hv_spec::prim::*;
use hv_spec::state::{IotlbEntry, State, TlbEntry};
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

/// What translation `t`, which a processor caches for guest-physical address `gpa`, maps `gpa`'s
/// guest frame to: the frame that holds `gpa`'s address in `t`'s page, with `t`'s permissions.
pub open spec fn cached_mapping(t: EptTranslation, gpa: u64) -> Mapping {
    Mapping {
        frame: frame_number(ept_phys_addr(t, gpa)) as nat,
        perms: Perms { read: t.perms.read, write: t.perms.write, execute: t.perms.execute },
    }
}

/// Whether a processor that walks memory `m` from the root that `eptp` locates translates `gpa`,
/// a guest-physical address below 2^52 as they architecturally are, to `t`: hv-paging's
/// `translated`, by a walk that reads only entries that a 4-level EPT with pages up to 1 GiB, below
/// 2^52, can hold.
pub open spec fn walked(m: Map<u64, Seq<u64>>, eptp: u64, gpa: u64, t: EptTranslation) -> bool {
    &&& gpa < 0x10_0000_0000_0000
    &&& translated(m, eptp, gpa, t)
    &&& exists|max_leaf: nat, max_phys: u64|
        max_leaf <= 3 && max_phys <= MAX_PHYS && #[trigger] walk_wf::<Ept>(
            m,
            eptrta(eptp),
            4,
            gpa,
            max_leaf,
            max_phys,
        )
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
    /// state `s` gives it: for a pair `(p, t)`, `e` is a translation that a walk of a memory of
    /// p's EPT, from the one at which generation `t` began, finds from p's root.
    pub open(super) spec fn o1_read(
        &self,
        s: ShootdownProtocol::State,
        c: CpuId,
        e: TlbEntry,
    ) -> bool {
        exists|t: nat, k: int, eptp: u64, gpa: u64, tr: EptTranslation|
            {
                &&& #[trigger] s.local[c].tlb.contains((e.partition, t))
                &&& self.start(e.partition, t) <= k < self.ept_history(e.partition).len()
                &&& eptrta(eptp) as nat == self.ept_root(e.partition)
                &&& #[trigger] walked(self.ept_history(e.partition)[k], eptp, gpa, tr)
                &&& e.gfn == gpa as nat / 4096
                &&& e.mapping == cached_mapping(tr, gpa)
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
    /// What `o1_read` allows a CPU is what `lemma_t4` needs of its reads: each translation is one
    /// that a memory of its partition's EPT holds, from the memory at which the generation of the
    /// CPU's pair began on. EPT's `lemma_translated_walk` takes what a processor translates to
    /// what the format's walk finds, and the ports' `lemma_walked` takes that to the memory's.
    pub proof fn lemma_reads(&self, s: ShootdownProtocol::State)
        ensures
            forall|c: CpuId, e: TlbEntry| #[trigger]
                self.o1_read(s, c, e) ==> exists|t: nat, k: int|
                    #![trigger s.local[c].tlb.contains((e.partition, t)), self.memories(e.partition)[k]]
                    {
                        &&& s.local[c].tlb.contains((e.partition, t))
                        &&& self.start(e.partition, t) <= k < self.memories(e.partition).len()
                        &&& holds(self.memories(e.partition)[k], e.gfn, e.mapping)
                    },
    {
        assert forall|c: CpuId, e: TlbEntry| #[trigger] self.o1_read(s, c, e) implies exists|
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
            let (t, k, eptp, gpa, tr) = choose|
                t: nat,
                k: int,
                eptp: u64,
                gpa: u64,
                tr: EptTranslation,
            |
                {
                    &&& #[trigger] s.local[c].tlb.contains((p, t))
                    &&& self.start(p, t) <= k < self.ept_history(p).len()
                    &&& eptrta(eptp) as nat == self.ept_root(p)
                    &&& #[trigger] walked(self.ept_history(p)[k], eptp, gpa, tr)
                    &&& e.gfn == gpa as nat / 4096
                    &&& e.mapping == cached_mapping(tr, gpa)
                };
            let m = self.ept_history(p)[k];
            let (max_leaf, max_phys) = choose|max_leaf: nat, max_phys: u64|
                max_leaf <= 3 && max_phys <= MAX_PHYS && #[trigger] walk_wf::<Ept>(
                    m,
                    eptrta(eptp),
                    4,
                    gpa,
                    max_leaf,
                    max_phys,
                );
            // A processor's walk finds what the format's walk does (EPT's step), and the memory
            // holds what the format's walk finds (the port's walk statement).
            lemma_translated_walk(m, eptp, gpa, tr, max_leaf, max_phys);
            let pa = ept_phys_addr(tr, gpa);
            assert(pa >> 12u64 == pa / 0x1000) by (bit_vector);
            if p == ROOT {
                self.root.ept.lemma_walked(k, gpa, pa, max_leaf, max_phys);
            } else {
                self.child(p).space.lemma_walked(k, gpa, pa, max_leaf, max_phys);
            }
            assert(s.local[c].tlb.contains((p, t)) && self.memories(p)[k] == self.memories(p)[k]);
        }
    }

    /// What CPU `c` may translate through partition `p`'s EPT, for which its pair is `(p, t)`, is
    /// among what `o1_read` allows it, if what it caches, `tlb`, is what hv-paging's model allows
    /// since the memory at which generation `t` began (`tlb_ok`). `pm` is physical memory, which
    /// holds the EPT's current memory, and reads the tables that hv dropped since as not present.
    pub proof fn lemma_cached(
        &self,
        s: ShootdownProtocol::State,
        c: CpuId,
        p: PartitionId,
        t: nat,
        tlb: TlbState,
        dead: Set<u64>,
        caps: EptCaps,
        eptp: u64,
        max_leaf: nat,
        max_phys: u64,
        pm: PhysMem,
        gpa: u64,
        tr: EptTranslation,
    )
        requires
            s.local[c].tlb.contains((p, t)),
            eptrta(eptp) as nat == self.ept_root(p),
            eptp_ok(eptp, caps, max_leaf, max_phys),
            max_leaf <= 3,
            0 <= self.start(p, t) < self.ept_history(p).len(),
            forall|k: int|
                self.start(p, t) <= k < self.ept_history(p).len() ==> #[trigger] walks_ok(
                    self.ept_history(p)[k],
                    eptp,
                    max_leaf,
                    max_phys,
                ),
            tlb_ok(
                tlb,
                self.ept_history(p),
                self.ept_history(p).len() - 1,
                self.start(p, t),
                dead,
                caps,
                eptp,
            ),
            agrees(pm, self.ept_history(p).last()),
            dead_ok(pm, dead),
            ept_may_translate(pm, caps, tlb.guest_phys, eptp, gpa, EptResult::Translated(tr)),
            gpa < 0x10_0000_0000_0000,
        ensures
            self.o1_read(
                s,
                c,
                TlbEntry { partition: p, gfn: gpa as nat / 4096, mapping: cached_mapping(tr, gpa) },
            ),
    {
        let h = self.ept_history(p);
        let n = h.len() - 1;
        lemma_translate(
            tlb,
            h,
            n,
            self.start(p, t),
            dead,
            caps,
            eptp,
            max_leaf,
            max_phys,
            pm,
            gpa,
            tr,
        );
        let k = choose|k: int|
            self.start(p, t) <= k <= n && #[trigger] translated(h[k], eptp, gpa, tr);
        lemma_bound(caps.maxphyaddr, max_phys);
        assert(walks_ok(h[k], eptp, max_leaf, max_phys));
        assert(walk_wf::<Ept>(h[k], eptrta(eptp), 4, gpa, max_leaf, max_phys));
        assert(walked(h[k], eptp, gpa, tr));
        let e = TlbEntry { partition: p, gfn: gpa as nat / 4096, mapping: cached_mapping(tr, gpa) };
        assert(s.local[c].tlb.contains((e.partition, t)));
        assert(walked(self.ept_history(e.partition)[k], eptp, gpa, tr));
    }

    /// Each combined mapping that CPU `c` caches with partition `p`'s EPT, for which its pair is
    /// `(p, t)`, reaches the frame, with permissions within those, of a translation that
    /// `o1_read` allows the CPU, if what it caches, `tlb`, is what hv-paging's model allows since
    /// the memory at which generation `t` began (`tlb_ok`).
    pub proof fn lemma_combined(
        &self,
        s: ShootdownProtocol::State,
        c: CpuId,
        p: PartitionId,
        t: nat,
        tlb: TlbState,
        dead: Set<u64>,
        caps: EptCaps,
        eptp: u64,
        max_leaf: nat,
        max_phys: u64,
        cc: CombinedCached,
    )
        requires
            s.local[c].tlb.contains((p, t)),
            eptrta(eptp) as nat == self.ept_root(p),
            eptp_ok(eptp, caps, max_leaf, max_phys),
            max_leaf <= 3,
            0 <= self.start(p, t) < self.ept_history(p).len(),
            forall|k: int|
                self.start(p, t) <= k < self.ept_history(p).len() ==> #[trigger] walks_ok(
                    self.ept_history(p)[k],
                    eptp,
                    max_leaf,
                    max_phys,
                ),
            tlb_ok(
                tlb,
                self.ept_history(p),
                self.ept_history(p).len() - 1,
                self.start(p, t),
                dead,
                caps,
                eptp,
            ),
            tlb.combined.contains(cc),
            cc.eptrta == eptrta(eptp),
        ensures
            exists|e: TlbEntry|
                #![trigger self.o1_read(s, c, e)]
                {
                    &&& self.o1_read(s, c, e)
                    &&& e.partition == p
                    &&& e.mapping.frame == frame_number(cc.frame) as nat
                    &&& cc.perms.read ==> e.mapping.perms.read
                    &&& cc.perms.write ==> e.mapping.perms.write
                    &&& cc.perms.execute ==> e.mapping.perms.execute
                },
    {
        let h = self.ept_history(p);
        let n = h.len() - 1;
        let (k, x, tr) = choose|k: int, x: u64, tr: EptTranslation|
            self.start(p, t) <= k <= n && #[trigger] translated(h[k], eptp, x, tr) && frame_number(
                cc.frame,
            ) == frame_number(ept_phys_addr(tr, x)) && cc.perms.within(tr.perms);
        lemma_bound(caps.maxphyaddr, max_phys);
        assert(walks_ok(h[k], eptp, max_leaf, max_phys));
        assert(walk_wf::<Ept>(h[k], eptrta(eptp), 4, x, max_leaf, max_phys));
        // The model may justify the mapping by any address whose walk translates it: its low 48
        // bits, which are all that a 4-level walk reads, translate it too, to the same frame.
        let gpa = x & 0xffff_ffff_ffff;
        lemma_low(h[k], eptp, x, tr, max_leaf, max_phys);
        assert(walked(h[k], eptp, gpa, tr));
        let e = TlbEntry { partition: p, gfn: gpa as nat / 4096, mapping: cached_mapping(tr, gpa) };
        assert(s.local[c].tlb.contains((e.partition, t)));
        assert(walked(self.ept_history(e.partition)[k], eptp, gpa, tr));
        assert(self.o1_read(s, c, e));
    }

    /// T4 for the caches that hv's CPUs really hold, by O1: `lemma_t4`, for any reads that
    /// `o1_read` allows each CPU. What a CPU caches is within what its pairs allow it when its cache
    /// is what hv-paging's model allows since its flushes (`lemma_cached`, `lemma_combined`).
    pub proof fn lemma_t4_o1(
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
                st.cpus.contains_key(c) && #[trigger] reads(c).contains(e) ==> self.o1_read(
                    s,
                    c,
                    e,
                ),
        ensures
            inv_tlbs(st),
            forall|c: CpuId| #[trigger] st.cpus.contains_key(c) ==> reads(c) <= st.cpus[c].tlb,
    {
        self.lemma_reads(s);
        self.lemma_t4(st, s, reads);
    }
}

/// The bound below which hardware's walks find frames, 2^MAXPHYADDR, is at most 2^52.
proof fn lemma_bound(maxphyaddr: u64, max_phys: u64)
    requires
        maxphyaddr <= 52,
        max_phys <= 1u64 << maxphyaddr,
    ensures
        max_phys <= MAX_PHYS,
{
    assert(1u64 << maxphyaddr <= 0x10_0000_0000_0000u64) by (bit_vector)
        requires
            maxphyaddr <= 52,
    ;
}

/// The walks of `va` and of its low 48 bits, from `table` at `level`, read the same entries.
proof fn lemma_walk_low(
    m: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    va: u64,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        level <= 4,
    ensures
        walk::<Ept>(m, table, level, va & 0xffff_ffff_ffff) == walk::<Ept>(m, table, level, va),
        walk_wf::<Ept>(m, table, level, va & 0xffff_ffff_ffff, max_leaf, max_phys) == walk_wf::<
            Ept,
        >(m, table, level, va, max_leaf, max_phys),
    decreases level,
{
    if level > 0 {
        let x = va & 0xffff_ffff_ffff;
        assert((x >> 12u64) & 0x1ff == (va >> 12u64) & 0x1ff && (x >> 21u64) & 0x1ff == (va
            >> 21u64) & 0x1ff && (x >> 30u64) & 0x1ff == (va >> 30u64) & 0x1ff && (x >> 39u64)
            & 0x1ff == (va >> 39u64) & 0x1ff) by (bit_vector)
            requires
                x == va & 0xffff_ffff_ffff,
        ;
        assert(table_index(x, level) == table_index(va, level));
        let i = table_index(va, level) as int;
        if let Entry::Table { addr } = Ept::interp(m[table][i], level) {
            lemma_walk_low(m, addr, (level - 1) as nat, va, max_leaf, max_phys);
        }
    }
}

/// A translation that a walk of `va` finds, a walk of its low 48 bits finds too, below 2^52 and
/// with the same frame: a 4-level walk reads only those bits, and the offset in a page of up to
/// 1 GiB is among them.
proof fn lemma_low(
    m: Map<u64, Seq<u64>>,
    eptp: u64,
    va: u64,
    t: EptTranslation,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        translated(m, eptp, va, t),
        walk_wf::<Ept>(m, eptrta(eptp), 4, va, max_leaf, max_phys),
        max_leaf <= 3,
        max_phys <= MAX_PHYS,
    ensures
        ({
            let x = va & 0xffff_ffff_ffff;
            &&& x < 0x10_0000_0000_0000
            &&& translated(m, eptp, x, t)
            &&& walk_wf::<Ept>(m, eptrta(eptp), 4, x, max_leaf, max_phys)
            &&& frame_number(ept_phys_addr(t, x)) == frame_number(ept_phys_addr(t, va))
        }),
{
    let x = va & 0xffff_ffff_ffff;
    let root = eptrta(eptp);
    lemma_walk_low(m, root, 4, va, max_leaf, max_phys);
    assert(mask(51, 48) == (u64::MAX >> 12u64) & (u64::MAX << 48u64));
    assert(x < 0x10_0000_0000_0000 && x & ((u64::MAX >> 12u64) & (u64::MAX << 48u64)) == 0)
        by (bit_vector)
        requires
            x == va & 0xffff_ffff_ffff,
    ;
    let leaf = walk::<Ept>(m, root, 4, va)->0;
    lemma_walk_leaf::<Ept>(m, root, 4, va, max_leaf, max_phys);
    lemma_translation(leaf);
    if leaf.level == 1 {
        assert(mask(11, 0) == (u64::MAX >> 52u64) & (u64::MAX << 0u64));
        assert(x & ((u64::MAX >> 52u64) & (u64::MAX << 0u64)) == va & ((u64::MAX >> 52u64) & (
        u64::MAX << 0u64))) by (bit_vector)
            requires
                x == va & 0xffff_ffff_ffff,
        ;
    } else if leaf.level == 2 {
        assert(mask(20, 0) == (u64::MAX >> 43u64) & (u64::MAX << 0u64));
        assert(x & ((u64::MAX >> 43u64) & (u64::MAX << 0u64)) == va & ((u64::MAX >> 43u64) & (
        u64::MAX << 0u64))) by (bit_vector)
            requires
                x == va & 0xffff_ffff_ffff,
        ;
    } else {
        assert(mask(29, 0) == (u64::MAX >> 34u64) & (u64::MAX << 0u64));
        assert(x & ((u64::MAX >> 34u64) & (u64::MAX << 0u64)) == va & ((u64::MAX >> 34u64) & (
        u64::MAX << 0u64))) by (bit_vector)
            requires
                x == va & 0xffff_ffff_ffff,
        ;
    }
}

} // verus!
