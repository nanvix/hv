// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: the memory that hv's tables and domain give every unit, as the cache invariant needs
//! it, and how hides and reveals keep the invariant.

use super::*;
use crate::cache::{
    cache_ok, lemma_access, lemma_drain, lemma_evict, lemma_fill, lemma_global, lemma_widen,
    tables_ok,
};
use crate::context::proofs::lemma_context_entry_valid;
use crate::context::spec::{as_context, spec_context_entry};
use hv_hwspec::addr::{DmaAddr, Perms, PhysAddr, frame_number};
use hv_hwspec::bits::mask;
use hv_hwspec::iotlb::proofs::same_second_stage;
use hv_hwspec::iotlb::{
    ContextCached, SsCached, VtdCache, accesses_frame, context_may_cache, context_may_use,
    dma_may_access, iotlb_invalidate, ss_may_cache, ss_usable_for, ss_walk_from_reaches,
    ss_walk_reaches, vtd_evicts, vtd_fill,
};
use hv_hwspec::vtd::{ContextEntry, context_aw, context_did, context_entry, context_tt};
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;

verus! {

impl<B: Bus, M: TableMem, A: FrameAlloc> Iommu<B, M, A> {
    /// The context entry that the tables give every requester to unit `i`, when physical memory
    /// `pm` holds them: domain-id 1, translation type 00b, and 4-level tables at the domain's
    /// root.
    proof fn lemma_contexts(&self, pm: PhysMem, i: int) -> (ctx: ContextEntry)
        requires
            self.wf(),
            0 <= i < self.units().len(),
            agrees(pm, self.tables_contents()),
        ensures
            ctx == as_context(spec_context_entry(self.domain.spec_root(), ROOT_DID)),
            forall|s: u16| #[trigger]
                context_entry(pm, self.units()[i].spec_caps()@, self.spec_root(), s) == Some(ctx),
            context_did(ctx) == ROOT_DID,
            context_tt(ctx) == 0,
            context_aw(ctx) == AW_4_LEVEL,
            ctx.lo == self.domain.spec_root() | 1,
    {
        let unit = self.units@[i];
        assert(unit.wf());
        let caps = unit.spec_caps()@;
        let slptp = self.domain.spec_root();
        let haw = caps.haw;
        let limit = self.limit@;
        self.domain.lemma_root();
        assert(slptp & 0xfff == 0 && slptp >> haw == 0) by (bit_vector)
            requires
                slptp % 0x1000 == 0,
                slptp < limit,
                limit <= 1u64 << haw,
                haw <= 52,
        ;
        lemma_context_entry_valid(caps, slptp, ROOT_DID);
        assert forall|s: u16| #[trigger]
            context_entry(pm, caps, self.spec_root(), s) == Some(
                as_context(spec_context_entry(slptp, ROOT_DID)),
            ) by {
            self.tables.lemma_requesters(pm, caps, limit, s);
        }
        as_context(spec_context_entry(slptp, ROOT_DID))
    }

    /// When physical memory `pm` holds the tables and the domain, it holds tables like hv's for
    /// unit `i`, through which DMA reaches only frames in `allowed`, if they include the mapped
    /// ones. The unit's address widths are also what `cache::lemma_access` needs.
    pub proof fn lemma_memory(&self, pm: PhysMem, i: int, allowed: Set<nat>)
        requires
            self.wf(),
            0 <= i < self.units().len(),
            agrees(pm, self.tables_contents()),
            agrees(pm, self.domain_contents()),
            self.mapped() <= allowed,
        ensures
            tables_ok(pm, self.units()[i].spec_caps()@, self.spec_root(), allowed),
            12 <= self.units()[i].spec_caps().haw < 64,
            30 <= self.units()[i].spec_caps().mgaw,
    {
        let unit = self.units@[i];
        assert(unit.wf());
        unit.lemma_supported();
        let caps = unit.spec_caps()@;
        let rta = self.spec_root();
        let ctx = self.lemma_contexts(pm, i);
        assert forall|s1: u16, s2: u16|
            #![trigger context_entry(pm, caps, rta, s1), context_entry(pm, caps, rta, s2)]
            context_entry(pm, caps, rta, s1) is Some && context_entry(
                pm,
                caps,
                rta,
                s2,
            ) is Some implies same_second_stage(
            context_entry(pm, caps, rta, s1)->0,
            context_entry(pm, caps, rta, s2)->0,
        ) by {
            assert(context_entry(pm, caps, rta, s1) == Some(ctx));
            assert(context_entry(pm, caps, rta, s2) == Some(ctx));
        }
        assert forall|req: DmaRequest, pa: PhysAddr| #[trigger]
            accesses_frame(dma_outcome(pm, caps, rta, req), pa) implies allowed.contains(
            frame_number(pa) as nat,
        ) by {
            self.lemma_dma(pm, i, req);
            let a = req.addr;
            assert(a >> 12u64 == a / 0x1000) by (bit_vector);
        }
    }

    /// Hides and reveals keep unit `i`'s caches holding only what hv allows: when `new` is this
    /// VT-d after them, caches that did so in physical memory `pm`, which holds this VT-d's
    /// tables, do so in memory `pn`, which holds `new`'s. Every requester keeps its context
    /// entry, and the walks keep reaching the cached paging-structure entries.
    pub proof fn lemma_cache_kept(
        &self,
        new: &Self,
        i: int,
        pm: PhysMem,
        pn: PhysMem,
        cache: VtdCache,
        allowed: Set<nat>,
    )
        requires
            self.wf(),
            self.kept_by(new),
            0 <= i < self.units().len(),
            agrees(pm, self.tables_contents()),
            agrees(pm, self.domain_contents()),
            agrees(pn, new.tables_contents()),
            agrees(pn, new.domain_contents()),
            cache_ok(pm, self.units()[i].spec_caps()@, self.spec_root(), cache, allowed),
        ensures
            cache_ok(pn, new.units()[i].spec_caps()@, new.spec_root(), cache, allowed),
    {
        let caps = self.units@[i].spec_caps()@;
        let rta = self.spec_root();
        let ctx = self.lemma_contexts(pm, i);
        let same = self.lemma_contexts(pn, i);
        assert forall|c: ContextCached| #[trigger]
            cache.context.contains(c) implies context_may_cache(pn, caps, rta, c) by {
            assert(context_may_cache(pm, caps, rta, c));
            assert(context_entry(pm, caps, rta, c.source_id) == Some(ctx));
            assert(context_entry(pn, caps, rta, c.source_id) == Some(same));
        }
        assert forall|c: SsCached| #[trigger] cache.ss.contains(c) implies c.did == ROOT_DID
            && ss_may_cache(pn, caps, rta, Set::empty(), Set::empty(), c) by {
            assert(ss_may_cache(pm, caps, rta, Set::empty(), Set::empty(), c));
            let (s, x, a) = choose|s: u16, x: ContextEntry, a: DmaAddr| #[trigger]
                context_may_use(pm, caps, rta, Set::empty(), s, x)
                    && #[trigger] ss_walk_from_reaches(pm, caps, Set::empty(), x, a, c);
            assert(!Set::<ContextCached>::empty().contains(ContextCached { source_id: s, ctx: x }));
            assert(context_entry(pm, caps, rta, s) == Some(ctx));
            if !ss_walk_reaches(pm, caps, a, 4, ctx.lo, Perms::all(), c) {
                let d = choose|d: SsCached| #[trigger]
                    Set::<SsCached>::empty().contains(d) && ss_usable_for(d, c.did, a)
                        && ss_walk_reaches(
                        pm,
                        caps,
                        a,
                        (d.level - 1) as nat,
                        d.entry & mask(51, 12),
                        d.perms,
                        c,
                    );
                assert(Set::<SsCached>::empty().contains(d));
            }
            self.domain.lemma_reaches(&new.domain, pm, pn, caps, a, c);
            assert(ss_walk_from_reaches(pn, caps, Set::empty(), ctx, a, c));
            assert(context_entry(pn, caps, rta, s) == Some(same));
            assert(context_may_use(pn, caps, rta, Set::empty(), s, ctx));
        }
    }

    /// Each write of hides and reveals keeps unit `i`'s caches holding only what hv allows, if
    /// the allowed frames include those that this VT-d or `new`, this VT-d after them, maps.
    /// Change `k` of `new`'s history took the domain's tables from memory `pm` to memory `pn`:
    /// caches that held only what hv allows in `pm` do so in `pn`, which holds tables like hv's,
    /// through which DMA reaches only allowed frames.
    pub proof fn lemma_write(
        &self,
        new: &Self,
        k: int,
        i: int,
        pm: PhysMem,
        pn: PhysMem,
        cache: VtdCache,
        allowed: Set<nat>,
    )
        requires
            self.wf(),
            self.written(new),
            self.history().len() <= k < new.history().len(),
            0 <= i < self.units().len(),
            agrees(pm, self.tables_contents()),
            agrees(pm, self.before(new, k)),
            agrees(pn, self.tables_contents()),
            agrees(pn, new.history()[k]),
            self.mapped() + new.mapped() <= allowed,
            cache_ok(pm, self.units()[i].spec_caps()@, self.spec_root(), cache, allowed),
        ensures
            cache_ok(pn, self.units()[i].spec_caps()@, self.spec_root(), cache, allowed),
            tables_ok(pn, self.units()[i].spec_caps()@, self.spec_root(), allowed),
    {
        assert(self.domain.written_at(&new.domain, k));
        let (d, e) = choose|d: Domain<SecondStage, M, A>, e: Domain<SecondStage, M, A>| #[trigger]
            self.domain.write_by(&new.domain, k, d, e);
        lemma_agrees_submap(pm, self.before(new, k), d.contents());
        lemma_agrees_submap(pn, new.history()[k], e.contents());
        let before = Iommu { domain: d, stale: Ghost(Set::empty()), ..*self };
        let after = Iommu { domain: e, ..before };
        before.lemma_cache_kept(&after, i, pm, pn, cache, allowed);
        after.lemma_memory(pn, i, allowed);
    }

    /// `memory()` holds, at 4-KByte-aligned addresses, exactly the frames of the tables that the
    /// units walk, which the domain's allocator handed out. The root and context tables' frames
    /// differ from the domain's.
    pub proof fn lemma_tables(&self)
        requires
            self.wf(),
        ensures
            forall|a: u64| #[trigger]
                self.memory().contains_key(a) <==> a % 4096 == 0 && self.tables().contains(
                    (a / 4096) as nat,
                ),
            self.memory().dom() <= self.used(),
            self.tables_contents().dom().disjoint(self.domain_contents().dom()),
    {
        self.tables.lemma_frames(self.limit@);
        self.domain.lemma_frames();
        assert forall|a: u64| #[trigger]
            self.memory().contains_key(a) <==> a % 4096 == 0 && self.tables().contains(
                (a / 4096) as nat,
            ) by {
            let f = (a / 4096) as nat;
            lemma_fundamental_div_mod(a as int, 4096);
            assert(a / 4096 < 0x10_0000_0000_0000u64) by (bit_vector);
            if self.tables.contents().contains_key(a) {
                assert(self.tables.frames().contains(a));
            }
            if a % 4096 == 0 {
                assert((f * 0x1000) as u64 == a);
            }
        }
    }

    /// Physical memory `pm` that holds `memory()` holds the root and context tables, and the
    /// domain's tables.
    pub proof fn lemma_agrees(&self, pm: PhysMem)
        requires
            self.wf(),
            agrees(pm, self.memory()),
        ensures
            agrees(pm, self.tables_contents()),
            agrees(pm, self.domain_contents()),
    {
        self.lemma_tables();
        assert forall|k: u64| #[trigger] self.tables_contents().contains_key(k) implies {
            &&& self.memory().contains_key(k)
            &&& self.memory()[k] == self.tables_contents()[k]
        } by {
            assert(!self.domain_contents().contains_key(k));
        }
        assert forall|k: u64| #[trigger] self.domain_contents().contains_key(k) implies {
            &&& self.memory().contains_key(k)
            &&& self.memory()[k] == self.domain_contents()[k]
        } by {}
        lemma_agrees_submap(pm, self.memory(), self.tables_contents());
        lemma_agrees_submap(pm, self.memory(), self.domain_contents());
    }

    /// DMA that unit `i` admits through caches `cache` that hold only what hv allows reaches
    /// only the frames that the domain maps, each at itself, and those hidden since the last
    /// drain, when physical memory `pm` holds the tables.
    pub proof fn lemma_dma_reach(
        &self,
        pm: PhysMem,
        i: int,
        cache: VtdCache,
        req: DmaRequest,
        did: u64,
        pa: PhysAddr,
    )
        requires
            self.wf(),
            0 <= i < self.units().len(),
            agrees(pm, self.memory()),
            self.dma_ok(pm, i, cache),
            dma_may_access(pm, self.units()[i].spec_caps()@, self.spec_root(), cache, req, did, pa),
        ensures
            self.mapped().contains(frame_number(pa) as nat) || self.stale().contains(
                frame_number(pa) as nat,
            ),
    {
        let allowed = self.mapped() + self.stale();
        self.lemma_agrees(pm);
        self.lemma_memory(pm, i, allowed);
        lemma_access(
            pm,
            self.units()[i].spec_caps()@,
            self.spec_root(),
            cache,
            allowed,
            req,
            did,
            pa,
        );
    }

    /// This VT-d keeps itself (`kept_by`).
    pub proof fn lemma_kept_by_refl(&self)
        requires
            self.wf(),
        ensures
            self.kept_by(self),
    {
        self.domain.lemma_kept_self();
    }

    /// What `new` keeps of `mid`, which keeps this VT-d, it keeps of this VT-d.
    pub proof fn lemma_kept_by_trans(&self, mid: &Self, new: &Self)
        requires
            self.kept_by(mid),
            mid.kept_by(new),
        ensures
            self.kept_by(new),
    {
        self.domain.lemma_kept_trans(&mid.domain, &new.domain);
    }

    /// Unit `i`'s caches that hold only what hv allows in physical memory `pm` do so in memory
    /// `pn` too, if both hold the tables: writes that miss the tables keep `dma_ok`.
    pub proof fn lemma_dma_framed(&self, pm: PhysMem, pn: PhysMem, i: int, cache: VtdCache)
        requires
            self.wf(),
            0 <= i < self.units().len(),
            agrees(pm, self.memory()),
            agrees(pn, self.memory()),
            self.dma_ok(pm, i, cache),
        ensures
            self.dma_ok(pn, i, cache),
    {
        self.lemma_agrees(pm);
        self.lemma_agrees(pn);
        self.domain.lemma_kept_self();
        assert(self.kept_by(self));
        self.lemma_cache_kept(self, i, pm, pn, cache, self.mapped() + self.stale());
    }

    /// A fill keeps unit `i`'s caches holding only what hv allows, when physical memory `pm`
    /// holds the tables.
    pub proof fn lemma_dma_fill(&self, pm: PhysMem, i: int, pre: VtdCache, post: VtdCache)
        requires
            self.wf(),
            0 <= i < self.units().len(),
            agrees(pm, self.memory()),
            self.dma_ok(pm, i, pre),
            vtd_fill(pm, self.units()[i].spec_caps()@, self.spec_root(), pre, post),
        ensures
            self.dma_ok(pm, i, post),
    {
        let allowed = self.mapped() + self.stale();
        self.lemma_agrees(pm);
        self.lemma_memory(pm, i, allowed);
        lemma_fill(pm, self.units()[i].spec_caps()@, self.spec_root(), pre, post, allowed);
    }

    /// Evictions keep unit `i`'s caches holding only what hv allows.
    pub proof fn lemma_dma_evict(&self, pm: PhysMem, i: int, pre: VtdCache, post: VtdCache)
        requires
            0 <= i < self.units().len(),
            self.dma_ok(pm, i, pre),
            vtd_evicts(pre, post),
        ensures
            self.dma_ok(pm, i, post),
    {
        lemma_evict(
            pm,
            self.units()[i].spec_caps()@,
            self.spec_root(),
            pre,
            post,
            self.mapped() + self.stale(),
        );
    }

    /// Once unit `i` completes a global IOTLB invalidation, its caches hold no IOTLB or
    /// paging-structure-cache entry. They then hold only what hv allows, in physical memory `pm`,
    /// which holds the tables, if each context entry that they held before was its requester's
    /// entry in some memory that held the tables too: hv's takeover of the unit, which first has
    /// it invalidate its context-cache globally (`cache::lemma_contexts_invalidated`), so that it
    /// caches only context entries that it reads from the tables. Every memory that holds them
    /// gives each requester the same context entry (`lemma_contexts`).
    pub proof fn lemma_dma_global(&self, pm: PhysMem, i: int, pre: VtdCache, post: VtdCache)
        requires
            self.wf(),
            0 <= i < self.units().len(),
            agrees(pm, self.memory()),
            forall|c: ContextCached| #[trigger]
                pre.context.contains(c) ==> exists|pn: PhysMem|
                    agrees(pn, self.memory()) && #[trigger] context_may_cache(
                        pn,
                        self.units()[i].spec_caps()@,
                        self.spec_root(),
                        c,
                    ),
            iotlb_invalidate(self.units()[i].spec_caps()@, pre, post, IotlbInvalidation::Global),
        ensures
            self.dma_ok(pm, i, post),
    {
        let caps = self.units()[i].spec_caps()@;
        let rta = self.spec_root();
        self.lemma_agrees(pm);
        let ctx = self.lemma_contexts(pm, i);
        assert forall|c: ContextCached| #[trigger]
            pre.context.contains(c) implies context_may_cache(pm, caps, rta, c) by {
            let pn = choose|pn: PhysMem|
                agrees(pn, self.memory()) && #[trigger] context_may_cache(pn, caps, rta, c);
            self.lemma_agrees(pn);
            let other = self.lemma_contexts(pn, i);
            assert(context_entry(pn, caps, rta, c.source_id) == Some(other));
            assert(context_entry(pm, caps, rta, c.source_id) == Some(ctx));
        }
        lemma_global(pm, caps, rta, pre, post, self.mapped() + self.stale());
    }

    /// Once unit `i` completes the drain's invalidation, a domain-selective IOTLB invalidation
    /// of the root's domain, its caches hold no IOTLB entry. They then hold only what hv allows
    /// for `new`, a VT-d with the same unit capabilities and root table, whatever frames `new`
    /// maps and hides: this VT-d after the drain, whose stale frames are none, for one.
    pub proof fn lemma_dma_drain(
        &self,
        new: &Self,
        pm: PhysMem,
        i: int,
        pre: VtdCache,
        post: VtdCache,
    )
        requires
            0 <= i < self.units().len(),
            0 <= i < new.units().len(),
            self.dma_ok(pm, i, pre),
            iotlb_invalidate(
                self.units()[i].spec_caps()@,
                pre,
                post,
                IotlbInvalidation::Domain { did: ROOT_DID },
            ),
            new.units()[i].spec_caps()@ == self.units()[i].spec_caps()@,
            new.spec_root() == self.spec_root(),
        ensures
            new.dma_ok(pm, i, post),
    {
        lemma_drain(
            pm,
            self.units()[i].spec_caps()@,
            self.spec_root(),
            pre,
            post,
            self.mapped() + self.stale(),
            new.mapped() + new.stale(),
        );
    }

    /// Hides and reveals keep unit `i`'s caches holding only what hv allows: when `new` is this
    /// VT-d after them, caches that did so for this VT-d in physical memory `pm`, which holds its
    /// tables, do so for `new` in memory `pn`, which holds `new`'s, if `new` allows every frame
    /// that this VT-d allows. A hide moves its frame from the mapped frames to the stale ones,
    /// and a reveal maps its frame again.
    pub proof fn lemma_dma_kept(
        &self,
        new: &Self,
        i: int,
        pm: PhysMem,
        pn: PhysMem,
        cache: VtdCache,
    )
        requires
            self.wf(),
            new.wf(),
            self.kept_by(new),
            0 <= i < self.units().len(),
            agrees(pm, self.memory()),
            agrees(pn, new.memory()),
            self.dma_ok(pm, i, cache),
            self.mapped() + self.stale() <= new.mapped() + new.stale(),
        ensures
            new.dma_ok(pn, i, cache),
    {
        let allowed = self.mapped() + self.stale();
        self.lemma_agrees(pm);
        new.lemma_agrees(pn);
        self.lemma_cache_kept(new, i, pm, pn, cache, allowed);
        lemma_widen(
            pn,
            new.units()[i].spec_caps()@,
            new.spec_root(),
            cache,
            allowed,
            new.mapped() + new.stale(),
        );
    }

    /// Calls that keep unit `i`'s capabilities and the root table, and allow every frame that
    /// this VT-d allows, such as `next_fault`, keep the unit's caches holding only what hv
    /// allows: `dma_ok` reads nothing else, and physical memory `pm` is the same.
    pub proof fn lemma_dma_same(&self, new: &Self, i: int, pm: PhysMem, cache: VtdCache)
        requires
            0 <= i < self.units().len(),
            0 <= i < new.units().len(),
            new.units()[i].spec_caps()@ == self.units()[i].spec_caps()@,
            new.spec_root() == self.spec_root(),
            self.dma_ok(pm, i, cache),
            self.mapped() + self.stale() <= new.mapped() + new.stale(),
        ensures
            new.dma_ok(pm, i, cache),
    {
        lemma_widen(
            pm,
            self.units()[i].spec_caps()@,
            self.spec_root(),
            cache,
            self.mapped() + self.stale(),
            new.mapped() + new.stale(),
        );
    }
}

/// Physical memory that holds the frames of `big` with their entries holds those of `small`,
/// which `big` holds.
pub(crate) proof fn lemma_agrees_submap(
    pm: PhysMem,
    big: Map<u64, Seq<u64>>,
    small: Map<u64, Seq<u64>>,
)
    requires
        agrees(pm, big),
        small.submap_of(big),
    ensures
        agrees(pm, small),
{
    assert forall|t: u64, i: u64|
        #![trigger small[t][i as int]]
        small.contains_key(t) && i < 512 implies pm(t | (i << 3)) == small[t][i as int] by {
        assert(big[t][i as int] == small[t][i as int]);
    }
}

/// Units like `old`'s stay like them (`like_units`) when unit `i` gives way to `unit`, with its
/// capabilities and root table pointer: what a fault read, or a drain that times out, leaves.
pub proof fn lemma_like_update<B: Bus, M: TableMem>(
    old: Seq<Unit<B, M>>,
    prev: Seq<Unit<B, M>>,
    i: int,
    unit: Unit<B, M>,
)
    requires
        like_units(old, prev),
        0 <= i < prev.len(),
        unit.spec_caps() == prev[i].spec_caps(),
        unit.hw().rta == prev[i].hw().rta,
    ensures
        like_units(old, prev.update(i, unit)),
{
    let new = prev.update(i, unit);
    assert forall|j: int| 0 <= j < old.len() implies {
        &&& #[trigger] new[j].spec_caps() == old[j].spec_caps()
        &&& new[j].hw().rta == old[j].hw().rta
    } by {
        assert(prev[j].spec_caps() == old[j].spec_caps());
    }
}

/// Units whose first `i` drained `old`'s (`drained`), and whose others are `old`'s, are like
/// them (`like_units`).
pub proof fn lemma_like_drained<B: Bus, M: TableMem>(
    old: Seq<Unit<B, M>>,
    units: Seq<Unit<B, M>>,
    i: int,
)
    requires
        units.len() == old.len(),
        0 <= i <= units.len(),
        forall|j: int| 0 <= j < i ==> drained(old[j], #[trigger] units[j]),
        forall|j: int| i <= j < units.len() ==> #[trigger] units[j] == old[j],
    ensures
        like_units(old, units),
{
    assert forall|j: int| 0 <= j < old.len() implies {
        &&& #[trigger] units[j].spec_caps() == old[j].spec_caps()
        &&& units[j].hw().rta == old[j].hw().rta
    } by {
        if j < i {
            assert(drained(old[j], units[j]));
        } else {
            assert(units[j] == old[j]);
        }
    }
}

} // verus!
