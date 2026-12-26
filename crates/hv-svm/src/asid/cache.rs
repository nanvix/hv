// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! SVM's instance of T4's cache model (`hv_paging::cache::CacheModel`): a CPU's ASIDs and what its
//! processor caches (`Caches`), where N_CR3 names the root, and what the processor holds under a
//! root is what it caches under the ASIDs that stand for it (`Caches::under`), with the facts that
//! hv-paging's NPT cache proves of what's under one root (`hv_paging::npt::cache`).
//!
//! A cache is tagged with roots `tags` when nothing stands for any other root and the pool's
//! invariant holds, which a flush and hv's entry into a guest need. A context's ASID stands for its
//! N_CR3 (`current`) from hv's entry into the guest, the take of the CPU's flush request, `assign`,
//! and VMRUN (`Caches::enters`), and the processor's fills and evictions keep it standing, up to
//! the guest's exit. hv's flush of a root retires the ASIDs that stand for it, flushes everything,
//! or requests that (`Caches::flushes`), and every other step of the pool only shrinks what stands
//! for each root (`evicts`). What the processor may use and write is what hv-hwspec's
//! `npt_may_translate`, guest-linear mappings, and `svm_may_access`'s writes give it with the
//! context's ASID, and its own walks may set the accessed and dirty bits of the entries that they
//! read (`npt_walk_may_write`), which hv's entries already set.

use vstd::prelude::*;

use hv_hwspec::addr::{AccessKind, PhysMem, frame_number};
use hv_hwspec::svm::npt::{NptCaps, NptResult, NptTranslation, npt_phys_addr, npt_reach};
use hv_hwspec::svm::tlb::{
    LinearCached, NestedCached, SvmTlbContext, npt_may_translate, npt_walk_may_write,
    svm_may_access, svm_tlb_evicts, svm_tlb_fill,
};
use hv_paging::cache::{CacheModel, walks_ok};
use hv_paging::format::MAX_PHYS;
use hv_paging::nested::Rights;
use hv_paging::npt::Npt;
use hv_paging::npt::cache as npt;
use hv_paging::table::spec::walk_wf;

use super::proofs::{self, Caches, none};

verus! {

/// SVM's processor, with its CPU's ASID pool, whose cache hv-hwspec's model describes.
pub struct NptCache;

impl CacheModel for NptCache {
    type F = Npt;

    type State = Caches;

    type Ctx = SvmTlbContext;

    type Caps = NptCaps;

    open spec fn root(ptr: u64) -> u64 {
        npt::ncr3_root(ptr)
    }

    open spec fn ptr(ctx: SvmTlbContext) -> u64 {
        ctx.ncr3
    }

    open spec fn ptr_ok(ptr: u64, caps: NptCaps, max_leaf: nat, max_phys: u64) -> bool {
        npt::ncr3_ok(caps, max_leaf, max_phys)
    }

    open spec fn dead_ok(pm: PhysMem, dead: Set<u64>) -> bool {
        npt::dead_ok(pm, dead)
    }

    open spec fn ok(
        s: Caches,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: NptCaps,
        ptr: u64,
    ) -> bool {
        npt::tlb_ok(s.under(npt::ncr3_root(ptr)), h, n, fi, dead, caps, ptr)
    }

    /// The pool's invariant holds, and nothing stands for a root that `tags` doesn't allow.
    open spec fn tagged(s: Caches, tags: spec_fn(u64) -> bool) -> bool {
        &&& s.inv()
        &&& forall|r: u64| !tags(r) ==> #[trigger] s.under(r) == none()
    }

    open spec fn within(s2: Caches, s: Caches, root: u64) -> bool {
        svm_tlb_evicts(s.under(root), s2.under(root))
    }

    /// A fill changes what the processor caches alone.
    open spec fn fill(
        pm: PhysMem,
        caps: NptCaps,
        ctx: SvmTlbContext,
        s: Caches,
        s2: Caches,
    ) -> bool {
        &&& svm_tlb_fill(pm, caps, ctx, s.tlb, s2.tlb)
        &&& s2.pool == s.pool && s2.flushed == s.flushed && s2.requested == s.requested
    }

    /// What stands for each root only shrinks, through the processor's evictions and the pool's
    /// steps alike, which keep the pool's invariant.
    open spec fn evicts(s: Caches, s2: Caches) -> bool {
        &&& s.shrinks(s2)
        &&& s.inv() ==> s2.inv()
    }

    open spec fn flushes(s: Caches, s2: Caches, ptr: u64) -> bool {
        s.flushes(s2, npt::ncr3_root(ptr))
    }

    proof fn lemma_ok_within(
        s: Caches,
        s2: Caches,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: NptCaps,
        ptr: u64,
    ) {
        let root = npt::ncr3_root(ptr);
        npt::lemma_evict(s.under(root), s2.under(root), h, n, fi, dead, caps, ptr);
    }

    proof fn lemma_ok_clean(
        s: Caches,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: NptCaps,
        ptr: u64,
    ) {
        assert(s.under(npt::ncr3_root(ptr)) == none());
    }

    proof fn lemma_ok_prefix(
        s: Caches,
        h: Seq<Map<u64, Seq<u64>>>,
        h2: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: NptCaps,
        ptr: u64,
    ) {
        npt::lemma_prefix(s.under(npt::ncr3_root(ptr)), h, h2, n, fi, dead, caps, ptr);
    }

    proof fn lemma_tagged_more(s: Caches, tags: spec_fn(u64) -> bool, tags2: spec_fn(u64) -> bool) {
        assert forall|r: u64| !tags2(r) implies #[trigger] s.under(r) == none() by {
            assert(!tags(r));
        }
    }

    proof fn lemma_tagged_and(s: Caches, tags: spec_fn(u64) -> bool, tags2: spec_fn(u64) -> bool) {
        assert forall|r: u64| !(tags(r) && tags2(r)) implies #[trigger] s.under(r) == none() by {
            if tags(r) {
                assert(!tags2(r));
            }
        }
    }

    proof fn lemma_dead_ok(pm: PhysMem, dead: Set<u64>) {
        npt::lemma_dead_ok_each(pm, dead);
    }

    proof fn lemma_evict(s: Caches, s2: Caches) {
        lemma_shrinks_tagged(s, s2);
    }

    proof fn lemma_evicts_refl(s: Caches) {
        assert forall|root: u64| svm_tlb_evicts(s.under(root), #[trigger] s.under(root)) by {
            assert(s.under(root).nested.subset_of(s.under(root).nested));
            assert(s.under(root).linear.subset_of(s.under(root).linear));
        }
    }

    proof fn lemma_flush(s: Caches, s2: Caches, ptr: u64, tags: spec_fn(u64) -> bool) {
        let root = npt::ncr3_root(ptr);
        proofs::lemma_flushes(s, s2, root);
        lemma_shrinks_tagged(s, s2);
        assert(s2.under(root) == none());
    }

    proof fn lemma_fill_within(
        pm: PhysMem,
        caps: NptCaps,
        ctx: SvmTlbContext,
        s: Caches,
        s2: Caches,
        r: u64,
    ) {
        proofs::lemma_fill(s, s2, pm, caps, ctx, ctx.ncr3);
        assert(s2.under(r) == s.under(r));
        assert(s2.under(r).nested.subset_of(s.under(r).nested));
        assert(s2.under(r).linear.subset_of(s.under(r).linear));
    }

    proof fn lemma_fill_tagged(
        pm: PhysMem,
        caps: NptCaps,
        ctx: SvmTlbContext,
        s: Caches,
        s2: Caches,
        tags: spec_fn(u64) -> bool,
    ) {
        proofs::lemma_fill(s, s2, pm, caps, ctx, ctx.ncr3);
        assert forall|r: u64| !tags(r) implies #[trigger] s2.under(r) == none() by {
            assert(r != ctx.ncr3);
            assert(s2.under(r) == s.under(r));
        }
    }

    proof fn lemma_fill(
        pm: PhysMem,
        caps: NptCaps,
        ctx: SvmTlbContext,
        s: Caches,
        s2: Caches,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        ptr: u64,
        max_leaf: nat,
        max_phys: u64,
    ) {
        let root = npt::ncr3_root(ptr);
        proofs::lemma_fill(s, s2, pm, caps, ctx, ctx.ncr3);
        assert(Self::root(ptr) == root);
        if ctx.ncr3 == ptr {
            npt::lemma_fill(
                s.under(root),
                s2.under(root),
                ctx,
                h,
                n,
                fi,
                dead,
                caps,
                max_leaf,
                max_phys,
                pm,
            );
        } else {
            assert(s2.under(root) == s.under(root));
        }
    }

    proof fn lemma_steps(
        st: Caches,
        h: Seq<Map<u64, Seq<u64>>>,
        s0: int,
        n: int,
        n2: int,
        fi: int,
        dead: Set<u64>,
        dead2: Set<u64>,
        caps: NptCaps,
        ptr: u64,
        max_leaf: nat,
        max_phys: u64,
        pms: spec_fn(int) -> PhysMem,
    ) {
        npt::lemma_steps(
            st.under(npt::ncr3_root(ptr)),
            h,
            s0,
            n,
            n2,
            fi,
            dead,
            dead2,
            caps,
            ptr,
            max_leaf,
            max_phys,
            pms,
        );
    }

    proof fn lemma_release(
        s: Caches,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        t: u64,
        caps: NptCaps,
        ptr: u64,
        max_leaf: nat,
        max_phys: u64,
    ) {
        let root = npt::ncr3_root(ptr);
        assert(Self::root(ptr) == root);
        npt::lemma_release(s.under(root), h, n, fi, dead, t, caps, ptr, max_leaf, max_phys);
    }

    proof fn lemma_dropped(
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        root: u64,
        max_leaf: nat,
        max_phys: u64,
        pm: PhysMem,
        gpa: u64,
        t: u64,
    ) {
        npt::lemma_dropped(h, n, root, max_leaf, max_phys, pm, gpa, t);
    }

    proof fn lemma_mem_kept(
        pm: PhysMem,
        pm2: PhysMem,
        mem: Map<u64, Seq<u64>>,
        dead: Set<u64>,
        written: spec_fn(u64) -> bool,
    ) {
        npt::lemma_mem_kept(pm, pm2, mem, dead, written);
    }

    type Tr = NptTranslation;

    open spec fn phys(tr: NptTranslation, gpa: u64) -> u64 {
        npt_phys_addr(tr, gpa)
    }

    open spec fn rights(tr: NptTranslation) -> Rights {
        Rights { read: tr.perms.read, write: tr.perms.write, execute: tr.perms.execute }
    }

    /// The pool's invariant holds, and the context's ASID stands for its N_CR3, which names the
    /// root exactly.
    open spec fn current(s: Caches, ctx: SvmTlbContext) -> bool {
        &&& s.inv()
        &&& s.stands(ctx.asid, ctx.ncr3)
        &&& ctx.ncr3 == npt::ncr3_root(ctx.ncr3)
    }

    /// The processor's evictions change what it caches alone.
    open spec fn drops(s: Caches, s2: Caches) -> bool {
        &&& svm_tlb_evicts(s.tlb, s2.tlb)
        &&& s2.pool == s.pool && s2.flushed == s.flushed && s2.requested == s.requested
    }

    open spec fn enters(s: Caches, s2: Caches, ctx: SvmTlbContext) -> bool {
        &&& s.enters(s2, ctx.asid, ctx.ncr3)
        &&& ctx.ncr3 == npt::ncr3_root(ctx.ncr3)
    }

    open spec fn walked(mem: Map<u64, Seq<u64>>, ptr: u64, gpa: u64, tr: NptTranslation) -> bool {
        npt::walked(mem, ptr, gpa, tr)
    }

    open spec fn used(
        pm: PhysMem,
        caps: NptCaps,
        s: Caches,
        ctx: SvmTlbContext,
        gpa: u64,
        tr: NptTranslation,
    ) -> bool {
        npt_may_translate(pm, caps, s.tlb.nested, ctx, gpa, NptResult::Translated(tr))
    }

    /// SVM's guest-linear mappings, usable with the context's ASID.
    open spec fn linear(s: Caches, ctx: SvmTlbContext, frame: u64, rights: Rights) -> bool {
        exists|c: LinearCached| #[trigger]
            s.tlb.linear.contains(c) && c.asid == ctx.asid && c.frame == frame && rights == (
            Rights { read: c.perms.read, write: c.perms.write, execute: c.perms.execute })
    }

    open spec fn may_write(
        pm: PhysMem,
        caps: NptCaps,
        s: Caches,
        ctx: SvmTlbContext,
        a: u64,
    ) -> bool {
        svm_may_access(pm, caps, s.tlb, ctx, a, AccessKind::Write)
    }

    open spec fn walk_write(
        pm: PhysMem,
        caps: NptCaps,
        s: Caches,
        ctx: SvmTlbContext,
        a: u64,
        v: u64,
    ) -> bool {
        npt_walk_may_write(pm, caps, s.tlb.nested, ctx, a, v)
    }

    /// A write for the guest, through what `svm_may_access` lets it write, or the processor's walks'
    /// update of the accessed and dirty bits of an entry that they read (`npt_walk_may_write`):
    /// hv-hwspec's SVM model, word by word.
    open spec fn writes(
        pre: PhysMem,
        post: PhysMem,
        caps: NptCaps,
        s: Caches,
        ctx: SvmTlbContext,
    ) -> bool {
        forall|a: u64| #[trigger]
            post(a) != pre(a) ==> svm_may_access(pre, caps, s.tlb, ctx, a, AccessKind::Write)
                || npt_walk_may_write(pre, caps, s.tlb.nested, ctx, a, post(a))
    }

    proof fn lemma_writes(
        pre: PhysMem,
        post: PhysMem,
        caps: NptCaps,
        s: Caches,
        ctx: SvmTlbContext,
        a: u64,
    ) {
    }

    proof fn lemma_walked(mem: Map<u64, Seq<u64>>, ptr: u64, gpa: u64, tr: NptTranslation) {
        let (max_leaf, max_phys) = choose|max_leaf: nat, max_phys: u64|
            max_leaf <= 3 && max_phys <= MAX_PHYS && #[trigger] walk_wf::<Npt>(
                mem,
                npt::ncr3_root(ptr),
                4,
                gpa,
                max_leaf,
                max_phys,
            );
        npt::lemma_translated_walk(mem, ptr, gpa, tr, max_leaf, max_phys);
    }

    proof fn lemma_used(
        s: Caches,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: NptCaps,
        ctx: SvmTlbContext,
        max_leaf: nat,
        max_phys: u64,
        pm: PhysMem,
        gpa: u64,
        tr: NptTranslation,
    ) {
        let root = npt::ncr3_root(ctx.ncr3);
        lemma_usable(s, ctx);
        assert(Self::root(Self::ptr(ctx)) == root);
        proofs::lemma_may_translate_within(
            pm,
            caps,
            ctx,
            s.tlb.nested,
            s.under(root).nested,
            gpa,
            NptResult::Translated(tr),
        );
        npt::lemma_used(s.under(root), h, n, fi, dead, caps, ctx, max_leaf, max_phys, pm, gpa, tr);
        let k = choose|k: int| fi <= k <= n && #[trigger] npt::walked(h[k], ctx.ncr3, gpa, tr);
        assert(gpa & 0xffff_ffff_ffff == gpa) by (bit_vector)
            requires
                gpa < 0x1_0000_0000_0000,
        ;
        assert(Self::walked(h[k], Self::ptr(ctx), gpa & 0xffff_ffff_ffff, tr));
    }

    proof fn lemma_linear(
        s: Caches,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: NptCaps,
        ctx: SvmTlbContext,
        max_leaf: nat,
        max_phys: u64,
        frame: u64,
        rights: Rights,
    ) {
        let root = npt::ncr3_root(ctx.ncr3);
        let c = choose|c: LinearCached| #[trigger]
            s.tlb.linear.contains(c) && c.asid == ctx.asid && c.frame == frame && rights == (
            Rights { read: c.perms.read, write: c.perms.write, execute: c.perms.execute });
        lemma_usable(s, ctx);
        assert(Self::root(Self::ptr(ctx)) == root);
        npt::lemma_linear(s.under(root), h, n, fi, dead, caps, ctx.ncr3, max_leaf, max_phys, c);
        let (k, gpa, t) = choose|k: int, gpa: u64, t: NptTranslation|
            fi <= k <= n && #[trigger] npt::walked(h[k], ctx.ncr3, gpa, t) && frame_number(c.frame)
                == frame_number(npt_phys_addr(t, gpa)) && c.perms.within(t.perms);
        assert(Self::walked(h[k], Self::ptr(ctx), gpa, t));
    }

    proof fn lemma_may_write(pm: PhysMem, caps: NptCaps, s: Caches, ctx: SvmTlbContext, a: u64) {
        if exists|gpa: u64, t: NptTranslation| #[trigger]
            npt_may_translate(pm, caps, s.tlb.nested, ctx, gpa, NptResult::Translated(t)) && gpa
                >> npt_reach(caps) == 0 && t.perms.allows(AccessKind::Write) && frame_number(
                npt_phys_addr(t, gpa),
            ) == frame_number(a) {
            let (gpa, t) = choose|gpa: u64, t: NptTranslation| #[trigger]
                npt_may_translate(pm, caps, s.tlb.nested, ctx, gpa, NptResult::Translated(t)) && gpa
                    >> npt_reach(caps) == 0 && t.perms.allows(AccessKind::Write) && frame_number(
                    npt_phys_addr(t, gpa),
                ) == frame_number(a);
            assert(Self::used(pm, caps, s, ctx, gpa, t));
        } else {
            let c = choose|c: LinearCached| #[trigger]
                s.tlb.linear.contains(c) && c.asid == ctx.asid && c.perms.allows(AccessKind::Write)
                    && frame_number(c.frame) == frame_number(a);
            let r = Rights { read: c.perms.read, write: c.perms.write, execute: c.perms.execute };
            assert(Self::linear(s, ctx, c.frame, r));
        }
    }

    proof fn lemma_walk_write(
        s: Caches,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: NptCaps,
        ctx: SvmTlbContext,
        max_leaf: nat,
        max_phys: u64,
        pm: PhysMem,
        a: u64,
        v: u64,
    ) {
        let root = npt::ncr3_root(ctx.ncr3);
        lemma_usable(s, ctx);
        npt::lemma_walk_writes_within(pm, caps, ctx, s.tlb.nested, s.under(root).nested, a, v);
        assert(Self::root(Self::ptr(ctx)) == root);
        assert(walks_ok::<Npt>(h[n], root, max_leaf, max_phys));
        npt::lemma_walk_write(
            s.under(root),
            h,
            n,
            fi,
            dead,
            caps,
            ctx,
            max_leaf,
            max_phys,
            pm,
            a,
            v,
        );
    }

    proof fn lemma_may_write_kept(
        s: Caches,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: NptCaps,
        ctx: SvmTlbContext,
        max_leaf: nat,
        max_phys: u64,
        pm: PhysMem,
        pm2: PhysMem,
        a: u64,
    ) {
        if exists|gpa: u64, t: NptTranslation| #[trigger]
            npt_may_translate(pm2, caps, s.tlb.nested, ctx, gpa, NptResult::Translated(t)) && gpa
                >> npt_reach(caps) == 0 && t.perms.allows(AccessKind::Write) && frame_number(
                npt_phys_addr(t, gpa),
            ) == frame_number(a) {
            let (gpa, t) = choose|gpa: u64, t: NptTranslation| #[trigger]
                npt_may_translate(pm2, caps, s.tlb.nested, ctx, gpa, NptResult::Translated(t))
                    && gpa >> npt_reach(caps) == 0 && t.perms.allows(AccessKind::Write)
                    && frame_number(npt_phys_addr(t, gpa)) == frame_number(a);
            let root = npt::ncr3_root(ctx.ncr3);
            let (under, r) = (s.under(root).nested, NptResult::Translated(t));
            lemma_usable(s, ctx);
            assert(Self::root(Self::ptr(ctx)) == root);
            assert(walks_ok::<Npt>(h[n], root, max_leaf, max_phys));
            proofs::lemma_may_translate_within(pm2, caps, ctx, s.tlb.nested, under, gpa, r);
            npt::lemma_translate_kept(
                s.under(root),
                h,
                n,
                fi,
                dead,
                caps,
                ctx,
                max_leaf,
                max_phys,
                pm,
                pm2,
                gpa,
                t,
            );
            proofs::lemma_may_translate_within(pm, caps, ctx, under, s.tlb.nested, gpa, r);
        }
    }

    proof fn lemma_drops(s: Caches, s2: Caches) {
        assert forall|root: u64| svm_tlb_evicts(s.under(root), #[trigger] s2.under(root)) by {
            assert(s2.standing(root) =~= s.standing(root));
            proofs::lemma_evict_slice(s.tlb, s2.tlb, s.standing(root));
        }
        if s.inv() {
            proofs::lemma_evict(s, s2);
        }
    }

    proof fn lemma_current_drop(s: Caches, s2: Caches, ctx: SvmTlbContext) {
        proofs::lemma_evict(s, s2);
    }

    proof fn lemma_current_fill(
        pm: PhysMem,
        caps: NptCaps,
        ctx: SvmTlbContext,
        s: Caches,
        s2: Caches,
    ) {
        proofs::lemma_fill(s, s2, pm, caps, ctx, ctx.ncr3);
    }

    proof fn lemma_enters(s: Caches, s2: Caches, ctx: SvmTlbContext, tags: spec_fn(u64) -> bool) {
        proofs::lemma_enters(s, s2, ctx.asid, ctx.ncr3);
    }
}

/// A step after which what stands for each root only shrinks keeps the cache tagged with the roots
/// that it was, with the pool's invariant, which it keeps.
proof fn lemma_shrinks_tagged(s: Caches, s2: Caches)
    requires
        s.shrinks(s2),
        s.inv() ==> s2.inv(),
    ensures
        forall|tags: spec_fn(u64) -> bool|
            NptCache::tagged(s, tags) ==> #[trigger] NptCache::tagged(s2, tags),
{
    assert forall|tags: spec_fn(u64) -> bool|
        NptCache::tagged(s, tags) implies #[trigger] NptCache::tagged(s2, tags) by {
        assert forall|r: u64| !tags(r) implies #[trigger] s2.under(r) == none() by {
            assert(svm_tlb_evicts(s.under(r), s2.under(r)));
            assert(s.under(r) == none());
            assert(s2.under(r).nested =~= Set::empty());
            assert(s2.under(r).linear =~= Set::empty());
        }
    }
}

/// The mappings that a processor in context `ctx` caches with the context's ASID are under its
/// N_CR3, for which the ASID stands.
proof fn lemma_usable(s: Caches, ctx: SvmTlbContext)
    requires
        s.stands(ctx.asid, ctx.ncr3),
    ensures
        forall|d: NestedCached| #[trigger]
            s.tlb.nested.contains(d) && d.asid == ctx.asid ==> s.under(ctx.ncr3).nested.contains(d),
        forall|c: LinearCached| #[trigger]
            s.tlb.linear.contains(c) && c.asid == ctx.asid ==> s.under(ctx.ncr3).linear.contains(c),
{
    assert(s.standing(ctx.ncr3).contains(ctx.asid));
}

} // verus!
