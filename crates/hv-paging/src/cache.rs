// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T4's cache model over the backends (docs/architecture/svm-events-and-paging.md, "T4's cache
//! model over the backends"): what a processor caches of the tables of a nested format, through
//! the facts that the run loop's proofs read, so that they hold for each backend's processor.
//!
//! A processor caches mappings under the root tables that it walks, which a pointer names: an EPT
//! pointer under VMX, N_CR3 under SVM. `CacheModel::ok` says that what it holds under one root is
//! what it may have cached from that root's memories since it last flushed the root, and the
//! steps keep it:
//! - a fill, in a context whose tags stand for the root that it names (`current`), adds only under
//!   that root (`lemma_fill`, `lemma_fill_within`, `lemma_fill_tagged`);
//! - an eviction only removes (`lemma_evict`), and a flush removes everything under the root that
//!   it names (`lemma_flush`);
//! - hv's changes to the tables keep it, once the tables that they drop read as not present
//!   (`lemma_steps`, `lemma_dropped`), and so does the release of a dropped table that no memory
//!   since the flush links (`lemma_release`).
//!
//! What the processor may use and write, while it runs a guest in a context whose tags stand for
//! the root that it names (`current`), stays within what the root's memories since its flush
//! translate:
//! - a translation, by a walk or through what it caches (`used`), is one that some memory since the
//!   flush walks (`lemma_used`), which the format's walk finds (`lemma_walked`);
//! - a guest-linear mapping (`linear`) reaches the frame of such a translation (`lemma_linear`);
//! - a guest's write goes through one of those (`may_write`, `lemma_may_write`), and the
//!   processor's own writes to the tables that it walks leave hv's as they are (`walk_write`,
//!   `lemma_walk_write`). Each write that the processor makes for its guest is one of those, as
//!   its backend's hardware model says (`writes`, `lemma_writes`), and what a guest may write
//!   reads physical memory only through hv's tables (`lemma_may_write_kept`).
//!
//! hv's entry into a guest makes its context's tags stand for its root (`enters`, `lemma_enters`),
//! and while the guest runs, the processor's fills and its own evictions (`drops`) keep them so
//! (`lemma_current_fill`, `lemma_current_drop`), up to the guest's exit. hv's steps between an exit
//! and the next entry may not: under SVM, a flush request leaves no ASID standing until the next
//! entry takes it. A cache that `tagged` describes, as every CPU's is, may carry more that the
//! steps keep, which a flush and an entry read (under SVM, the pool's invariant).
//!
//! VMX's instance is `ept::model::EptCache`, over hv-hwspec's TLB model. What a processor's cache
//! keeps while hv changes a table, change after change, is `trace`'s.

use vstd::prelude::*;

use hv_hwspec::addr::{PhysAddr, PhysMem, frame_number};

use crate::format::{Format, MAX_PHYS};
use crate::nested::{Nested, Rights};
use crate::table::spec::{
    agrees, disciplined, dropped, step_ok, translates, unvisited, visits, walk, walk_wf,
};

pub mod trace;

verus! {

/// Whether every walk of memory `mem` of tables in format `F` from table `root` reads only
/// well-formed entries of tables in it, with pages at levels up to `max_leaf` and frames below
/// `max_phys`.
pub open spec fn walks_ok<F: Format>(
    mem: Map<u64, Seq<u64>>,
    root: u64,
    max_leaf: nat,
    max_phys: u64,
) -> bool {
    forall|gpa: u64| #[trigger] walk_wf::<F>(mem, root, 4, gpa, max_leaf, max_phys)
}

/// Whether physical memory `pm2` differs from `pm` only in frames that `written` holds of, the
/// frames that writes, a guest's, a device's or hv's, may have changed.
pub open spec fn written_within(pm: PhysMem, pm2: PhysMem, written: spec_fn(u64) -> bool) -> bool {
    forall|a: PhysAddr| #[trigger] pm2(a) != pm(a) ==> written(frame_number(a))
}

/// A processor's cache of the translations of tables in format `Self::F`, as T4 reads it (see
/// the module's documentation). Its state is `Self::State`, it runs a guest in a context of type
/// `Self::Ctx`, and its capabilities (`Self::Caps`) say how it walks hv's tables.
pub trait CacheModel {
    /// The format of the tables that the processor walks.
    type F: Nested;

    /// What the processor caches.
    type State;

    /// What the processor runs a guest with: the pointer that names the root that it walks, and
    /// its tags.
    type Ctx;

    /// How the processor walks hv's tables.
    type Caps;

    /// The root table that pointer `ptr` names.
    spec fn root(ptr: u64) -> u64;

    /// The pointer that a processor in context `ctx` walks from.
    spec fn ptr(ctx: Self::Ctx) -> u64;

    /// Whether `ptr` names a 4-level root, and `caps` let the processor walk hv's tables with
    /// pages at levels up to `max_leaf` and frames below `max_phys`.
    spec fn ptr_ok(ptr: u64, caps: Self::Caps, max_leaf: nat, max_phys: u64) -> bool;

    /// Whether physical memory `pm` reads every entry of every table in `dead` as not present.
    spec fn dead_ok(pm: PhysMem, dead: Set<u64>) -> bool;

    /// Whether what `s` holds under the root that `ptr` names is what the processor may cache of
    /// the tables whose memories are `h`, now that memory `n` is current, if it flushed the root
    /// when memory `fi` was, and the tables in `dead` have been dropped since.
    spec fn ok(
        s: Self::State,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: Self::Caps,
        ptr: u64,
    ) -> bool;

    /// Whether everything that `s` holds is under a root that `tags` allows. It may say more of
    /// `s`, which the processor's steps keep: under SVM, that the CPU's ASID pool and what the
    /// processor caches agree, without which what's under a root isn't settled. So a step that
    /// needs that of its first state, a flush or hv's entry into a guest, takes `s` tagged.
    spec fn tagged(s: Self::State, tags: spec_fn(u64) -> bool) -> bool;

    /// Whether what `s2` holds under root `root`, `s` holds.
    spec fn within(s2: Self::State, s: Self::State, root: u64) -> bool;

    /// Whether `s2` is `s` with one mapping added that a processor in context `ctx` may cache,
    /// while physical memory is `pm`.
    spec fn fill(
        pm: PhysMem,
        caps: Self::Caps,
        ctx: Self::Ctx,
        s: Self::State,
        s2: Self::State,
    ) -> bool;

    /// Whether `s2` keeps only what `s` holds.
    spec fn evicts(s: Self::State, s2: Self::State) -> bool;

    /// Whether `s2` can follow `s` through a flush of what's under the root that `ptr` names.
    spec fn flushes(s: Self::State, s2: Self::State, ptr: u64) -> bool;

    /// `ok` reads only what `s` holds under the root that `ptr` names.
    proof fn lemma_ok_within(
        s: Self::State,
        s2: Self::State,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: Self::Caps,
        ptr: u64,
    )
        requires
            Self::ok(s, h, n, fi, dead, caps, ptr),
            Self::within(s2, s, Self::root(ptr)),
        ensures
            Self::ok(s2, h, n, fi, dead, caps, ptr),
    ;

    /// A cache that holds nothing under the root that `ptr` names is `ok` from any memory on.
    proof fn lemma_ok_clean(
        s: Self::State,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: Self::Caps,
        ptr: u64,
    )
        requires
            Self::tagged(s, |r: u64| r != Self::root(ptr)),
        ensures
            Self::ok(s, h, n, fi, dead, caps, ptr),
    ;

    /// `ok` reads only the memories up to `n`, so a history that extends `h` from there keeps it.
    proof fn lemma_ok_prefix(
        s: Self::State,
        h: Seq<Map<u64, Seq<u64>>>,
        h2: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: Self::Caps,
        ptr: u64,
    )
        requires
            Self::ok(s, h, n, fi, dead, caps, ptr),
            0 <= fi,
            forall|k: int| 0 <= k <= n ==> #[trigger] h2[k] == h[k],
        ensures
            Self::ok(s, h2, n, fi, dead, caps, ptr),
    ;

    /// A cache whose roots `tags` allows has roots that any wider `tags2` allows.
    proof fn lemma_tagged_more(
        s: Self::State,
        tags: spec_fn(u64) -> bool,
        tags2: spec_fn(u64) -> bool,
    )
        requires
            Self::tagged(s, tags),
            forall|r: u64| #[trigger] tags(r) ==> tags2(r),
        ensures
            Self::tagged(s, tags2),
    ;

    /// A cache whose roots `tags` and `tags2` both allow has roots that both allow at once.
    proof fn lemma_tagged_and(
        s: Self::State,
        tags: spec_fn(u64) -> bool,
        tags2: spec_fn(u64) -> bool,
    )
        requires
            Self::tagged(s, tags),
            Self::tagged(s, tags2),
        ensures
            Self::tagged(s, |r: u64| tags(r) && tags2(r)),
    ;

    /// `dead_ok` holds table by table.
    proof fn lemma_dead_ok(pm: PhysMem, dead: Set<u64>)
        ensures
            Self::dead_ok(pm, dead) <==> forall|t: u64| #[trigger]
                dead.contains(t) ==> Self::dead_ok(pm, set![t]),
    ;

    /// An eviction keeps only what the cache held, under every root.
    proof fn lemma_evict(s: Self::State, s2: Self::State)
        requires
            Self::evicts(s, s2),
        ensures
            forall|r: u64| #[trigger] Self::within(s2, s, r),
            forall|tags: spec_fn(u64) -> bool|
                Self::tagged(s, tags) ==> #[trigger] Self::tagged(s2, tags),
    ;

    /// A cache that doesn't change only evicts.
    proof fn lemma_evicts_refl(s: Self::State)
        ensures
            Self::evicts(s, s),
    ;

    /// A flush of a cache tagged with any roots (`tags`) keeps only what the cache held, so it
    /// evicts, and it keeps nothing under the root that it names.
    proof fn lemma_flush(s: Self::State, s2: Self::State, ptr: u64, tags: spec_fn(u64) -> bool)
        requires
            Self::flushes(s, s2, ptr),
            Self::tagged(s, tags),
        ensures
            Self::evicts(s, s2),
            forall|r: u64| #[trigger] Self::within(s2, s, r),
            Self::tagged(s2, |r: u64| r != Self::root(ptr)),
            forall|tags2: spec_fn(u64) -> bool|
                Self::tagged(s, tags2) ==> #[trigger] Self::tagged(s2, tags2),
    ;

    /// A fill adds only under the root of the context that the processor runs with, whose tags
    /// stand for it.
    proof fn lemma_fill_within(
        pm: PhysMem,
        caps: Self::Caps,
        ctx: Self::Ctx,
        s: Self::State,
        s2: Self::State,
        r: u64,
    )
        requires
            Self::fill(pm, caps, ctx, s, s2),
            Self::current(s, ctx),
            r != Self::root(Self::ptr(ctx)),
        ensures
            Self::within(s2, s, r),
    ;

    /// A fill keeps the cache's roots among those that `tags` allows, when `tags` allows the root
    /// of the context that the processor runs with, whose tags stand for it.
    proof fn lemma_fill_tagged(
        pm: PhysMem,
        caps: Self::Caps,
        ctx: Self::Ctx,
        s: Self::State,
        s2: Self::State,
        tags: spec_fn(u64) -> bool,
    )
        requires
            Self::fill(pm, caps, ctx, s, s2),
            Self::current(s, ctx),
            Self::tagged(s, tags),
            tags(Self::root(Self::ptr(ctx))),
        ensures
            Self::tagged(s2, tags),
    ;

    /// A fill by a processor whose context names `ptr`, or another root, and whose tags stand for
    /// it, keeps `ok` for `ptr`, while physical memory holds the current memory and reads the
    /// dropped tables as not present.
    proof fn lemma_fill(
        pm: PhysMem,
        caps: Self::Caps,
        ctx: Self::Ctx,
        s: Self::State,
        s2: Self::State,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        ptr: u64,
        max_leaf: nat,
        max_phys: u64,
    )
        requires
            Self::ptr_ok(ptr, caps, max_leaf, max_phys),
            0 <= fi <= n < h.len(),
            forall|k: int|
                fi <= k <= n ==> #[trigger] walks_ok::<Self::F>(
                    h[k],
                    Self::root(ptr),
                    max_leaf,
                    max_phys,
                ),
            Self::ok(s, h, n, fi, dead, caps, ptr),
            agrees(pm, h[n]),
            Self::dead_ok(pm, dead),
            Self::ptr(ctx) == ptr || Self::root(Self::ptr(ctx)) != Self::root(ptr),
            Self::fill(pm, caps, ctx, s, s2),
            Self::current(s, ctx),
        ensures
            Self::ok(s2, h, n, fi, dead, caps, ptr),
    ;

    /// hv's changes from memory `n` to memory `n2` of a history that's disciplined from `s0` keep
    /// `ok`, once `dead2` takes the tables that they drop.
    proof fn lemma_steps(
        st: Self::State,
        h: Seq<Map<u64, Seq<u64>>>,
        s0: int,
        n: int,
        n2: int,
        fi: int,
        dead: Set<u64>,
        dead2: Set<u64>,
        caps: Self::Caps,
        ptr: u64,
        max_leaf: nat,
        max_phys: u64,
        pms: spec_fn(int) -> PhysMem,
    )
        requires
            Self::ptr_ok(ptr, caps, max_leaf, max_phys),
            disciplined::<Self::F>(h, s0, Self::root(ptr), 4, max_leaf, max_phys),
            s0 <= n <= n2 < h.len(),
            0 <= fi <= n,
            Self::ok(st, h, n, fi, dead, caps, ptr),
            forall|k: int| n < k <= n2 ==> agrees(#[trigger] pms(k), h[k]),
            dead <= dead2,
            forall|k: int, t: u64|
                n <= k < n2 && #[trigger] dropped::<Self::F>(h, k, Self::root(ptr), 4, t)
                    ==> dead2.contains(t),
        ensures
            Self::ok(st, h, n2, fi, dead2, caps, ptr),
    ;

    /// A dropped table that no memory since the flush links leaves `dead`.
    proof fn lemma_release(
        s: Self::State,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        t: u64,
        caps: Self::Caps,
        ptr: u64,
        max_leaf: nat,
        max_phys: u64,
    )
        requires
            Self::ptr_ok(ptr, caps, max_leaf, max_phys),
            0 <= fi <= n < h.len(),
            forall|k: int|
                fi <= k <= n ==> #[trigger] walks_ok::<Self::F>(
                    h[k],
                    Self::root(ptr),
                    max_leaf,
                    max_phys,
                ),
            Self::ok(s, h, n, fi, dead, caps, ptr),
            forall|k: int|
                fi <= k <= n ==> #[trigger] unvisited::<Self::F>(h[k], Self::root(ptr), 4, t),
        ensures
            Self::ok(s, h, n, fi, dead.remove(t), caps, ptr),
    ;

    /// A table that hv's change from memory `n` drops reads as not present in physical memory
    /// that holds memory `n + 1`.
    proof fn lemma_dropped(
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        root: u64,
        max_leaf: nat,
        max_phys: u64,
        pm: PhysMem,
        gpa: u64,
        t: u64,
    )
        requires
            0 <= n,
            n + 1 < h.len(),
            max_phys <= MAX_PHYS,
            walk_wf::<Self::F>(h[n], root, 4, gpa, max_leaf, max_phys),
            step_ok::<Self::F>(h, n, root, 4, max_leaf, max_phys),
            visits::<Self::F>(h[n], root, 4, gpa, t),
            unvisited::<Self::F>(h[n + 1], root, 4, t),
            agrees(pm, h[n + 1]),
        ensures
            Self::dead_ok(pm, set![t]),
    ;

    /// Writes to frames that hold none of the tables of memory `mem`, nor any of the tables in
    /// `dead`, keep physical memory holding `mem` and reading the tables in `dead` as not present.
    proof fn lemma_mem_kept(
        pm: PhysMem,
        pm2: PhysMem,
        mem: Map<u64, Seq<u64>>,
        dead: Set<u64>,
        written: spec_fn(u64) -> bool,
    )
        requires
            agrees(pm, mem),
            Self::dead_ok(pm, dead),
            written_within(pm, pm2, written),
            forall|t: u64| #[trigger] mem.contains_key(t) ==> t % 0x1000 == 0 && !written(t >> 12),
            forall|t: u64| #[trigger]
                dead.contains(t) ==> t % 0x1000 == 0 && t < MAX_PHYS && !written(t >> 12),
        ensures
            agrees(pm2, mem),
            Self::dead_ok(pm2, dead),
    ;

    /// A translation of a guest-physical address that the processor may use: where it maps the
    /// address, and the accesses that it permits.
    type Tr;

    /// The system-physical address that translation `tr` maps `gpa` to.
    spec fn phys(tr: Self::Tr, gpa: u64) -> u64;

    /// The accesses that translation `tr` permits.
    spec fn rights(tr: Self::Tr) -> Rights;

    /// Whether the tags that a processor in context `ctx` caches under stand, in its state `s`, for
    /// the root that the context's pointer names, so that what it may use in `ctx` is under that
    /// root: VMX tags with the root itself; SVM with an ASID, which the processor's ASID pool makes
    /// stand for a nested root (`stands`) at VMRUN, while the guest runs.
    spec fn current(s: Self::State, ctx: Self::Ctx) -> bool;

    /// Whether `s2` keeps only what `s` holds, through the processor's own evictions while it runs
    /// a guest, which keep the tags that stand for roots standing.
    spec fn drops(s: Self::State, s2: Self::State) -> bool;

    /// Whether `s2` can follow `s` through hv's entry into a guest in context `ctx`, after which
    /// the context's tags stand for its root: under SVM, the take of the CPU's flush request, the
    /// context's ASID from the pool, and VMRUN.
    spec fn enters(s: Self::State, s2: Self::State, ctx: Self::Ctx) -> bool;

    /// Whether the processor's walk of memory `mem` of hv's tables, from the root that `ptr` names,
    /// translates `gpa` to `tr`, reading only well-formed entries of tables with pages at levels up
    /// to 3 and frames below `MAX_PHYS`.
    spec fn walked(mem: Map<u64, Seq<u64>>, ptr: u64, gpa: u64, tr: Self::Tr) -> bool;

    /// Whether a processor that runs a guest in context `ctx`, caching `s`, may translate `gpa` to
    /// `tr`: by a walk of physical memory `pm`, or through what it caches.
    spec fn used(
        pm: PhysMem,
        caps: Self::Caps,
        s: Self::State,
        ctx: Self::Ctx,
        gpa: u64,
        tr: Self::Tr,
    ) -> bool;

    /// Whether a processor that runs a guest in context `ctx`, caching `s`, may use a cached
    /// guest-linear mapping that reaches the frame of `frame` with `rights`.
    spec fn linear(s: Self::State, ctx: Self::Ctx, frame: u64, rights: Rights) -> bool;

    /// Whether the guest that a processor runs in context `ctx`, caching `s`, may write the frame
    /// of `a`, by a walk of physical memory `pm` or through what the processor caches.
    spec fn may_write(
        pm: PhysMem,
        caps: Self::Caps,
        s: Self::State,
        ctx: Self::Ctx,
        a: u64,
    ) -> bool;

    /// Whether a processor that runs a guest in context `ctx`, caching `s`, may write `v` at `a`
    /// in physical memory `pm` by its own walks: the accessed and dirty bits of an entry that it
    /// reads.
    spec fn walk_write(
        pm: PhysMem,
        caps: Self::Caps,
        s: Self::State,
        ctx: Self::Ctx,
        a: u64,
        v: u64,
    ) -> bool;

    /// Whether physical memory `post` can follow `pre` through one write that a processor that runs
    /// a guest in context `ctx`, caching `s`, makes, as its backend's hardware model says: the
    /// guest's, explicit or implicit in its instructions, or the processor's own walks'.
    spec fn writes(
        pre: PhysMem,
        post: PhysMem,
        caps: Self::Caps,
        s: Self::State,
        ctx: Self::Ctx,
    ) -> bool;

    /// Each word that such a write changes is in a frame that the guest may write (`may_write`),
    /// or is one that the processor's walks may write (`walk_write`).
    proof fn lemma_writes(
        pre: PhysMem,
        post: PhysMem,
        caps: Self::Caps,
        s: Self::State,
        ctx: Self::Ctx,
        a: u64,
    )
        requires
            Self::writes(pre, post, caps, s, ctx),
            post(a) != pre(a),
        ensures
            Self::may_write(pre, caps, s, ctx, a) || Self::walk_write(
                pre,
                caps,
                s,
                ctx,
                a,
                post(a),
            ),
    ;

    /// What the processor's walk translates `gpa` to is what the format's walk of the memory finds:
    /// the page that holds `phys(tr, gpa)`, with `tr`'s rights, by a walk that reads only
    /// well-formed entries, of an address below 2^48.
    proof fn lemma_walked(mem: Map<u64, Seq<u64>>, ptr: u64, gpa: u64, tr: Self::Tr)
        requires
            Self::walked(mem, ptr, gpa, tr),
        ensures
            gpa < 0x1_0000_0000_0000,
            exists|max_leaf: nat, max_phys: u64|
                max_leaf <= 3 && max_phys <= MAX_PHYS && #[trigger] walk_wf::<Self::F>(
                    mem,
                    Self::root(ptr),
                    4,
                    gpa,
                    max_leaf,
                    max_phys,
                ),
            walk::<Self::F>(mem, Self::root(ptr), 4, gpa) matches Some(leaf) && translates(
                Some(leaf),
                gpa,
                Self::phys(tr, gpa) as int,
                leaf.attrs,
            ) && Self::F::rights(leaf.attrs) == Self::rights(tr),
    ;

    /// What a processor whose cache `ok` describes may translate, while physical memory holds the
    /// current memory and reads the dropped tables as not present, some memory since its flush
    /// walks: the address's low 48 bits, which are all that a 4-level walk reads, to the same
    /// frame.
    /// An address below 2^52 that it translates is below 2^48.
    proof fn lemma_used(
        s: Self::State,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: Self::Caps,
        ctx: Self::Ctx,
        max_leaf: nat,
        max_phys: u64,
        pm: PhysMem,
        gpa: u64,
        tr: Self::Tr,
    )
        requires
            Self::ptr_ok(Self::ptr(ctx), caps, max_leaf, max_phys),
            max_leaf <= 3,
            0 <= fi <= n < h.len(),
            forall|k: int|
                fi <= k <= n ==> #[trigger] walks_ok::<Self::F>(
                    h[k],
                    Self::root(Self::ptr(ctx)),
                    max_leaf,
                    max_phys,
                ),
            Self::ok(s, h, n, fi, dead, caps, Self::ptr(ctx)),
            Self::current(s, ctx),
            agrees(pm, h[n]),
            Self::dead_ok(pm, dead),
            Self::used(pm, caps, s, ctx, gpa, tr),
        ensures
            exists|k: int|
                fi <= k <= n && #[trigger] Self::walked(
                    h[k],
                    Self::ptr(ctx),
                    gpa & 0xffff_ffff_ffff,
                    tr,
                ),
            frame_number(Self::phys(tr, gpa & 0xffff_ffff_ffff)) == frame_number(
                Self::phys(tr, gpa),
            ),
            gpa < 0x10_0000_0000_0000 ==> gpa < 0x1_0000_0000_0000,
    ;

    /// Each guest-linear mapping that a processor whose cache `ok` describes may use reaches the
    /// frame of a translation that some memory since its flush walks, with rights within it.
    proof fn lemma_linear(
        s: Self::State,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: Self::Caps,
        ctx: Self::Ctx,
        max_leaf: nat,
        max_phys: u64,
        frame: u64,
        rights: Rights,
    )
        requires
            Self::ptr_ok(Self::ptr(ctx), caps, max_leaf, max_phys),
            max_leaf <= 3,
            0 <= fi <= n < h.len(),
            forall|k: int|
                fi <= k <= n ==> #[trigger] walks_ok::<Self::F>(
                    h[k],
                    Self::root(Self::ptr(ctx)),
                    max_leaf,
                    max_phys,
                ),
            Self::ok(s, h, n, fi, dead, caps, Self::ptr(ctx)),
            Self::current(s, ctx),
            Self::linear(s, ctx, frame, rights),
        ensures
            exists|k: int, gpa: u64, tr: Self::Tr|
                {
                    &&& fi <= k <= n
                    &&& #[trigger] Self::walked(h[k], Self::ptr(ctx), gpa, tr)
                    &&& frame_number(Self::phys(tr, gpa)) == frame_number(frame)
                    &&& rights.read ==> Self::rights(tr).read
                    &&& rights.write ==> Self::rights(tr).write
                    &&& rights.execute ==> Self::rights(tr).execute
                },
    ;

    /// A guest's write goes through a translation that the processor may use, or a guest-linear
    /// mapping, that permits writes, to the written frame.
    proof fn lemma_may_write(pm: PhysMem, caps: Self::Caps, s: Self::State, ctx: Self::Ctx, a: u64)
        requires
            Self::may_write(pm, caps, s, ctx, a),
        ensures
            (exists|gpa: u64, tr: Self::Tr| #[trigger]
                Self::used(pm, caps, s, ctx, gpa, tr) && Self::rights(tr).write && frame_number(
                    Self::phys(tr, gpa),
                ) == frame_number(a)) || (exists|frame: u64, rights: Rights| #[trigger]
                Self::linear(s, ctx, frame, rights) && rights.write && frame_number(frame)
                    == frame_number(a)),
    ;

    /// The processor's own writes to the tables that it walks leave hv's tables as they are: it
    /// writes only the accessed and dirty bits of entries that it reads, which hv's entries
    /// already set, and the tables in `dead` read as not present.
    proof fn lemma_walk_write(
        s: Self::State,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: Self::Caps,
        ctx: Self::Ctx,
        max_leaf: nat,
        max_phys: u64,
        pm: PhysMem,
        a: u64,
        v: u64,
    )
        requires
            Self::ptr_ok(Self::ptr(ctx), caps, max_leaf, max_phys),
            0 <= fi <= n < h.len(),
            forall|k: int|
                fi <= k <= n ==> #[trigger] walks_ok::<Self::F>(
                    h[k],
                    Self::root(Self::ptr(ctx)),
                    max_leaf,
                    max_phys,
                ),
            Self::ok(s, h, n, fi, dead, caps, Self::ptr(ctx)),
            Self::current(s, ctx),
            agrees(pm, h[n]),
            Self::dead_ok(pm, dead),
            Self::walk_write(pm, caps, s, ctx, a, v),
        ensures
            v == pm(a),
    ;

    /// What a guest may write reads physical memory only through hv's tables: what physical memory
    /// `pm2`, which also holds the current memory and reads the tables in `dead` as not present,
    /// lets it write, `pm` does too. Its walks read the current memory, and what it resumes below a
    /// cached link reads the current memory or a dropped table.
    proof fn lemma_may_write_kept(
        s: Self::State,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: Self::Caps,
        ctx: Self::Ctx,
        max_leaf: nat,
        max_phys: u64,
        pm: PhysMem,
        pm2: PhysMem,
        a: u64,
    )
        requires
            Self::ptr_ok(Self::ptr(ctx), caps, max_leaf, max_phys),
            0 <= fi <= n < h.len(),
            forall|k: int|
                fi <= k <= n ==> #[trigger] walks_ok::<Self::F>(
                    h[k],
                    Self::root(Self::ptr(ctx)),
                    max_leaf,
                    max_phys,
                ),
            Self::ok(s, h, n, fi, dead, caps, Self::ptr(ctx)),
            Self::current(s, ctx),
            agrees(pm, h[n]),
            Self::dead_ok(pm, dead),
            agrees(pm2, h[n]),
            Self::dead_ok(pm2, dead),
            Self::may_write(pm2, caps, s, ctx, a),
        ensures
            Self::may_write(pm, caps, s, ctx, a),
    ;

    /// The processor's own evictions only evict.
    proof fn lemma_drops(s: Self::State, s2: Self::State)
        requires
            Self::drops(s, s2),
        ensures
            Self::evicts(s, s2),
    ;

    /// The processor's own evictions keep a context's tags standing for its root.
    proof fn lemma_current_drop(s: Self::State, s2: Self::State, ctx: Self::Ctx)
        requires
            Self::drops(s, s2),
            Self::current(s, ctx),
        ensures
            Self::current(s2, ctx),
    ;

    /// A fill keeps the tags of the context that the processor runs with standing for its root.
    proof fn lemma_current_fill(
        pm: PhysMem,
        caps: Self::Caps,
        ctx: Self::Ctx,
        s: Self::State,
        s2: Self::State,
    )
        requires
            Self::fill(pm, caps, ctx, s, s2),
            Self::current(s, ctx),
        ensures
            Self::current(s2, ctx),
    ;

    /// hv's entry into a guest from a cache tagged with any roots (`tags`) only evicts, and the
    /// context's tags stand for its root after it.
    proof fn lemma_enters(
        s: Self::State,
        s2: Self::State,
        ctx: Self::Ctx,
        tags: spec_fn(u64) -> bool,
    )
        requires
            Self::enters(s, s2, ctx),
            Self::tagged(s, tags),
        ensures
            Self::evicts(s, s2),
            Self::current(s2, ctx),
    ;
}

/// No dropped tables read as present in any memory.
pub proof fn lemma_dead_ok_none<C: CacheModel>(pm: PhysMem, dead: Set<u64>)
    requires
        forall|t: u64| !#[trigger] dead.contains(t),
    ensures
        C::dead_ok(pm, dead),
{
    C::lemma_dead_ok(pm, dead);
}

/// `dead_ok` of a set of dropped tables holds of fewer of them.
pub proof fn lemma_dead_ok_subset<C: CacheModel>(pm: PhysMem, dead: Set<u64>, dead2: Set<u64>)
    requires
        C::dead_ok(pm, dead),
        dead2 <= dead,
    ensures
        C::dead_ok(pm, dead2),
{
    C::lemma_dead_ok(pm, dead);
    C::lemma_dead_ok(pm, dead2);
}

/// `dead_ok` of two sets of dropped tables holds of both together.
pub proof fn lemma_dead_ok_union<C: CacheModel>(pm: PhysMem, dead: Set<u64>, dead2: Set<u64>)
    requires
        C::dead_ok(pm, dead),
        C::dead_ok(pm, dead2),
    ensures
        C::dead_ok(pm, dead.union(dead2)),
{
    C::lemma_dead_ok(pm, dead);
    C::lemma_dead_ok(pm, dead2);
    C::lemma_dead_ok(pm, dead.union(dead2));
}

/// A disciplined history's memories have well-formed walks.
pub proof fn lemma_walks<F: Format>(
    h: Seq<Map<u64, Seq<u64>>>,
    s: int,
    root: u64,
    max_leaf: nat,
    max_phys: u64,
    k: int,
)
    requires
        disciplined::<F>(h, s, root, 4, max_leaf, max_phys),
        s <= k < h.len(),
    ensures
        walks_ok::<F>(h[k], root, max_leaf, max_phys),
{
    reveal(disciplined);
    if k > s {
        assert(step_ok::<F>(h, k - 1, root, 4, max_leaf, max_phys));
        reveal(step_ok);
        assert(h[(k - 1) + 1] == h[k]);
    }
}

} // verus!
