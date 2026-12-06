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
//! - a fill adds only under the root of the context that the processor runs with (`lemma_fill`,
//!   `lemma_fill_within`, `lemma_fill_tagged`);
//! - an eviction only removes (`lemma_evict`), and a flush removes everything under the root that
//!   it names (`lemma_flush`);
//! - hv's changes to the tables keep it, once the tables that they drop read as not present
//!   (`lemma_steps`, `lemma_dropped`), and so does the release of a dropped table that no memory
//!   since the flush links (`lemma_release`).
//!
//! VMX's instance is `ept::model::EptCache`, over hv-hwspec's TLB model. What a processor's cache
//! keeps while hv changes a table, change after change, is `trace`'s.

use vstd::prelude::*;

use hv_hwspec::addr::{PhysAddr, PhysMem, frame_number};

use crate::format::{Format, MAX_PHYS};
use crate::nested::Nested;
use crate::table::spec::{agrees, disciplined, dropped, step_ok, unvisited, visits, walk_wf};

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

    /// Whether everything that `s` holds is under a root that `tags` allows.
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

    /// A flush keeps only what the cache held, so it evicts, and it keeps nothing under the root
    /// that it names.
    proof fn lemma_flush(s: Self::State, s2: Self::State, ptr: u64)
        requires
            Self::flushes(s, s2, ptr),
        ensures
            Self::evicts(s, s2),
            forall|r: u64| #[trigger] Self::within(s2, s, r),
            Self::tagged(s2, |r: u64| r != Self::root(ptr)),
            forall|tags: spec_fn(u64) -> bool|
                Self::tagged(s, tags) ==> #[trigger] Self::tagged(s2, tags),
    ;

    /// A fill adds only under the root of the context that the processor runs with.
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
            r != Self::root(Self::ptr(ctx)),
        ensures
            Self::within(s2, s, r),
    ;

    /// A fill keeps the cache's roots among those that `tags` allows, when `tags` allows the root
    /// of the context that the processor runs with.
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
            Self::tagged(s, tags),
            tags(Self::root(Self::ptr(ctx))),
        ensures
            Self::tagged(s2, tags),
    ;

    /// A fill by a processor whose context names `ptr`, or another root, keeps `ok` for `ptr`,
    /// while physical memory holds the current memory and reads the dropped tables as not present.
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
