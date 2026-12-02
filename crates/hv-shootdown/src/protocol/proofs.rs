// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the protocol guarantees (T4).

use vstd::prelude::*;

use super::ShootdownProtocol::State;
use super::*;

verus! {

/// A CPU that runs partition `p` caches only translations of p's current generation, unless an
/// unmap of `p` is in progress: once an unmap is done, no CPU that runs the partition can use a
/// translation from before it.
pub proof fn lemma_current(s: State, c: nat, p: nat)
    requires
        s.invariant(),
        s.local.contains_key(c),
        s.local[c].phase == (Phase::Inside { p }),
        !(s.ops[p] is Unmap),
    ensures
        forall|t: nat| #[trigger] s.local[c].tlb.contains((p, t)) ==> t == s.gens[p],
{
    assert(s.local[c].ok(s.gens, s.last));
    assert(s.local[c].fresh(p, s.gens[p]));
}

/// A CPU that caches a translation of partition `p` from before p's generation flushed `p` at
/// an older generation, so it flushes `p` again before it runs it, and it doesn't run `p` unless
/// an unmap of `p` is in progress: the lazy flush.
pub proof fn lemma_stale(s: State, c: nat, p: nat, t: nat)
    requires
        s.invariant(),
        s.local.contains_key(c),
        s.local[c].tlb.contains((p, t)),
        t < s.gens[p],
    ensures
        s.gens.contains_key(p),
        s.local[c].flushed_gen(p) < s.gens[p],
        s.local[c].phase == (Phase::Inside { p }) ==> s.ops[p] is Unmap,
{
    assert(s.local[c].ok(s.gens, s.last));
    if s.local[c].phase == (Phase::Inside { p }) && !(s.ops[p] is Unmap) {
        lemma_current(s, c, p);
    }
}

/// No CPU runs a partition whose identifier is free, or caches its translations: an identifier,
/// and the hardware tags that stand for it, are reused only after every CPU has flushed them
/// (T4).
pub proof fn lemma_free(s: State, c: nat, p: nat)
    requires
        s.invariant(),
        s.local.contains_key(c),
        s.ops.contains_key(p),
        s.ops[p] is Free,
    ensures
        !s.local[c].runs(p),
        s.local[c].clean(p),
{
    assert(s.local[c].ok(s.gens, s.last));
}

} // verus!
