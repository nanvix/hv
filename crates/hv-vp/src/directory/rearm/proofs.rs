// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::spec::{exact, marked, observed};
use super::{Directory, Records, Sample};
use crate::directory::events::proofs::lemma_bit_set;
use vstd::prelude::*;

verus! {

impl<R, M: Records<R>> Directory<R, M> {
    /// The host's expected CPUs come from a complete scan of the partition whose offset changed.
    pub(crate) proof fn rearm_cpus(&self, p: u64, top: u32, seen: Seq<Sample<R, M>>) -> (cpus: ISet<
        nat,
    >)
        requires
            seen.len() == top,
            self.rearm_samples(p, seen),
        ensures
            forall|c: nat| #[trigger] cpus.contains(c) <==> observed(seen, c),
            forall|c: nat| #[trigger] cpus.contains(c) ==> c < self.cpus(),
    {
        assert forall|c: nat| #[trigger] observed(seen, c) implies c < self.cpus() by {
            let i = choose|i: int| 0 <= i < seen.len() && #[trigger] seen[i].target() == Some(c);
            assert(seen[i].word.value().status is Running);
        }
        ISet::new(|c: nat| observed(seen, c))
    }
}

pub(super) proof fn lemma_empty<R, M: Records<R>>(words: Seq<u64>)
    requires
        forall|k: int| 0 <= k < words.len() ==> #[trigger] words[k] == 0,
    ensures
        exact(words, Seq::<Sample<R, M>>::empty()),
{
    assert forall|c: nat| !#[trigger] marked(words, c) by {
        let b = (c % 64) as u64;
        assert((0u64 >> b) & 1 == 0) by (bit_vector);
    }
}

/// Appending a slot adds its target, if any, without dropping an earlier witness.
proof fn lemma_observed_push<R, M: Records<R>>(seen: Seq<Sample<R, M>>, s: Sample<R, M>, c: nat)
    ensures
        observed(seen.push(s), c) <==> observed(seen, c) || s.target() == Some(c),
{
    let more = seen.push(s);
    if observed(more, c) {
        let j = choose|i: int| 0 <= i < more.len() && #[trigger] more[i].target() == Some(c);
        if j < seen.len() {
            assert(seen[j].target() == Some(c));
        } else {
            assert(more[j] == s);
        }
    }
    if observed(seen, c) {
        let j = choose|i: int| 0 <= i < seen.len() && #[trigger] seen[i].target() == Some(c);
        assert(more[j].target() == Some(c));
    }
    assert(more[seen.len() as int].target() == s.target());
}

/// Setting `k` leaves every other bit alone, including those in other words and past the mask.
proof fn lemma_mark(words: Seq<u64>, k: u64, c: nat)
    requires
        k / 64 < words.len(),
    ensures
        marked(words.update((k / 64) as int, words[(k / 64) as int] | (1u64 << (k % 64))), c)
            <==> marked(words, c) || c == k,
{
    let i = (k / 64) as int;
    let j = (c / 64) as int;
    let next = words.update(i, words[i] | (1u64 << (k % 64)));
    if j == i {
        assert(c % 64 == k % 64 <==> c == k);
        lemma_bit_set(words[i], k % 64, (c % 64) as u64);
    } else if j < words.len() {
        assert(next[j] == words[j]);
    }
}

pub(super) proof fn lemma_append<R, M: Records<R>>(
    old: Seq<u64>,
    next: Seq<u64>,
    seen: Seq<Sample<R, M>>,
    s: Sample<R, M>,
    target: Option<u64>,
)
    requires
        exact(old, seen),
        match target {
            Some(k) => s.target() == Some(k as nat) && k / 64 < old.len() && next == old.update(
                (k / 64) as int,
                old[(k / 64) as int] | (1u64 << (k % 64)),
            ),
            None => s.target() is None && next == old,
        },
    ensures
        exact(next, seen.push(s)),
{
    assert forall|c: nat| #[trigger] marked(next, c) <==> observed(seen.push(s), c) by {
        assert(marked(old, c) <==> observed(seen, c));
        lemma_observed_push(seen, s, c);
        if let Some(k) = target {
            lemma_mark(old, k, c);
        }
    }
}

} // verus!
