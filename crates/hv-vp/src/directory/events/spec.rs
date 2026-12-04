// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a read of a slot's event words reports, how reads relate to the words' history, how many
//! bits the words hold, and how the words stand for the events they hold.

use vstd::prelude::*;

use hv_spec::state::Event;

use super::protocol::{Words, grown, within};
use super::{Entry, NMI, WORDS};

verus! {

/// `interrupt` is the highest of `vectors`, or `None` if there's none: hv-virt's
/// `event::spec::highest` (#1078), which this branch's hv-virt doesn't have yet.
pub open spec fn highest(vectors: Set<nat>, interrupt: Option<u8>) -> bool {
    match interrupt {
        Some(v) => vectors.contains(v as nat) && forall|w: nat| #[trigger]
            vectors.contains(w) ==> w <= v,
        None => vectors == Set::<nat>::empty(),
    }
}

/// The words `words` assert external interrupt `v`: it's bit `v % 64` of word `1 + v / 64`.
pub open spec fn asserted(words: Seq<u64>, v: nat) -> bool {
    &&& v < 256
    &&& (words[(1 + v / 64) as int] >> ((v % 64) as u64)) & 1 == 1
}

/// The external interrupts that the words `words` assert.
pub open spec fn vectors(words: Seq<u64>) -> Set<nat> {
    Set::<nat>::range(0, 256).filter(|v: nat| asserted(words, v))
}

/// `nmi` and `interrupt` report the words `words`: whether they assert an NMI, and the highest
/// external interrupt that they assert.
pub open spec fn reports(words: Seq<u64>, nmi: bool, interrupt: Option<u8>) -> bool {
    &&& nmi == (words[NMI as int] != 0)
    &&& highest(vectors(words), interrupt)
}

/// The number of bits of `w` that are set, below bit `n`.
pub open spec fn ones(w: u64, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        ones(w, (n - 1) as nat) + if (w >> ((n - 1) as u64)) & 1 == 1 {
            1nat
        } else {
            0nat
        }
    }
}

/// The number of bits that the event words `words` hold.
pub open spec fn count(words: Seq<u64>) -> nat {
    ones(words[0], 64) + ones(words[1], 64) + ones(words[2], 64) + ones(words[3], 64) + ones(
        words[4],
        64,
    )
}

/// The bits of a `u64` below bit `n`.
pub open spec fn low(n: nat) -> u64 {
    !(0xffff_ffff_ffff_ffffu64 << (n as u64))
}

/// A word with every bit set.
pub open spec const ALL: u64 = 0xffff_ffff_ffff_ffff;

/// No write cleared bits between the history's entries `a` and `b`.
pub open spec fn quiet(a: Entry, b: Entry) -> bool {
    a.value().clears == b.value().clears
}

/// The history's entry `b` is from no earlier than `a`, and if no write cleared bits between them,
/// bits only joined the words.
pub open spec fn after(a: Entry, b: Entry) -> bool {
    &&& a.instance_id() == b.instance_id()
    &&& a.key() <= b.key()
    &&& a.value().clears <= b.value().clears
    &&& quiet(a, b) ==> grown(a.value().words, b.value().words)
}

/// A read of every word once, in order, found `values`, from its first read, at the history's
/// entry `first`, to its last, at `last`: if no write cleared bits meanwhile, each value holds the
/// word's bits at `first`, and its bits are in the word at `last`.
pub open spec fn collected(values: Seq<u64>, first: Entry, last: Entry) -> bool {
    &&& values.len() == WORDS
    &&& first.value().words.len() == WORDS
    &&& last.value().words.len() == WORDS
    &&& after(first, last)
    &&& quiet(first, last) ==> forall|i: int|
        0 <= i < WORDS ==> within(first.value().words[i], #[trigger] values[i]) && within(
            values[i],
            last.value().words[i],
        )
}

/// Where the words keep the events with vector `vector`: the NMI's word for vector 2, which is the
/// NMI's among hv-spec's events, and bit `vector % 64` of word `1 + vector / 64` for an external
/// interrupt.
pub open spec fn place(vector: nat) -> (int, u64) {
    if vector == 2 {
        (NMI as int, 1)
    } else {
        ((1 + vector / 64) as int, 1u64 << ((vector % 64) as u64))
    }
}

/// Clearing the bits of `bits` in word `i` clears the place of vector `vector`.
pub open spec fn cleared(i: int, bits: u64, vector: nat) -> bool {
    &&& place(vector).0 == i
    &&& place(vector).1 & bits != 0
}

/// The events of `events` that clearing the bits of `bits` in word `i` keeps.
pub open spec fn kept(events: Set<Event>, i: int, bits: u64) -> Set<Event> {
    events.filter(|f: Event| !cleared(i, bits, f.vector))
}

/// hv-virt's `event::spec::stands_for` (#1078), which this branch's hv-virt doesn't have yet: an
/// NMI is asserted exactly when one is pending (vector 2), and the asserted vectors are exactly
/// those of the other pending events, all below 256.
pub open spec fn stands_for(events: Set<Event>, nmi: bool, vectors: Set<nat>) -> bool {
    &&& forall|f: Event| #[trigger] events.contains(f) ==> f.vector < 256
    &&& nmi == exists|f: Event| #[trigger] events.contains(f) && f.vector == 2
    &&& forall|v: nat| #[trigger]
        vectors.contains(v) == (v != 2 && exists|f: Event| #[trigger]
            events.contains(f) && f.vector == v)
}

/// The words of `w` stand for its events, and its NMI word is 0 or 1.
pub open spec fn standing(w: Words) -> bool {
    &&& w.words.len() == WORDS
    &&& w.words[NMI as int] <= 1
    &&& stands_for(w.events, w.words[NMI as int] != 0, vectors(w.words))
}

/// What hv plans an entry from, as #1078's `lemma_plan_injects_first` takes it: `nmi` and the
/// vectors that the words of `w` assert stand for its events, and `interrupt` is the highest of
/// those vectors.
pub open spec fn shows(w: Words, nmi: bool, interrupt: Option<u8>) -> bool {
    &&& stands_for(w.events, nmi, vectors(w.words))
    &&& highest(vectors(w.words), interrupt)
}

} // verus!
