// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a read of a slot's event words reports, how reads relate to the words' history, how many
//! bits the words hold, and how the words stand for the events they hold.

use vstd::prelude::*;

use hv_spec::state::{Event, IrqSource};
use hv_virt::event::Injection;
use hv_virt::event::spec::{highest, stands_for};

use super::protocol::{Words, grown, within};
use super::{Entry, NMI, WORDS};

verus! {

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

/// No write cleared bits between the history's entries `a` and `b`: each has the number of those
/// writes until its time, and the two numbers are the same. For a dispatch's reads, it's the number
/// that the words' open seal has (`super::protocol`).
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

/// The history's entry `b` is the next one after `a`: one write came between them.
pub open spec fn next(a: Entry, b: Entry) -> bool {
    &&& b.instance_id() == a.instance_id()
    &&& b.key() == a.key() + 1
}

/// One write found the words as `found` and left them as `left`, each of which stands for its events
/// (`standing`), and only the VMM's event with vector `v` joined them.
pub open spec fn gave(found: Entry, left: Entry, v: nat) -> bool {
    &&& next(found, left)
    &&& standing(found.value())
    &&& standing(left.value())
    &&& left.value().events == found.value().events.insert(
        Event { source: IrqSource::Vmm, vector: v },
    )
}

/// One write found the words as `found` and left them as `left`, each of which stands for its events
/// (`standing`), and only the VMM's event with vector `v` left them, if it was there: all of the
/// words' events are the VMM's.
pub open spec fn took(found: Entry, left: Entry, v: nat) -> bool {
    &&& next(found, left)
    &&& standing(found.value())
    &&& standing(left.value())
    &&& left.value().events == found.value().events.remove(
        Event { source: IrqSource::Vmm, vector: v },
    )
}

/// A read of every word once, in order, found `values`, from its first read, at the history's
/// entry `first`, to its last, at `last`, with no write that clears bits meanwhile: each value holds
/// the word's bits at `first`, and its bits are in the word at `last`.
pub open spec fn collected(values: Seq<u64>, first: Entry, last: Entry) -> bool {
    &&& grown(first.value().words, values)
    &&& grown(values, last.value().words)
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

/// The vector of `e`, an NMI or an external interrupt, as hv-spec numbers events: 2 for the NMI.
pub open spec fn vector_of(e: Injection) -> nat {
    match e {
        Injection::Interrupt { vector } => vector as nat,
        _ => 2,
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

/// The words `w` once a write sets the bits of `bits` in word `i`, the place of event `e`, which
/// joins the events.
pub open spec fn with_set(w: Words, i: int, bits: u64, e: Event) -> Words {
    Words { words: w.words.update(i, w.words[i] | bits), events: w.events.insert(e), ..w }
}

/// The words `w` once a write clears the bits of `bits` in word `i`: every event whose place it
/// clears leaves.
pub open spec fn with_cleared(w: Words, i: int, bits: u64) -> Words {
    Words {
        words: w.words.update(i, w.words[i] & !bits),
        clears: w.clears + 1,
        events: kept(w.events, i, bits),
    }
}

/// Word `i` may hold `v`: the NMI's word 0 or 1, and the first of the external interrupts' nothing
/// at vector 2, which is the NMI's.
pub open spec fn storable(i: int, v: u64) -> bool {
    &&& i == NMI ==> v <= 1
    &&& i == 1 ==> v & 4 == 0
}

/// The VMM's events whose places are the bits of `v` in word `i`.
pub open spec fn stored(i: int, v: u64) -> Set<Event> {
    Set::<nat>::range(0, 256).filter(|n: nat| place(n).0 == i && place(n).1 & v != 0).map_by(
        |n: nat| Event { source: IrqSource::Vmm, vector: n },
        |e: Event| e.vector,
    )
}

/// The words `w` once a write makes word `i` hold `v`: the events with places in the word leave,
/// and the VMM's with the places that `v` has join (`stored`).
pub open spec fn with_stored(w: Words, i: int, v: u64) -> Words {
    Words {
        words: w.words.update(i, v),
        clears: w.clears + 1,
        events: w.events.filter(|f: Event| place(f.vector).0 != i).union(stored(i, v)),
    }
}

/// The words of `w` stand for its events, as hv-virt's `stands_for` says, and its NMI word is 0 or
/// 1. The events are the VMM's, as in v0 a stage A child's events come from its VMM alone.
pub open spec fn standing(w: Words) -> bool {
    &&& w.words.len() == WORDS
    &&& w.words[NMI as int] <= 1
    &&& stands_for(w.events, w.words[NMI as int] != 0, vectors(w.words))
    &&& forall|f: Event| #[trigger] w.events.contains(f) ==> f.source is Vmm
}

/// What hv plans an entry from, as #1078's `lemma_plan_injects_first` takes it: `nmi` and the
/// vectors that the words of `w` assert stand for its events, and `interrupt` is the highest of
/// those vectors.
pub open spec fn shows(w: Words, nmi: bool, interrupt: Option<u8>) -> bool {
    &&& stands_for(w.events, nmi, vectors(w.words))
    &&& highest(vectors(w.words), interrupt)
}

/// What a read of the words found, `nmi` and `interrupt`, goes no lower than any event of `w`'s: it
/// found the NMI, if `w` has it, and an external interrupt no lower than any of `w`'s.
pub open spec fn covers(w: Words, nmi: bool, interrupt: Option<u8>) -> bool {
    forall|f: Event| #[trigger]
        w.events.contains(f) ==> if f.vector == 2 {
            nmi
        } else {
            interrupt matches Some(x) && f.vector <= x as nat
        }
}

/// The words `w` have the events that a read of them found, `nmi` and `interrupt`: the NMI, if it
/// found it, and the external interrupt `interrupt`, if any.
pub open spec fn has(w: Words, nmi: bool, interrupt: Option<u8>) -> bool {
    &&& nmi ==> w.events.contains(Event { source: IrqSource::Vmm, vector: 2 })
    &&& interrupt matches Some(x) ==> x != 2 && w.events.contains(
        Event { source: IrqSource::Vmm, vector: x as nat },
    )
}

} // verus!
