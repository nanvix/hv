// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The events asserted for a VP, in its slot's event words, and their history in logical time
//! (T5).
//!
//! A slot keeps the events asserted for its VP in `WORDS` words: the NMI's, then the external
//! interrupts', vector `v` as bit `v % 64` of word `1 + v / 64`. Two parties write the words, each
//! with a token of its own (`protocol`): the VP port, whose calls come from any CPU, under the
//! partition table's lock, and the CPU that dispatches the VP. Both set bits, the dispatch clears
//! those of the event that it injects, and a VP's creation clears them all. While the port owns
//! the VP's record, or the VP is parked shut, no dispatch writes, so the port knows what the words
//! hold (`EventWords::look`).
//!
//! The words follow the `EventProtocol` state machine: each word's atomic holds the word's token,
//! and the slot's ghost clock holds the number of writes so far and the words now, with how many of
//! those writes cleared bits, and the events that the words hold. Each write records the words
//! after it in the history, a persistent map from logical time, so a reader that keeps an entry
//! knows the words at that time for good. While no write clears bits, bits only join the words, and
//! none clears bits while a dispatch reads them, by the words' seal (`protocol`). So a dispatch that
//! reads every word twice, and finds the same values, read them all as they were at one time
//! between its two reads. A write that sets an event's bit adds the event, and one that clears bits
//! drops every event whose bit it clears, so the words at every time stand for the events then
//! (`spec::standing`), as hv-spec numbers them: the NMI as vector 2.

use vstd::atomic_ghost::AtomicU64;
use vstd::atomic_with_ghost;
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
#[cfg(verus_only)]
use vstd::invariant::{create_open_invariant_credit, open_atomic_invariant_in_proof};
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use hv_spec::state::Event;
#[cfg(verus_only)]
use hv_spec::state::IrqSource;
#[cfg(verus_only)]
use hv_virt::event::spec::highest;

#[cfg(verus_keep_ghost)]
pub(super) mod proofs;
pub mod protocol;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use proofs::{
    lemma_after_trans, lemma_cleared, lemma_collected, lemma_count_full, lemma_count_grown,
    lemma_events_grown, lemma_grown_same, lemma_grown_trans, lemma_highest, lemma_none, lemma_took,
    lemma_within_order,
};
use protocol::EventProtocol;
#[cfg(verus_only)]
use protocol::{Seal, grown, within};
#[cfg(verus_only)]
use spec::{
    ALL, after, collected, count, gave, next, place, quiet, standing, storable, took, vectors,
    with_cleared, with_set, with_stored,
};

verus! {

/// The number of a slot's event words: the NMI's, then the external interrupts' four.
pub const WORDS: usize = 5;

/// The word that says whether an NMI is asserted: 1 if so, else 0.
pub const NMI: usize = 0;

/// The most reads of every word that `EventWords::snapshot` makes: one more than the bits that
/// the words hold.
pub const COLLECTS: u64 = 64 * WORDS as u64 + 1;

/// An entry of a slot's history: the words at one logical time.
pub type Entry = EventProtocol::history;

/// The word that holds external interrupt `vector`, as its bit `vector % 64`.
pub fn vector_word(vector: u8) -> (i: usize)
    ensures
        i == 1 + vector / 64,
        NMI < i < WORDS,
{
    1 + (vector / 64) as usize
}

/// Where the words keep the events with vector `vector` (`spec::place`): word `NMI`'s bit for
/// vector 2, the NMI's, as hv-spec numbers events, and else bit `vector % 64` of
/// `vector_word(vector)`.
pub fn locate(vector: u8) -> (r: (usize, u64))
    ensures
        r.0 < WORDS,
        (r.0 as int, r.1) == place(vector as nat),
{
    if vector == 2 {
        (NMI, 1)
    } else {
        (vector_word(vector), 1u64 << (vector % 64))
    }
}

/// The namespace of a slot's clock, apart from its atomics' (`vstd::atomic_ghost::ATOMIC_NS`), as
/// each write opens both.
pub open spec const CLOCK: int = 1;

/// What a slot's clock holds: the number of writes so far, the words now, and the history's entry
/// for now.
pub type Clock = (EventProtocol::time, EventProtocol::now, EventProtocol::history);

/// A slot's clock holds its instance's tokens, and the history's entry for now holds the words
/// now.
pub struct Ticks;

impl InvariantPredicate<InstanceId, Clock> for Ticks {
    open spec fn inv(id: InstanceId, clock: Clock) -> bool {
        &&& clock.0.instance_id() == id
        &&& clock.1.instance_id() == id
        &&& clock.2.instance_id() == id
        &&& clock.2.key() == clock.0.value()
        &&& clock.2.value() == clock.1.value()
    }
}

/// A slot's clock.
type ClockInvariant = AtomicInvariant<InstanceId, Clock, Ticks>;

struct_with_invariants! {
    /// One of a slot's event words, whose atomic holds the word's token.
    struct EventWord {
        value: AtomicU64<_, EventProtocol::word, _>,
        // Only ghost code reads them, and plain builds erase ghost code.
        #[allow(dead_code)]
        instance: Tracked<EventProtocol::Instance>,
        #[allow(dead_code)]
        index: Ghost<nat>,
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        invariant on value with (instance, index) is (v: u64, g: EventProtocol::word) {
            &&& g.instance_id() == instance@.id()
            &&& g.key() == index@
            &&& g.value() == v
        }
    }
}

impl EventWord {
    closed spec fn instance_id(&self) -> InstanceId {
        self.instance@.id()
    }

    closed spec fn index(&self) -> nat {
        self.index@
    }

    /// The word, with token `token` for word `index` of `instance`, which holds 0.
    fn new(
        instance: Tracked<EventProtocol::Instance>,
        index: Ghost<nat>,
        token: Tracked<EventProtocol::word>,
    ) -> (w: Self)
        requires
            token@.instance_id() == instance@.id(),
            token@.key() == index@,
            token@.value() == 0,
        ensures
            w.instance_id() == instance@.id(),
            w.index() == index@,
    {
        EventWord { value: AtomicU64::new(Ghost((instance, index)), 0, token), instance, index }
    }

    /// Sets the bits of `bits`, the place of event `e`, which joins the words' events, as one write
    /// of the VP port's that `clock` counts and `mark` follows.
    fn set(
        &self,
        bits: u64,
        Ghost(e): Ghost<Event>,
        Tracked(clock): Tracked<&ClockInvariant>,
        Tracked(mark): Tracked<&mut EventProtocol::mark>,
    )
        requires
            clock.constant() == self.instance_id(),
            clock.namespace() == CLOCK,
            e.source is Vmm,
            e.vector < 256,
            place(e.vector) == (self.index() as int, bits),
            old(mark).instance_id() == self.instance_id(),
        ensures
            final(mark).instance_id() == self.instance_id(),
            final(mark).value() == with_set(old(mark).value(), self.index() as int, bits, e),
    {
        proof {
            use_type_invariant(self);
        }
        let tracked credit = create_open_invariant_credit();
        atomic_with_ghost!(
            &self.value => fetch_or(bits);
            ghost g => {
                open_atomic_invariant_in_proof!(credit => clock => ticks => {
                    let tracked (mut time, mut now, _) = ticks;
                    let tracked (Tracked(word), Tracked(latest)) = self.instance.borrow().set(
                        self.index@,
                        bits,
                        e,
                        g,
                        &mut time,
                        &mut now,
                        &mut *mark,
                    );
                    g = word;
                    ticks = (time, now, latest);
                });
            }
        );
    }

    /// Sets the bits of `bits`, the place of event `e`, which joins the words' events, as one write
    /// of a dispatch's that `clock` counts: the words' seal, `seal`, is open. Returns the history's
    /// entries for the words that the write found and left.
    fn give(
        &self,
        bits: u64,
        Ghost(e): Ghost<Event>,
        Tracked(clock): Tracked<&ClockInvariant>,
        Tracked(prev): Tracked<Option<Entry>>,
        Tracked(seal): Tracked<&EventProtocol::seal>,
    ) -> (r: Tracked<(Entry, Entry)>)
        requires
            clock.constant() == self.instance_id(),
            clock.namespace() == CLOCK,
            e.source is Vmm,
            e.vector < 256,
            place(e.vector) == (self.index() as int, bits),
            prev matches Some(p) ==> p.instance_id() == self.instance_id(),
            seal.instance_id() == self.instance_id(),
            seal.value() is Open,
        ensures
            r@.0.instance_id() == self.instance_id(),
            next(r@.0, r@.1),
            standing(r@.0.value()),
            standing(r@.1.value()),
            r@.0.value().clears == seal.value()->clears,
            r@.1.value() == with_set(r@.0.value(), self.index() as int, bits, e),
            prev matches Some(p) ==> after(p, r@.0),
    {
        proof {
            use_type_invariant(self);
        }
        let tracked credit = create_open_invariant_credit();
        let tracked mut seen: Option<(Entry, Entry)> = None;
        atomic_with_ghost!(
            &self.value => fetch_or(bits);
            ghost g => {
                open_atomic_invariant_in_proof!(credit => clock => ticks => {
                    let tracked (mut time, mut now, found) = ticks;
                    self.instance.borrow().latest(found.key(), &time, &now, &found);
                    self.instance.borrow().counted(&now, seal);
                    if prev is Some {
                        let tracked p = prev.tracked_unwrap();
                        self.instance.borrow().latest(p.key(), &time, &now, &p);
                        self.instance.borrow().only_grew(p.key(), found.key(), &p, &found);
                    }
                    let tracked (Tracked(word), Tracked(latest)) = self.instance.borrow().give(
                        self.index@,
                        bits,
                        e,
                        g,
                        &mut time,
                        &mut now,
                        seal,
                    );
                    self.instance.borrow().latest(latest.key(), &time, &now, &latest);
                    g = word;
                    seen = Some((found, latest));
                    ticks = (time, now, latest);
                });
            }
        );
        Tracked(seen.tracked_unwrap())
    }

    /// Makes the sealed word hold `v`, as one write of the VP port's that `clock` counts and `mark`
    /// follows: the events with places in the word leave, and the VMM's with `v`'s places join.
    fn store(
        &self,
        v: u64,
        Tracked(clock): Tracked<&ClockInvariant>,
        Tracked(mark): Tracked<&mut EventProtocol::mark>,
        Tracked(seal): Tracked<&EventProtocol::seal>,
    )
        requires
            clock.constant() == self.instance_id(),
            clock.namespace() == CLOCK,
            storable(self.index() as int, v),
            old(mark).instance_id() == self.instance_id(),
            seal.instance_id() == self.instance_id(),
            seal.value() is Shut,
        ensures
            final(mark).instance_id() == self.instance_id(),
            final(mark).value() == with_stored(old(mark).value(), self.index() as int, v),
    {
        proof {
            use_type_invariant(self);
        }
        let tracked credit = create_open_invariant_credit();
        atomic_with_ghost!(
            &self.value => store(v);
            ghost g => {
                open_atomic_invariant_in_proof!(credit => clock => ticks => {
                    let tracked (mut time, mut now, _) = ticks;
                    let tracked (Tracked(word), Tracked(latest)) = self.instance.borrow().store(
                        self.index@,
                        v,
                        g,
                        &mut time,
                        &mut now,
                        &mut *mark,
                        seal,
                    );
                    g = word;
                    ticks = (time, now, latest);
                });
            }
        );
    }

    /// The sealed word, which holds what the VP port's `mark` says.
    fn held(
        &self,
        Tracked(mark): Tracked<&EventProtocol::mark>,
        Tracked(seal): Tracked<&EventProtocol::seal>,
    ) -> (v: u64)
        requires
            mark.instance_id() == self.instance_id(),
            seal.instance_id() == self.instance_id(),
            seal.value() is Shut,
        ensures
            v == mark.value().words[self.index() as int],
    {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(
            &self.value => load();
            ghost g => {
                self.instance.borrow().marked_word(self.index@, &g, mark, seal);
            }
        )
    }

    /// Clears the bits of `bits`, as one write of a dispatch's that `clock` counts, and so does the
    /// words' seal, `seal`, which is open: every event whose place they clear leaves the words'
    /// events. Returns the history's entries for the words that the write found, which come after
    /// `prev`, and left.
    fn unset(
        &self,
        bits: u64,
        Tracked(clock): Tracked<&ClockInvariant>,
        Tracked(prev): Tracked<Entry>,
        Tracked(seal): Tracked<&mut EventProtocol::seal>,
    ) -> (r: Tracked<(Entry, Entry)>)
        requires
            clock.constant() == self.instance_id(),
            clock.namespace() == CLOCK,
            prev.instance_id() == self.instance_id(),
            old(seal).instance_id() == self.instance_id(),
            old(seal).value() is Open,
        ensures
            final(seal).instance_id() == self.instance_id(),
            final(seal).value() == (Seal::Open { clears: old(seal).value()->clears + 1 }),
            after(prev, r@.0),
            next(r@.0, r@.1),
            standing(r@.0.value()),
            standing(r@.1.value()),
            r@.0.value().clears == old(seal).value()->clears,
            r@.1.value() == with_cleared(r@.0.value(), self.index() as int, bits),
    {
        proof {
            use_type_invariant(self);
        }
        let tracked credit = create_open_invariant_credit();
        let tracked mut seen: Option<(Entry, Entry)> = None;
        atomic_with_ghost!(
            &self.value => fetch_and(!bits);
            ghost g => {
                open_atomic_invariant_in_proof!(credit => clock => ticks => {
                    let tracked (mut time, mut now, found) = ticks;
                    self.instance.borrow().latest(found.key(), &time, &now, &found);
                    self.instance.borrow().latest(prev.key(), &time, &now, &prev);
                    self.instance.borrow().only_grew(prev.key(), found.key(), &prev, &found);
                    self.instance.borrow().counted(&now, &*seal);
                    let tracked (Tracked(word), Tracked(latest)) = self.instance.borrow().unset(
                        self.index@,
                        bits,
                        g,
                        &mut time,
                        &mut now,
                        &mut *seal,
                    );
                    self.instance.borrow().latest(latest.key(), &time, &now, &latest);
                    g = word;
                    seen = Some((found, latest));
                    ticks = (time, now, latest);
                });
            }
        );
        Tracked(seen.tracked_unwrap())
    }

    /// The word, as one read finds it, with the history's entry for the time of the read, which
    /// comes after `prev`, if any, and stands for its events: `clock` counts the writes. The words'
    /// seal, `seal`, is open, so the entry has the seal's count of the writes that cleared bits.
    fn read(
        &self,
        Tracked(clock): Tracked<&ClockInvariant>,
        Tracked(prev): Tracked<Option<Entry>>,
        Tracked(seal): Tracked<&EventProtocol::seal>,
    ) -> (r: (u64, Tracked<Entry>))
        requires
            clock.constant() == self.instance_id(),
            clock.namespace() == CLOCK,
            prev matches Some(p) ==> p.instance_id() == self.instance_id(),
            seal.instance_id() == self.instance_id(),
            seal.value() is Open,
        ensures
            r.1@.instance_id() == self.instance_id(),
            r.1@.value().clears == seal.value()->clears,
            r.1@.value().words.len() == WORDS,
            r.1@.value().words[self.index() as int] == r.0,
            standing(r.1@.value()),
            prev matches Some(p) ==> after(p, r.1@),
    {
        proof {
            use_type_invariant(self);
        }
        let tracked credit = create_open_invariant_credit();
        let tracked mut seen: Option<Entry> = None;
        let value =
            atomic_with_ghost!(
            &self.value => load();
            returning value;
            ghost g => {
                open_atomic_invariant_in_proof!(credit => clock => ticks => {
                    let tracked (time, now, latest) = ticks;
                    self.instance.borrow().current(self.index@, &g, &now);
                    self.instance.borrow().latest(latest.key(), &time, &now, &latest);
                    self.instance.borrow().counted(&now, seal);
                    if prev is Some {
                        let tracked p = prev.tracked_unwrap();
                        self.instance.borrow().latest(p.key(), &time, &now, &p);
                        self.instance.borrow().only_grew(p.key(), latest.key(), &p, &latest);
                    }
                    seen = Some(latest);
                    ticks = (time, now, latest);
                });
            }
        );
        (value, Tracked(seen.tracked_unwrap()))
    }
}

/// Two reads of every word found the same values.
fn same(a: &[u64; WORDS], b: &[u64; WORDS]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    proof {
        if a@[0] == b@[0] && a@[1] == b@[1] && a@[2] == b@[2] && a@[3] == b@[3] && a@[4] == b@[4] {
            assert forall|i: int| 0 <= i < WORDS implies a@[i] == b@[i] by {
                assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
            }
            assert(a@ =~= b@);
        }
    }
    a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3] && a[4] == b[4]
}

/// The highest external interrupt that the words `words` assert, if any.
pub fn interrupt(words: &[u64; WORDS]) -> (r: Option<u8>)
    ensures
        highest(vectors(words@), r),
{
    let mut i: usize = WORDS;
    while i > 1
        invariant
            1 <= i <= WORDS,
            forall|j: int| i <= j < WORDS ==> words@[j] == 0,
        decreases i,
    {
        i -= 1;
        let bits = words[i];
        if bits != 0 {
            proof {
                vstd::std_specs::bits::axiom_u64_leading_zeros(bits);
            }
            let v = ((i - 1) * 64 + 63 - bits.leading_zeros() as usize) as u8;
            proof {
                lemma_highest(words@, i as int, v);
            }
            return Some(v);
        }
    }
    proof {
        lemma_none(words@);
    }
    None
}

/// A slot's event words, and its clock.
pub struct EventWords {
    words: [EventWord; WORDS],
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    clock: Tracked<ClockInvariant>,
    #[allow(dead_code)]
    instance: Tracked<EventProtocol::Instance>,
}

impl EventWords {
    /// Each word, and the clock, are of the words' instance, and word `i` is the protocol's word
    /// `i`.
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& forall|i: int|
            0 <= i < WORDS ==> #[trigger] self.words[i].instance_id() == self.instance@.id()
        &&& forall|i: int| 0 <= i < WORDS ==> #[trigger] self.words[i].index() == i
        &&& self.clock@.constant() == self.instance@.id()
        &&& self.clock@.namespace() == CLOCK
    }

    /// The words of no event, with the VP port's mark of them, and their seal.
    pub(crate) fn new() -> (r: (Self, Tracked<EventProtocol::mark>, Tracked<EventProtocol::seal>))
        ensures
            r.1@.instance_id() == r.0.instance_id(),
            r.2@.instance_id() == r.0.instance_id(),
    {
        let tracked (
            Tracked(instance),
            Tracked(words),
            Tracked(time),
            Tracked(now),
            Tracked(history),
            Tracked(mark),
            Tracked(seal),
        ) = EventProtocol::Instance::initialize();
        proof {
            broadcast use vstd::set_lib::range_set_properties;

        }
        let tracked mut words = words;
        let tracked mut history = history;
        let tracked latest = history.remove(0);
        let tracked clock = AtomicInvariant::new(instance.id(), (time, now, latest), CLOCK);
        let tracked t0 = words.remove(0);
        let tracked t1 = words.remove(1);
        let tracked t2 = words.remove(2);
        let tracked t3 = words.remove(3);
        let tracked t4 = words.remove(4);
        let words = [
            EventWord::new(Tracked(instance.clone()), Ghost(0), Tracked(t0)),
            EventWord::new(Tracked(instance.clone()), Ghost(1), Tracked(t1)),
            EventWord::new(Tracked(instance.clone()), Ghost(2), Tracked(t2)),
            EventWord::new(Tracked(instance.clone()), Ghost(3), Tracked(t3)),
            EventWord::new(Tracked(instance.clone()), Ghost(4), Tracked(t4)),
        ];
        proof {
            assert forall|i: int| 0 <= i < WORDS implies #[trigger] words[i].index() == i
                && words[i].instance_id() == instance.id() by {
                if i == 0 {
                } else if i == 1 {
                } else if i == 2 {
                } else if i == 3 {
                } else {
                }
            }
        }
        let words = EventWords { words, clock: Tracked(clock), instance: Tracked(instance) };
        (words, Tracked(mark), Tracked(seal))
    }

    /// The words' protocol instance.
    pub closed spec fn instance_id(&self) -> InstanceId {
        self.instance@.id()
    }

    /// Sets the bits of `bits` in word `i`, the place of vector `v`, as one write of the VP port's,
    /// which `mark` follows: the VMM's event with that vector joins the words' events, as in v0 a
    /// stage A child's events come from its VMM alone.
    pub fn set(
        &self,
        i: usize,
        bits: u64,
        Ghost(v): Ghost<nat>,
        Tracked(mark): Tracked<&mut EventProtocol::mark>,
    )
        requires
            i < WORDS,
            v < 256,
            place(v) == (i as int, bits),
            old(mark).instance_id() == self.instance_id(),
        ensures
            final(mark).instance_id() == self.instance_id(),
            final(mark).value() == with_set(
                old(mark).value(),
                i as int,
                bits,
                Event { source: IrqSource::Vmm, vector: v },
            ),
    {
        proof {
            use_type_invariant(self);
        }
        self.words[i].set(
            bits,
            Ghost(Event { source: IrqSource::Vmm, vector: v }),
            Tracked(self.clock.borrow()),
            Tracked(mark),
        );
    }

    /// As `set`, but a dispatch's write, for which the words' seal, `seal`, is open. Returns the
    /// history's entries for the words that it found, which come after `prev`, if any, and left
    /// (`gave`).
    pub fn give(
        &self,
        i: usize,
        bits: u64,
        Ghost(v): Ghost<nat>,
        prev: Tracked<Option<Entry>>,
        Tracked(seal): Tracked<&EventProtocol::seal>,
    ) -> (r: Tracked<(Entry, Entry)>)
        requires
            i < WORDS,
            v < 256,
            place(v) == (i as int, bits),
            prev@ matches Some(p) ==> p.instance_id() == self.instance_id(),
            seal.instance_id() == self.instance_id(),
            seal.value() is Open,
        ensures
            r@.0.instance_id() == self.instance_id(),
            r@.0.value().clears == seal.value()->clears,
            r@.1.value().clears == seal.value()->clears,
            gave(r@.0, r@.1, v),
            prev@ matches Some(p) ==> after(p, r@.0),
    {
        proof {
            use_type_invariant(self);
        }
        self.words[i].give(
            bits,
            Ghost(Event { source: IrqSource::Vmm, vector: v }),
            Tracked(self.clock.borrow()),
            prev,
            Tracked(seal),
        )
    }

    /// Clears the bits of `bits` in word `i`, the place of vector `v`, as one write of a dispatch's,
    /// for which the words' seal, `seal`, is open, and which it counts: every event with the vector
    /// leaves the words' events. Returns the history's entries for the words that it found and left
    /// (`took`). If the seal had counted no more than `prev`, the words that it found still held
    /// every event of `prev`'s.
    pub fn unset(
        &self,
        i: usize,
        bits: u64,
        Ghost(v): Ghost<nat>,
        Tracked(prev): Tracked<Entry>,
        Tracked(seal): Tracked<&mut EventProtocol::seal>,
    ) -> (r: Tracked<(Entry, Entry)>)
        requires
            i < WORDS,
            v < 256,
            place(v) == (i as int, bits),
            prev.instance_id() == self.instance_id(),
            standing(prev.value()),
            old(seal).instance_id() == self.instance_id(),
            old(seal).value() is Open,
        ensures
            final(seal).instance_id() == self.instance_id(),
            final(seal).value() == (Seal::Open { clears: old(seal).value()->clears + 1 }),
            r@.0.instance_id() == self.instance_id(),
            took(r@.0, r@.1, v),
            r@.1.value().clears == final(seal).value()->clears,
            prev.value().clears == old(seal).value()->clears ==> prev.value().events.subset_of(
                r@.0.value().events,
            ),
    {
        proof {
            use_type_invariant(self);
        }
        let r = self.words[i].unset(
            bits,
            Tracked(self.clock.borrow()),
            Tracked(prev),
            Tracked(&mut *seal),
        );
        proof {
            lemma_took(r@.0.value(), v);
            if quiet(prev, r@.0) {
                lemma_events_grown(prev.value(), r@.0.value());
            }
        }
        r
    }

    /// Seals the words with `seal`, and marks them with the VP port's `mark` as they are now: until
    /// the seal's holder unseals them, only the port writes them, and the mark follows its writes.
    /// It reads and writes no word.
    pub fn look(
        &self,
        Tracked(mark): Tracked<&mut EventProtocol::mark>,
        Tracked(seal): Tracked<&mut EventProtocol::seal>,
    )
        requires
            old(mark).instance_id() == self.instance_id(),
            old(seal).instance_id() == self.instance_id(),
        ensures
            final(mark).instance_id() == self.instance_id(),
            final(seal).instance_id() == self.instance_id(),
            final(seal).value() is Shut,
            standing(final(mark).value()),
    {
        proof {
            use_type_invariant(self);
        }
        let tracked credit = create_open_invariant_credit();
        proof {
            let tracked clock = self.clock.borrow();
            open_atomic_invariant_in_proof!(credit => clock => ticks => {
                let tracked (time, now, latest) = ticks;
                self.instance.borrow().look(&now, &mut *mark, &mut *seal);
                ticks = (time, now, latest);
            });
            self.instance.borrow().marked_stands(&*mark, &*seal);
        }
    }

    /// Unseals the words with `seal`, for a dispatch's writes.
    pub fn unseal(&self, Tracked(seal): Tracked<&mut EventProtocol::seal>)
        requires
            old(seal).instance_id() == self.instance_id(),
        ensures
            final(seal).instance_id() == self.instance_id(),
            final(seal).value() is Open,
    {
        proof {
            use_type_invariant(self);
        }
        let tracked credit = create_open_invariant_credit();
        proof {
            let tracked clock = self.clock.borrow();
            open_atomic_invariant_in_proof!(credit => clock => ticks => {
                let tracked (time, now, latest) = ticks;
                self.instance.borrow().unseal(&now, &mut *seal);
                ticks = (time, now, latest);
            });
        }
    }

    /// Makes sealed word `i` hold `v`, as one write of the VP port's, which `mark` follows: the
    /// events with places in the word leave, and the VMM's with the places that `v` has join.
    pub fn store(
        &self,
        i: usize,
        v: u64,
        Tracked(mark): Tracked<&mut EventProtocol::mark>,
        Tracked(seal): Tracked<&EventProtocol::seal>,
    )
        requires
            i < WORDS,
            storable(i as int, v),
            old(mark).instance_id() == self.instance_id(),
            seal.instance_id() == self.instance_id(),
            seal.value() is Shut,
        ensures
            final(mark).instance_id() == self.instance_id(),
            final(mark).value() == with_stored(old(mark).value(), i as int, v),
    {
        proof {
            use_type_invariant(self);
        }
        self.words[i].store(v, Tracked(self.clock.borrow()), Tracked(mark), Tracked(seal));
    }

    /// Makes the sealed words hold no event, one write of the VP port's each, which `mark` follows.
    pub fn clear(
        &self,
        Tracked(mark): Tracked<&mut EventProtocol::mark>,
        Tracked(seal): Tracked<&EventProtocol::seal>,
    )
        requires
            old(mark).instance_id() == self.instance_id(),
            seal.instance_id() == self.instance_id(),
            seal.value() is Shut,
        ensures
            final(mark).instance_id() == self.instance_id(),
            final(mark).value().events == Set::<Event>::empty(),
    {
        proof {
            use_type_invariant(self);
            self.instance.borrow().marked_stands(&*mark, seal);
        }
        let mut i: usize = 0;
        while i < WORDS
            invariant
                i <= WORDS,
                self.wf(),
                mark.instance_id() == self.instance_id(),
                seal.instance_id() == self.instance_id(),
                seal.value() is Shut,
                forall|e: Event| #[trigger]
                    mark.value().events.contains(e) ==> i <= place(e.vector).0 < WORDS,
            decreases WORDS - i,
        {
            proof {
                assert(0u64 & 4 == 0) by (bit_vector);
                lemma_cleared(mark.value(), i as int);
            }
            self.words[i].store(0, Tracked(self.clock.borrow()), Tracked(mark), Tracked(seal));
            i += 1;
        }
        proof {
            assert(mark.value().events =~= Set::<Event>::empty());
        }
    }

    /// What the sealed words hold, which the VP port's `mark` says too: the port knows the events
    /// that they stand for.
    pub fn held(
        &self,
        Tracked(mark): Tracked<&EventProtocol::mark>,
        Tracked(seal): Tracked<&EventProtocol::seal>,
    ) -> (words: [u64; WORDS])
        requires
            mark.instance_id() == self.instance_id(),
            seal.instance_id() == self.instance_id(),
            seal.value() is Shut,
        ensures
            words@ == mark.value().words,
            standing(mark.value()),
    {
        proof {
            use_type_invariant(self);
        }
        let v0 = self.words[0].held(Tracked(mark), Tracked(seal));
        let v1 = self.words[1].held(Tracked(mark), Tracked(seal));
        let v2 = self.words[2].held(Tracked(mark), Tracked(seal));
        let v3 = self.words[3].held(Tracked(mark), Tracked(seal));
        let v4 = self.words[4].held(Tracked(mark), Tracked(seal));
        let words = [v0, v1, v2, v3, v4];
        proof {
            self.instance.borrow().marked_stands(mark, seal);
            assert(words@ =~= mark.value().words);
        }
        words
    }

    /// Reads every word once, in order, after the history's entry `prev`, if any: the values that
    /// it found, and the entries for its first and last reads, which stand for their events.
    fn collect(
        &self,
        prev: Tracked<Option<Entry>>,
        Tracked(seal): Tracked<&EventProtocol::seal>,
    ) -> (r: ([u64; WORDS], Tracked<(Entry, Entry)>))
        requires
            prev@ matches Some(p) ==> p.instance_id() == self.instance_id(),
            seal.instance_id() == self.instance_id(),
            seal.value() is Open,
        ensures
            r.1@.0.instance_id() == self.instance_id(),
            r.1@.1.instance_id() == self.instance_id(),
            r.1@.0.value().clears == seal.value()->clears,
            r.1@.1.value().clears == seal.value()->clears,
            collected(r.0@, r.1@.0, r.1@.1),
            standing(r.1@.0.value()),
            standing(r.1@.1.value()),
            prev@ matches Some(p) ==> after(p, r.1@.0),
            after(r.1@.0, r.1@.1),
    {
        proof {
            use_type_invariant(self);
        }
        let (v0, Tracked(e0)) = self.words[0].read(
            Tracked(self.clock.borrow()),
            prev,
            Tracked(seal),
        );
        let (v1, Tracked(e1)) = self.words[1].read(
            Tracked(self.clock.borrow()),
            Tracked(Some(e0)),
            Tracked(seal),
        );
        let (v2, Tracked(e2)) = self.words[2].read(
            Tracked(self.clock.borrow()),
            Tracked(Some(e1)),
            Tracked(seal),
        );
        let (v3, Tracked(e3)) = self.words[3].read(
            Tracked(self.clock.borrow()),
            Tracked(Some(e2)),
            Tracked(seal),
        );
        let (v4, Tracked(e4)) = self.words[4].read(
            Tracked(self.clock.borrow()),
            Tracked(Some(e3)),
            Tracked(seal),
        );
        let values = [v0, v1, v2, v3, v4];
        proof {
            assert(values@[0] == v0 && values@[1] == v1 && values@[2] == v2 && values@[3] == v3
                && values@[4] == v4);
            lemma_collected(e0, e1, e2, e3, e4, values@);
            lemma_after_trans(e0, e1, e2);
            lemma_after_trans(e0, e2, e3);
            lemma_after_trans(e0, e3, e4);
        }
        (values, Tracked((e0, e4)))
    }

    /// The words as they all were at one time, after the history's entry `prev`, if any, which it
    /// reads every word at least twice to find: the values, and the history's entry for that time,
    /// which stands for its events. Other CPUs set bits while it reads, so it reads every word again
    /// until two reads agree. No write clears bits meanwhile, as the words' seal, `seal`, is open,
    /// and only its holder clears any: so a read that differs from the one before found more bits,
    /// and if `COLLECTS` reads come to pass, the words hold every bit.
    pub fn snapshot(
        &self,
        prev: Tracked<Option<Entry>>,
        Tracked(seal): Tracked<&EventProtocol::seal>,
    ) -> (r: ([u64; WORDS], Tracked<Entry>))
        requires
            prev@ matches Some(p) ==> p.instance_id() == self.instance_id(),
            seal.instance_id() == self.instance_id(),
            seal.value() is Open,
        ensures
            r.1@.instance_id() == self.instance_id(),
            standing(r.1@.value()),
            r.1@.value().words == r.0@,
            r.1@.value().clears == seal.value()->clears,
            prev@ matches Some(p) ==> after(p, r.1@),
    {
        let ghost first = prev@;
        let (mut last, Tracked(ends)) = self.collect(prev, Tracked(seal));
        let tracked mut end = ends.1;
        proof {
            if let Some(p) = first {
                lemma_after_trans(p, ends.0, end);
            }
        }
        let mut k: u64 = 1;
        while k < COLLECTS
            invariant
                1 <= k <= COLLECTS,
                seal.instance_id() == self.instance_id(),
                seal.value() is Open,
                end.instance_id() == self.instance_id(),
                end.value().clears == seal.value()->clears,
                standing(end.value()),
                grown(last@, end.value().words),
                count(last@) >= k - 1,
                first == prev@,
                first matches Some(p) ==> after(p, end),
            decreases COLLECTS - k,
        {
            let (next, Tracked(ends)) = self.collect(Tracked(Some(end)), Tracked(seal));
            proof {
                // The words only gained bits from the last read to the next.
                lemma_grown_trans(end.value().words, ends.0.value().words, next@);
                lemma_grown_trans(last@, end.value().words, next@);
            }
            if same(&next, &last) {
                proof {
                    lemma_grown_same(last@, end.value().words);
                }
                return (last, Tracked(end));
            }
            proof {
                lemma_count_grown(last@, next@);
                lemma_after_trans(end, ends.0, ends.1);
                if let Some(p) = first {
                    lemma_after_trans(p, end, ends.1);
                }
                end = ends.1;
            }
            last = next;
            k += 1;
        }
        proof {
            lemma_count_full(last@);
            assert forall|i: int| 0 <= i < WORDS implies within(
                #[trigger] end.value().words[i],
                last@[i],
            ) by {
                lemma_within_order(end.value().words[i], ALL, ALL);
            }
            lemma_grown_same(last@, end.value().words);
        }
        (last, Tracked(end))
    }

    /// Reads every word once, after the history's entry `prev`, as a second look at the words that
    /// a write left as `prev`: the values, and the entry for the last read, whose words hold them.
    /// No write clears bits meanwhile, as the words' seal, `seal`, is open, so if none did since
    /// `prev`, the values hold its words too, and so does the last read's entry.
    pub fn reread(&self, prev: Tracked<Entry>, Tracked(seal): Tracked<&EventProtocol::seal>) -> (r:
        ([u64; WORDS], Tracked<Entry>))
        requires
            prev@.instance_id() == self.instance_id(),
            seal.instance_id() == self.instance_id(),
            seal.value() is Open,
        ensures
            r.1@.instance_id() == self.instance_id(),
            standing(r.1@.value()),
            r.1@.value().clears == seal.value()->clears,
            grown(r.0@, r.1@.value().words),
            prev@.value().clears == seal.value()->clears ==> grown(prev@.value().words, r.0@)
                && grown(prev@.value().words, r.1@.value().words),
    {
        let ghost p = prev@;
        let Tracked(prev) = prev;
        let (values, Tracked(ends)) = self.collect(Tracked(Some(prev)), Tracked(seal));
        proof {
            if p.value().clears == seal.value()->clears {
                lemma_grown_trans(p.value().words, ends.0.value().words, values@);
                lemma_grown_trans(p.value().words, values@, ends.1.value().words);
            }
        }
        (values, Tracked(ends.1))
    }
}

} // verus!
