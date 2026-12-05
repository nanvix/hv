// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The events asserted for a VP, in its slot's event words, and their history in logical time
//! (T5).
//!
//! A slot keeps the events asserted for its VP in `WORDS` words: the NMI's, then the external
//! interrupts', vector `v` as bit `v % 64` of word `1 + v / 64`. Any CPU sets bits, the CPU that
//! dispatches the VP clears those of the event that it injects, and a VP's creation clears them
//! all. The words follow the `EventProtocol` state machine (`protocol`): each word's atomic holds
//! the word's token, and the slot's ghost clock holds the number of writes so far and the words
//! now, with how many of those writes cleared bits. Each write records the words after it in the
//! history, a persistent map from logical time, so a reader that keeps an entry knows the words at
//! that time for good. While no write clears bits, bits only join the words: a reader that reads
//! every word twice, and finds the same values, read them all as they were at one time between its
//! two reads.

use vstd::atomic_ghost::AtomicU64;
use vstd::atomic_with_ghost;
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
#[cfg(verus_only)]
use vstd::invariant::{create_open_invariant_credit, open_atomic_invariant_in_proof};
use vstd::prelude::*;
use vstd::tokens::InstanceId;

#[cfg(verus_only)]
use hv_virt::event::spec::highest;

#[cfg(verus_keep_ghost)]
mod proofs;
pub mod protocol;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use proofs::{lemma_highest, lemma_none};
use protocol::EventProtocol;
#[cfg(verus_only)]
use spec::vectors;

verus! {

/// The number of a slot's event words: the NMI's, then the external interrupts' four.
pub const WORDS: usize = 5;

/// The word that says whether an NMI is asserted: 1 if so, else 0.
pub const NMI: usize = 0;

/// The word that holds external interrupt `vector`, as its bit `vector % 64`.
pub fn vector_word(vector: u8) -> (i: usize)
    ensures
        i == 1 + vector / 64,
        NMI < i < WORDS,
{
    1 + (vector / 64) as usize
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

    /// The word, as one read finds it.
    fn get(&self) -> u64 {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(&self.value => load(); ghost g => {})
    }

    /// Sets the bits of `bits`, as one write that `clock` counts.
    fn set(&self, bits: u64, Tracked(clock): Tracked<&ClockInvariant>)
        requires
            clock.constant() == self.instance_id(),
            clock.namespace() == CLOCK,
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
                        g,
                        &mut time,
                        &mut now,
                    );
                    g = word;
                    ticks = (time, now, latest);
                });
            }
        );
    }

    /// Clears the bits of `bits`, as one write that `clock` counts.
    fn unset(&self, bits: u64, Tracked(clock): Tracked<&ClockInvariant>)
        requires
            clock.constant() == self.instance_id(),
            clock.namespace() == CLOCK,
    {
        proof {
            use_type_invariant(self);
        }
        let tracked credit = create_open_invariant_credit();
        atomic_with_ghost!(
            &self.value => fetch_and(!bits);
            ghost g => {
                open_atomic_invariant_in_proof!(credit => clock => ticks => {
                    let tracked (mut time, mut now, _) = ticks;
                    let tracked (Tracked(word), Tracked(latest)) = self.instance.borrow().unset(
                        self.index@,
                        bits,
                        g,
                        &mut time,
                        &mut now,
                    );
                    g = word;
                    ticks = (time, now, latest);
                });
            }
        );
    }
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

    /// The words of no event.
    pub(crate) fn new() -> Self {
        let tracked (
            Tracked(instance),
            Tracked(words),
            Tracked(time),
            Tracked(now),
            Tracked(history),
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
        EventWords { words, clock: Tracked(clock), instance: Tracked(instance) }
    }

    /// Word `i`, as one read finds it.
    pub fn get(&self, i: usize) -> u64
        requires
            i < WORDS,
    {
        self.words[i].get()
    }

    /// Sets the bits of `bits` in word `i`, as one write.
    pub fn set(&self, i: usize, bits: u64)
        requires
            i < WORDS,
    {
        proof {
            use_type_invariant(self);
        }
        self.words[i].set(bits, Tracked(self.clock.borrow()));
    }

    /// Clears the bits of `bits` in word `i`, as one write.
    pub fn unset(&self, i: usize, bits: u64)
        requires
            i < WORDS,
    {
        proof {
            use_type_invariant(self);
        }
        self.words[i].unset(bits, Tracked(self.clock.borrow()));
    }

    /// Clears every word, one write each.
    pub fn clear(&self) {
        let mut i: usize = 0;
        while i < WORDS
            invariant
                i <= WORDS,
            decreases WORDS - i,
        {
            self.unset(i, u64::MAX);
            i += 1;
        }
    }
}

} // verus!
