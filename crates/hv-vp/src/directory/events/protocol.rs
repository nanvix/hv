// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A slot's event words, as a VerusSync tokenized state machine.
//!
//! `word` is each event word's value, whose token the word's atomic holds. `time` is the number of
//! writes so far, and `now` the words now, with the number of those writes that cleared bits and
//! the events that the words hold: the slot's ghost clock holds both. A write that sets an event's
//! bit adds the event, and one that clears bits drops every event whose bit it clears, so every
//! entry stands for its events (`spec::standing`). `history` records the words after each write,
//! by logical time, in a persistent map whose entries readers keep. Plain builds compile this
//! module too, with its ghost code erased, because the slot's fields name the tokens.

// The machine's module is named after it, and only ghost code reads the fields of its state.
#![allow(dead_code, non_snake_case)]

use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

use hv_spec::state::Event;

#[cfg(verus_only)]
use super::WORDS;
#[cfg(verus_only)]
use super::proofs::{lemma_standing_none, lemma_standing_set, lemma_standing_unset, lemma_within};
#[cfg(verus_only)]
use super::spec::{kept, place, standing};

verus! {

/// A slot's event words at one time, the number of writes until then that cleared bits, and the
/// events that the words hold.
pub struct Words {
    pub words: Seq<u64>,
    pub clears: nat,
    pub events: Set<Event>,
}

/// Every bit of `a` is in `b`.
pub open spec fn within(a: u64, b: u64) -> bool {
    a & !b == 0
}

/// `a` and `b` are event words, and each word of `a` is within the same word of `b`.
pub open spec fn grown(a: Seq<u64>, b: Seq<u64>) -> bool {
    &&& a.len() == WORDS
    &&& b.len() == WORDS
    &&& forall|i: int| 0 <= i < WORDS ==> within(#[trigger] a[i], b[i])
}

/// The words before any write: no event asserted.
pub open spec fn none() -> Words {
    Words { words: Seq::new(WORDS as nat, |i: int| 0u64), clears: 0, events: Set::empty() }
}

} // verus!

tokenized_state_machine! {
    EventProtocol {
        fields {
            /// Each event word's value.
            #[sharding(map)]
            pub word: Map<nat, u64>,

            /// The number of writes so far.
            #[sharding(variable)]
            pub time: nat,

            /// The words now, and the number of writes so far that cleared bits.
            #[sharding(variable)]
            pub now: Words,

            /// The words after each write, from logical time 0 on.
            #[sharding(persistent_map)]
            pub history: Map<nat, Words>,
        }

        init! {
            initialize() {
                init word = Map::new(Set::<nat>::range(0, WORDS as nat), |i: nat| 0u64);
                init time = 0;
                init now = none();
                init history = Map::empty().insert(0, none());
            }
        }

        // A write sets the bits of `bits` in word `i`, the place of event `e`, which joins the
        // events.
        transition! {
            set(i: nat, bits: u64, e: Event) {
                require e.vector < 256 && place(e.vector) == (i as int, bits);
                remove word -= [i => let w];
                add word += [i => w | bits];
                update time = pre.time + 1;
                update now = Words {
                    words: pre.now.words.update(i as int, w | bits),
                    clears: pre.now.clears,
                    events: pre.now.events.insert(e),
                };
                add history (union)= [pre.time + 1 => Words {
                    words: pre.now.words.update(i as int, w | bits),
                    clears: pre.now.clears,
                    events: pre.now.events.insert(e),
                }];
            }
        }

        // A write clears the bits of `bits` in word `i`, and every event whose place it clears
        // leaves.
        transition! {
            unset(i: nat, bits: u64) {
                remove word -= [i => let w];
                add word += [i => w & !bits];
                update time = pre.time + 1;
                update now = Words {
                    words: pre.now.words.update(i as int, w & !bits),
                    clears: pre.now.clears + 1,
                    events: kept(pre.now.events, i as int, bits),
                };
                add history (union)= [pre.time + 1 => Words {
                    words: pre.now.words.update(i as int, w & !bits),
                    clears: pre.now.clears + 1,
                    events: kept(pre.now.events, i as int, bits),
                }];
            }
        }

        // Word `i` holds what the words now hold.
        property! {
            current(i: nat) {
                have word >= [i => let w];
                assert i < WORDS && pre.now.words.len() == WORDS && pre.now.words[i as int] == w;
            }
        }

        // An entry of the history is from a time until now and stands for its events, and the
        // entry for now holds the words now.
        property! {
            latest(t: nat) {
                have history >= [t => let a];
                assert t <= pre.time && a.words.len() == WORDS && standing(a) && (t == pre.time
                    ==> a == pre.now);
            }
        }

        // Between two times, clearing writes only add up, and with none between them, bits only
        // joined the words.
        property! {
            only_grew(t1: nat, t2: nat) {
                have history >= [t1 => let a];
                have history >= [t2 => let b];
                require t1 <= t2;
                assert a.clears <= b.clears && (a.clears == b.clears ==> grown(a.words, b.words));
            }
        }

        /// There are `WORDS` words, and each word's token holds the word's value now.
        #[invariant]
        pub fn words(&self) -> bool {
            &&& self.now.words.len() == WORDS
            &&& self.word.dom() == Set::<nat>::range(0, WORDS as nat)
            &&& forall|i: nat| #[trigger] self.word.contains_key(i)
                ==> self.word[i] == self.now.words[i as int]
        }

        /// The history holds every time until now, and now's words.
        #[invariant]
        pub fn recorded(&self) -> bool {
            &&& forall|t: nat| #[trigger] self.history.contains_key(t) <==> t <= self.time
            &&& self.history[self.time] == self.now
            &&& forall|t: nat| #[trigger] self.history.contains_key(t)
                ==> self.history[t].words.len() == WORDS
        }

        /// Clearing writes only add up, and between two times with none, bits only joined the
        /// words.
        #[invariant]
        pub fn monotone(&self) -> bool {
            forall|t1: nat, t2: nat|
                #![trigger self.history[t1], self.history[t2]]
                t1 <= t2 <= self.time ==> {
                    &&& self.history[t1].clears <= self.history[t2].clears
                    &&& self.history[t1].clears == self.history[t2].clears ==> grown(
                        self.history[t1].words,
                        self.history[t2].words,
                    )
                }
        }

        /// Every entry of the history stands for its events.
        #[invariant]
        pub fn stands(&self) -> bool {
            forall|t: nat| #[trigger] self.history.contains_key(t) ==> standing(self.history[t])
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self) {
            broadcast use vstd::set_lib::range_set_properties;
            assert forall|i: int| 0 <= i < WORDS implies within(
                #[trigger] post.now.words[i],
                post.now.words[i],
            ) by {
                lemma_within(post.now.words[i], 0, 0);
            }
            lemma_standing_none();
        }

        #[inductive(set)]
        fn set_inductive(pre: Self, post: Self, i: nat, bits: u64, e: Event) {
            assert(pre.history.contains_key(pre.time));
            lemma_standing_set(pre.now, post.now, i as int, bits, e);
            assert forall|t: nat| #[trigger] post.history.contains_key(t) implies standing(
                post.history[t],
            ) by {
                if t < post.time {
                    assert(pre.history[t] == post.history[t]);
                }
            }
            assert forall|t1: nat, t2: nat| t1 <= t2 <= post.time implies {
                &&& post.history[t1].clears <= post.history[t2].clears
                &&& post.history[t1].clears == post.history[t2].clears ==> grown(
                    post.history[t1].words,
                    post.history[t2].words,
                )
            } by {
                if t2 < post.time {
                    assert(pre.history[t1] == post.history[t1]);
                    assert(pre.history[t2] == post.history[t2]);
                } else if t1 == t2 {
                    assert forall|j: int| 0 <= j < WORDS implies within(
                        #[trigger] post.now.words[j],
                        post.now.words[j],
                    ) by {
                        lemma_within(post.now.words[j], 0, 0);
                    }
                } else {
                    assert(pre.history[t1] == post.history[t1]);
                    assert(pre.history[pre.time] == pre.now);
                    if post.history[t1].clears == post.history[t2].clears {
                        assert forall|j: int| 0 <= j < WORDS implies within(
                            #[trigger] post.history[t1].words[j],
                            post.now.words[j],
                        ) by {
                            lemma_within(pre.history[t1].words[j], pre.now.words[j], bits);
                        }
                    }
                }
            }
        }

        #[inductive(unset)]
        fn unset_inductive(pre: Self, post: Self, i: nat, bits: u64) {
            assert(pre.history.contains_key(pre.time));
            lemma_standing_unset(pre.now, post.now, i as int, bits);
            assert forall|t: nat| #[trigger] post.history.contains_key(t) implies standing(
                post.history[t],
            ) by {
                if t < post.time {
                    assert(pre.history[t] == post.history[t]);
                }
            }
            assert forall|t1: nat, t2: nat| t1 <= t2 <= post.time implies {
                &&& post.history[t1].clears <= post.history[t2].clears
                &&& post.history[t1].clears == post.history[t2].clears ==> grown(
                    post.history[t1].words,
                    post.history[t2].words,
                )
            } by {
                if t2 < post.time {
                    assert(pre.history[t1] == post.history[t1]);
                    assert(pre.history[t2] == post.history[t2]);
                } else if t1 == t2 {
                    assert forall|j: int| 0 <= j < WORDS implies within(
                        #[trigger] post.now.words[j],
                        post.now.words[j],
                    ) by {
                        lemma_within(post.now.words[j], 0, 0);
                    }
                } else {
                    assert(pre.history[t1] == post.history[t1]);
                    assert(pre.history[pre.time] == pre.now);
                }
            }
        }
    }
}
