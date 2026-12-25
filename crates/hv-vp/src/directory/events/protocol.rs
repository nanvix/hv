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
//!
//! Two parties write the words, each with a token of its own:
//! - the VP port, under the partition table's lock, asserts events (`set`) with the `mark`, which
//!   follows its writes, whether the seal is shut or open;
//! - the owner of the VP's record writes with the `seal`: a dispatch while it's open, which
//!   takes the event that it injects (`unset`), and asserts the run page's (`give`), and the VP
//!   port while it's shut, which replaces words (`store`).
//!
//! As the port takes a VP's record, it looks at the words (`look`): the mark takes them, and the
//! seal is shut. From then on, until the record's owner opens it (`unseal`), only the port writes,
//! so the mark is the words (`marked`), and the port knows what they hold.
//!
//! An open seal has the number of writes so far that cleared bits. By that count, a dispatch knows
//! that no write cleared bits between two of its reads (`spec::quiet`):
//! - **Who opens the seal.** A slot has one. The owner of the VP's record has it, or the slot's
//!   word while there's no owner. Opening it needs the seal itself, so no one but the owner can. A
//!   dispatch does, for its run (`Slot::take_unsealed`).
//! - **Who clears bits.** Two writes do, and both need the seal: `store` needs it shut, and `unset`
//!   needs it open. So while a dispatch has it open, no other CPU can clear a bit. All that another
//!   CPU can do is to assert events (`set`), which sets bits.
//! - **Why the seal's count is right.** The words count both of these writes (`Words::clears`). The
//!   seal takes their count as it opens, so shutting it and opening it again hides no write, and
//!   each `unset` adds one to both counts. So the two are the same for as long as the seal is open
//!   (`counts`).
//!
//! So the history's entry for a read under the open seal has the seal's count (`counted`). If the
//! dispatch cleared nothing between two reads, their entries have the same count, and then bits
//! only joined the words from one to the other (`only_grew`).

// The machine's module is named after it, and only ghost code reads the fields of its state.
#![allow(dead_code, non_snake_case)]

use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

use hv_spec::state::Event;

#[cfg(verus_only)]
use super::WORDS;
#[cfg(verus_only)]
use super::proofs::{
    lemma_grown_set, lemma_recorded, lemma_standing_none, lemma_standing_set, lemma_standing_store,
    lemma_standing_unset, lemma_within,
};
#[cfg(verus_only)]
use super::spec::{place, standing, storable, with_cleared, with_set, with_stored};

verus! {

/// A slot's event words at one time, the number of writes until then that cleared bits, and the
/// events that the words hold.
pub struct Words {
    pub words: Seq<u64>,
    pub clears: nat,
    pub events: Set<Event>,
}

/// The seal of a slot's event words, of which there's one. While it's shut, only the VP port writes
/// the words. While it's open, only its holder can clear bits, and `clears` is the number of writes
/// so far that did, which is the words' own count (`Words::clears`).
pub enum Seal {
    Shut,
    Open { clears: nat },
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

/// In history `h` until time `time`, clearing writes only add up, and between two times with none,
/// bits only joined the words.
pub open spec fn ordered(h: Map<nat, Words>, time: nat) -> bool {
    forall|t1: nat, t2: nat|
        #![trigger h[t1], h[t2]]
        t1 <= t2 <= time ==> {
            &&& h[t1].clears <= h[t2].clears
            &&& h[t1].clears == h[t2].clears ==> grown(h[t1].words, h[t2].words)
        }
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

            /// The words as the VP port last looked at them, with its own writes since. The port
            /// keeps it for as long as the slot has a VP.
            #[sharding(variable)]
            pub mark: Words,

            /// The words' seal. The owner of the VP's record carries it, a claim or the token of a
            /// VP that's parked shut, and the slot's word while no one owns the record.
            #[sharding(variable)]
            pub seal: Seal,
        }

        init! {
            initialize() {
                init word = Map::new(Set::<nat>::range(0, WORDS as nat), |i: nat| 0u64);
                init time = 0;
                init now = none();
                init history = Map::empty().insert(0, none());
                init mark = none();
                init seal = Seal::Shut;
            }
        }

        // The VP port's write sets the bits of `bits` in word `i`, the place of event `e`, which
        // joins the events, and the mark's.
        transition! {
            set(i: nat, bits: u64, e: Event) {
                require e.source is Vmm && e.vector < 256 && place(e.vector) == (i as int, bits);
                remove word -= [i => let w];
                add word += [i => w | bits];
                update time = pre.time + 1;
                update now = with_set(pre.now, i as int, bits, e);
                update mark = with_set(pre.mark, i as int, bits, e);
                add history (union)= [pre.time + 1 => with_set(pre.now, i as int, bits, e)];
            }
        }

        // A dispatch's write sets the bits of `bits` in word `i`, the place of event `e`, which
        // joins the events.
        transition! {
            give(i: nat, bits: u64, e: Event) {
                require pre.seal is Open;
                require e.source is Vmm && e.vector < 256 && place(e.vector) == (i as int, bits);
                remove word -= [i => let w];
                add word += [i => w | bits];
                update time = pre.time + 1;
                update now = with_set(pre.now, i as int, bits, e);
                add history (union)= [pre.time + 1 => with_set(pre.now, i as int, bits, e)];
            }
        }

        // A dispatch's write clears the bits of `bits` in word `i`, and every event whose place it
        // clears leaves. The words count it (`with_cleared`), and so does their seal.
        transition! {
            unset(i: nat, bits: u64) {
                require pre.seal is Open;
                update seal = Seal::Open { clears: pre.seal->clears + 1 };
                remove word -= [i => let w];
                add word += [i => w & !bits];
                update time = pre.time + 1;
                update now = with_cleared(pre.now, i as int, bits);
                add history (union)= [pre.time + 1 => with_cleared(pre.now, i as int, bits)];
            }
        }

        // The VP port's write makes sealed word `i` hold `v`: the events whose places the word has
        // leave, and the VMM's with the places that `v` has join. The words count it as a write
        // that clears bits (`with_stored`).
        transition! {
            store(i: nat, v: u64) {
                require pre.seal is Shut;
                require storable(i as int, v);
                remove word -= [i => let _w];
                add word += [i => v];
                update time = pre.time + 1;
                update now = with_stored(pre.now, i as int, v);
                update mark = with_stored(pre.mark, i as int, v);
                add history (union)= [pre.time + 1 => with_stored(pre.now, i as int, v)];
            }
        }

        // The VP port, which owns the VP's record, marks the words as they are now, and seals them.
        transition! {
            look() {
                update mark = pre.now;
                update seal = Seal::Shut;
            }
        }

        // The owner of the VP's record unseals the words, for its writes. The seal takes the number
        // of writes until now that cleared bits, and counts on from there.
        transition! {
            unseal() {
                update seal = Seal::Open { clears: pre.now.clears };
            }
        }

        // While the words are open, their seal counts the writes so far that cleared bits.
        property! {
            counted() {
                require pre.seal is Open;
                assert pre.now.clears == pre.seal->clears;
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

        // Sealed word `i` holds what the port's mark says.
        property! {
            marked_word(i: nat) {
                have word >= [i => let w];
                require pre.seal is Shut;
                assert i < WORDS && pre.mark.words[i as int] == w;
            }
        }

        // While the words are sealed, the port's mark stands for its events.
        property! {
            marked_stands() {
                require pre.seal is Shut;
                assert standing(pre.mark) by {
                    assert(pre.history.contains_key(pre.time));
                };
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
            ordered(self.history, self.time)
        }

        /// Every entry of the history stands for its events.
        #[invariant]
        pub fn stands(&self) -> bool {
            forall|t: nat| #[trigger] self.history.contains_key(t) ==> standing(self.history[t])
        }

        /// Sealed words are as the port's mark says.
        #[invariant]
        pub fn marked(&self) -> bool {
            self.seal is Shut ==> self.mark == self.now
        }

        /// An open seal counts the writes so far that cleared bits.
        #[invariant]
        pub fn counts(&self) -> bool {
            self.seal is Open ==> self.seal->clears == self.now.clears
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
            lemma_grown_set(pre.now.words, i as int, bits);
            lemma_recorded(pre.history, post.history, pre.time);
        }

        #[inductive(give)]
        fn give_inductive(pre: Self, post: Self, i: nat, bits: u64, e: Event) {
            assert(pre.history.contains_key(pre.time));
            lemma_standing_set(pre.now, post.now, i as int, bits, e);
            lemma_grown_set(pre.now.words, i as int, bits);
            lemma_recorded(pre.history, post.history, pre.time);
        }

        #[inductive(unset)]
        fn unset_inductive(pre: Self, post: Self, i: nat, bits: u64) {
            assert(pre.history.contains_key(pre.time));
            lemma_standing_unset(pre.now, post.now, i as int, bits);
            lemma_recorded(pre.history, post.history, pre.time);
        }

        #[inductive(store)]
        fn store_inductive(pre: Self, post: Self, i: nat, v: u64) {
            assert(pre.history.contains_key(pre.time));
            lemma_standing_store(pre.now, post.now, i as int, v);
            lemma_recorded(pre.history, post.history, pre.time);
        }

        #[inductive(look)]
        fn look_inductive(pre: Self, post: Self) {
        }

        #[inductive(unseal)]
        fn unseal_inductive(pre: Self, post: Self) {
        }
    }
}
