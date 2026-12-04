// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The latch's protocol, as a VerusSync tokenized state machine.
//!
//! The log holds every signal latched so far, in the order of the swaps that latched them. The
//! taker, the latch's CPU, has taken a prefix of it, and the rest is pending: the latch's word
//! holds the pending signals' summary. Latching a signal appends it to the log and to the pending
//! signals, and hands its sender a receipt with its place in the log; a take moves every pending
//! signal to the taken ones at once. So the taker takes every signal once, in the order of the
//! log: once it has taken more signals than the log held before a receipt's, the one at the
//! receipt's place is the receipt's signal (`received`).
//!
//! Plain builds compile this module too, with its ghost code erased, because the latch's fields
//! name the tokens.

// The machine's module is named after it, and only ghost code reads the fields of its state.
#![allow(dead_code, non_snake_case)]

use hv_virt::signal::ApSignal;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

tokenized_state_machine! {
    LatchProtocol {
        fields {
            /// Every signal latched so far, in the order of the swaps that latched them.
            #[sharding(variable)]
            pub log: Seq<ApSignal>,

            /// The signals latched since the latest take, which the latch's word summarizes.
            #[sharding(variable)]
            pub pending: Seq<ApSignal>,

            /// The signals taken so far, in order. The taker holds them.
            #[sharding(variable)]
            pub taken: Seq<ApSignal>,

            /// Each latched signal, by its place in the log. Its sender holds it.
            #[sharding(map)]
            pub latched: Map<nat, ApSignal>,
        }

        init! {
            initialize() {
                init log = Seq::empty();
                init pending = Seq::empty();
                init taken = Seq::empty();
                init latched = Map::empty();
            }
        }

        transition! {
            latch(s: ApSignal) {
                update log = pre.log.push(s);
                update pending = pre.pending.push(s);
                add latched += [pre.log.len() => s];
            }
        }

        transition! {
            take() {
                update taken = pre.taken + pre.pending;
                update pending = Seq::empty();
            }
        }

        property! {
            received(i: nat) {
                have latched >= [i => let s];
                require i < pre.taken.len();
                assert pre.taken[i as int] == s;
            }
        }

        /// The log is the taken signals, then the pending ones.
        #[invariant]
        pub fn logged(&self) -> bool {
            self.log == self.taken + self.pending
        }

        /// Each place in the log has a receipt, which names the signal there.
        #[invariant]
        pub fn receipts(&self) -> bool {
            &&& forall|i: nat| #[trigger] self.latched.dom().contains(i) == (i < self.log.len())
            &&& forall|i: nat| #[trigger]
                self.latched.dom().contains(i) ==> self.latched[i] == self.log[i as int]
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self) {
            assert(post.log =~= post.taken + post.pending);
        }

        #[inductive(latch)]
        fn latch_inductive(pre: Self, post: Self, s: ApSignal) {
            assert(post.log =~= post.taken + post.pending);
        }

        #[inductive(take)]
        fn take_inductive(pre: Self, post: Self) {
            assert(post.log =~= post.taken + post.pending);
        }
    }
}
