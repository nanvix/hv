// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The mailbox's protocol, as a VerusSync tokenized state machine.
//!
//! `posted` is the generation of the latest request, `pending` the kinds that no round has taken
//! yet, `taken` the generation of the target's latest round, and `acked` the generation of the
//! latest round that the target finished. `round` holds the kinds of the round in progress, if
//! any. Each request's token records its generation and kinds, so the invariants can say where
//! its kinds are until the target acks it. An ack only records that a round finished: the
//! machine doesn't model what the target does with the round's kinds. Plain builds compile this
//! module too, with its ghost code erased, because the mailbox's fields name the tokens.

// The machine's module is named after it, and only ghost code reads the fields of its state.
#![allow(dead_code, non_snake_case)]

use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

tokenized_state_machine! {
    MailboxProtocol {
        fields {
            /// The generation of the latest request.
            #[sharding(variable)]
            pub posted: nat,

            /// The kinds of the requests that no round has taken yet.
            #[sharding(variable)]
            pub pending: u64,

            /// The generation of the latest round that the target acked.
            #[sharding(variable)]
            pub acked: nat,

            /// The generation of the target's latest round.
            #[sharding(variable)]
            pub taken: nat,

            /// The kinds of the round in progress.
            #[sharding(variable)]
            pub round: Option<u64>,

            /// The kinds of each request, by generation, each held by its sender.
            #[sharding(map)]
            pub requests: Map<nat, u64>,
        }

        init! {
            initialize() {
                init posted = 0;
                init pending = 0;
                init acked = 0;
                init taken = 0;
                init round = None;
                init requests = Map::empty();
            }
        }

        transition! {
            request(kinds: u64) {
                update posted = pre.posted + 1;
                update pending = pre.pending | kinds;
                add requests += [pre.posted + 1 => kinds];
            }
        }

        transition! {
            take() {
                require pre.round is None;
                update taken = pre.posted;
                update round = Some(pre.pending);
                update pending = 0;
            }
        }

        transition! {
            ack() {
                require pre.round is Some;
                update acked = pre.taken;
                update round = None;
            }
        }

        /// Rounds and acks never run ahead of the requests, and acks never go back.
        #[invariant]
        pub fn generations(&self) -> bool {
            &&& self.acked <= self.taken <= self.posted
            &&& self.round is None ==> self.acked == self.taken
            &&& forall|g: nat| #[trigger] self.requests.dom().contains(g) ==> 0 < g <= self.posted
        }

        /// The kinds of a request that no round has taken are still pending.
        #[invariant]
        pub fn untaken_pending(&self) -> bool {
            forall|g: nat|
                #[trigger] self.requests.dom().contains(g) && g > self.taken
                    ==> self.requests[g] & self.pending == self.requests[g]
        }

        /// The kinds of a request that a round took, but that isn't acked yet, are in the round
        /// in progress.
        #[invariant]
        pub fn taken_in_round(&self) -> bool {
            forall|g: nat|
                #[trigger] self.requests.dom().contains(g) && self.acked < g <= self.taken
                    ==> self.round is Some && self.requests[g] & self.round->0 == self.requests[g]
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self) {}

        #[inductive(request)]
        fn request_inductive(pre: Self, post: Self, kinds: u64) {
            crate::mailbox::proofs::lemma_request_keeps_pending(pre, post, kinds);
        }

        #[inductive(take)]
        fn take_inductive(pre: Self, post: Self) {}

        #[inductive(ack)]
        fn ack_inductive(pre: Self, post: Self) {}
    }
}
