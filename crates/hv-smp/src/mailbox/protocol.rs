// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The mailbox's protocol, as a VerusSync tokenized state machine.
//!
//! A request has two steps: its kinds join `pending`, and then it notes `started`, the number of
//! the latest round that started. A round has two steps too: it starts, which advances `started`,
//! and then it takes everything in `pending`. An ack sets `acked` to the number of the round that
//! it finishes. A request is acked once `acked` passes the number that it noted: the round that it
//! waits for started after its kinds joined `pending`, so that round or an earlier one took them.
//!
//! Each request has a ghost identity, so the invariants can say where its kinds are:
//! - in `pending`, while its identity is in `pending_ids`;
//! - in the round in progress, while its identity is in `round_ids`;
//! - or taken by a finished round, once its identity is in `done_ids`.
//!
//! An identity is in one of these sets at a time, and only moves forward through them. An acked
//! request's identity is in `done_ids`, so an ack never covers a request whose kinds no finished
//! round took. An ack only records that a round finished: the machine doesn't model what the
//! target does with the round's kinds.
//!
//! Plain builds compile this module too, with its ghost code erased, because the mailbox's fields
//! name the tokens.

// The machine's module is named after it, and only ghost code reads the fields of its state.
#![allow(dead_code, non_snake_case)]

use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

tokenized_state_machine! {
    MailboxProtocol {
        fields {
            /// The kinds that no round has taken yet.
            #[sharding(variable)]
            pub pending: u16,

            /// The requests whose kinds are in `pending`.
            #[sharding(variable)]
            pub pending_ids: Set<nat>,

            /// The identity of the next request.
            #[sharding(variable)]
            pub next_id: nat,

            /// The number of the latest round that started.
            #[sharding(variable)]
            pub started: nat,

            /// The service's copy of `started`: only the service starts rounds.
            #[sharding(variable)]
            pub serving: nat,

            /// The kinds of the round in progress, once it has taken them.
            #[sharding(variable)]
            pub round: Option<u16>,

            /// The requests whose kinds the round in progress took.
            #[sharding(variable)]
            pub round_ids: Set<nat>,

            /// The number of the latest round that the target acked.
            #[sharding(variable)]
            pub acked: nat,

            /// The requests whose kinds a finished round took.
            #[sharding(variable)]
            pub done_ids: Set<nat>,

            /// Each request's kinds, by identity, and the number of the latest round that started
            /// before it, once it has noted it. Each is held by its sender.
            #[sharding(map)]
            pub requests: Map<nat, (u16, Option<nat>)>,
        }

        init! {
            initialize() {
                init pending = 0;
                init pending_ids = Set::empty();
                init next_id = 0;
                init started = 0;
                init serving = 0;
                init round = None;
                init round_ids = Set::empty();
                init acked = 0;
                init done_ids = Set::empty();
                init requests = Map::empty();
            }
        }

        transition! {
            stage(kinds: u16) {
                update pending = pre.pending | kinds;
                update pending_ids = pre.pending_ids.insert(pre.next_id);
                update next_id = pre.next_id + 1;
                add requests += [pre.next_id => (kinds, None)];
            }
        }

        transition! {
            note(id: nat) {
                remove requests -= [id => let request];
                require request.1 is None;
                add requests += [id => (request.0, Some(pre.started))];
            }
        }

        transition! {
            start() {
                require pre.round is None;
                assert pre.serving == pre.started;
                update started = pre.started + 1;
                update serving = pre.serving + 1;
            }
        }

        property! {
            serving_started() {
                assert pre.serving == pre.started;
            }
        }

        property! {
            finished(id: nat) {
                have requests >= [id => let request];
                require request.1 is Some && request.1->0 < pre.acked;
                assert pre.done_ids.contains(id);
            }
        }

        transition! {
            take() {
                require pre.round is None;
                update round = Some(pre.pending);
                update round_ids = pre.pending_ids;
                update pending = 0;
                update pending_ids = Set::empty();
            }
        }

        transition! {
            ack() {
                require pre.round is Some;
                update acked = pre.serving;
                update done_ids = pre.done_ids.union(pre.round_ids);
                update round = None;
                update round_ids = Set::empty();
            }
        }

        /// Only the service starts rounds, and acks never run ahead of them.
        #[invariant]
        pub fn rounds(&self) -> bool {
            &&& self.serving == self.started
            &&& self.acked <= self.started
            &&& self.round is None ==> self.round_ids.is_empty()
        }

        /// Every identity is older than `next_id`.
        #[invariant]
        pub fn identities(&self) -> bool {
            &&& forall|id: nat| #[trigger] self.requests.dom().contains(id) ==> id < self.next_id
            &&& forall|id: nat| #[trigger] self.pending_ids.contains(id) ==> id < self.next_id
            &&& forall|id: nat| #[trigger] self.round_ids.contains(id) ==> id < self.next_id
            &&& forall|id: nat| #[trigger] self.done_ids.contains(id) ==> id < self.next_id
        }

        /// Each request's kinds are in one place: pending, in the round in progress, or taken by a
        /// finished round.
        #[invariant]
        pub fn placed(&self) -> bool {
            &&& forall|id: nat| #[trigger]
                self.requests.dom().contains(id) ==> self.pending_ids.contains(id)
                    || self.round_ids.contains(id) || self.done_ids.contains(id)
            &&& self.pending_ids.disjoint(self.round_ids)
            &&& self.pending_ids.disjoint(self.done_ids)
            &&& self.round_ids.disjoint(self.done_ids)
        }

        /// The kinds of a request that no round has taken are still pending.
        #[invariant]
        pub fn untaken_pending(&self) -> bool {
            forall|id: nat| #[trigger]
                self.requests.dom().contains(id) && self.pending_ids.contains(id)
                    ==> self.requests[id].0 & self.pending == self.requests[id].0
        }

        /// The kinds of a request that the round in progress took are in the round.
        #[invariant]
        pub fn taken_in_round(&self) -> bool {
            forall|id: nat| #[trigger]
                self.requests.dom().contains(id) && self.round_ids.contains(id) ==> {
                    &&& self.round is Some
                    &&& self.requests[id].0 & self.round->0 == self.requests[id].0
                }
        }

        /// A round that started after a request takes its kinds, unless an earlier round did: so
        /// an ack that covers a request finishes a round that took its kinds, or comes after one.
        #[invariant]
        pub fn covered(&self) -> bool {
            forall|id: nat| #[trigger]
                self.requests.dom().contains(id) && self.requests[id].1 is Some ==> {
                    let after = self.requests[id].1->0;
                    &&& after < self.acked ==> self.done_ids.contains(id)
                    &&& after < self.started && self.round is Some
                        ==> self.round_ids.contains(id) || self.done_ids.contains(id)
                    &&& after < self.started && self.round is None
                        ==> self.pending_ids.contains(id) || self.done_ids.contains(id)
                }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self) {}

        #[inductive(stage)]
        fn stage_inductive(pre: Self, post: Self, kinds: u16) {
            crate::mailbox::proofs::lemma_stage_keeps_pending(pre, post, kinds);
        }

        #[inductive(note)]
        fn note_inductive(pre: Self, post: Self, id: nat) {}

        #[inductive(start)]
        fn start_inductive(pre: Self, post: Self) {}

        #[inductive(take)]
        fn take_inductive(pre: Self, post: Self) {}

        #[inductive(ack)]
        fn ack_inductive(pre: Self, post: Self) {}
    }
}
