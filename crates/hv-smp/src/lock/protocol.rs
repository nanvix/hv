// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The ticket lock's protocol, as a VerusSync tokenized state machine.
//!
//! `next` and `serving` are the lock's two counters. Taking a ticket hands out `next` and
//! increments it; the waiter whose ticket equals `serving` takes the lock and, with it, the
//! permission to the protected value; releasing the lock returns the permission and increments
//! `serving`. Plain builds compile this module too, with its ghost code erased, because the lock's
//! fields name the tokens.

// The machine's module is named after it, and only ghost code reads the fields of its state.
#![allow(dead_code, non_snake_case)]

use core::marker::PhantomData;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::cell::pcell::PointsTo;
use vstd::prelude::*;

use super::LockInvariant;

tokenized_state_machine! {
    TicketProtocol<T, I: LockInvariant<T>> {
        fields {
            /// The cell that holds the protected value.
            #[sharding(constant)]
            pub cell: CellId,

            #[sharding(constant)]
            pub invariant: PhantomData<I>,

            /// The next ticket to hand out.
            #[sharding(variable)]
            pub next: nat,

            /// The ticket whose waiter may take the lock.
            #[sharding(variable)]
            pub serving: nat,

            /// The tickets that are handed out and not yet served, each held by its waiter.
            #[sharding(set)]
            pub waiting: Set<nat>,

            /// The ticket of the lock's holder.
            #[sharding(option)]
            pub holder: Option<nat>,

            /// The permission to the protected value, while nobody holds the lock.
            #[sharding(storage_option)]
            pub storage: Option<PointsTo<T>>,
        }

        init! {
            initialize(cell: CellId, perm: PointsTo<T>) {
                require perm.id() == cell && I::inv(*perm.value());
                init cell = cell;
                init invariant = PhantomData;
                init next = 0;
                init serving = 0;
                init waiting = Set::empty();
                init holder = None;
                init storage = Some(perm);
            }
        }

        transition! {
            take_ticket() {
                add waiting += set { pre.next };
                update next = pre.next + 1;
            }
        }

        transition! {
            acquire(ticket: nat) {
                require ticket == pre.serving;
                remove waiting -= set { ticket };
                add holder += Some(ticket);
                birds_eye let perm = pre.storage->0;
                withdraw storage -= Some(perm);
                assert perm.id() == pre.cell && I::inv(*perm.value());
            }
        }

        transition! {
            release(perm: PointsTo<T>) {
                require perm.id() == pre.cell && I::inv(*perm.value());
                remove holder -= Some(let ticket);
                update serving = ticket + 1;
                deposit storage += Some(perm);
            }
        }

        /// The waiting tickets are the ones from `serving` up to `next`.
        #[invariant]
        pub fn tickets(&self) -> bool {
            &&& self.serving <= self.next
            &&& forall|t: nat| #[trigger] self.waiting.contains(t) ==> self.serving <= t < self.next
        }

        /// The holder's ticket is the one being served, and nobody else waits with it.
        #[invariant]
        pub fn holder_is_served(&self) -> bool {
            self.holder is Some ==> {
                &&& self.holder->0 == self.serving
                &&& self.serving < self.next
                &&& !self.waiting.contains(self.serving)
            }
        }

        /// The permission is stored exactly while nobody holds the lock.
        #[invariant]
        pub fn stored_while_free(&self) -> bool {
            self.storage is Some <==> self.holder is None
        }

        /// The stored permission is for the cell, and its value satisfies the invariant.
        #[invariant]
        pub fn stored_value(&self) -> bool {
            self.storage is Some ==> {
                &&& self.storage->0.id() == self.cell
                &&& I::inv(*self.storage->0.value())
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, cell: CellId, perm: PointsTo<T>) {}

        #[inductive(take_ticket)]
        fn take_ticket_inductive(pre: Self, post: Self) {}

        #[inductive(acquire)]
        fn acquire_inductive(pre: Self, post: Self, ticket: nat) {}

        #[inductive(release)]
        fn release_inductive(pre: Self, post: Self, perm: PointsTo<T>) {}
    }
}
