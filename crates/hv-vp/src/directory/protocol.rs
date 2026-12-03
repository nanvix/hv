// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The run-owner protocol, as a VerusSync tokenized state machine.
//!
//! `word` is each VP slot's word: the frame of the VP's record and the slot's status. `holder` is
//! what the owner of a VP's record knows of the word while the VP isn't idle: the partition calls
//! own it while the VP's partition is in setup or while they hold the VP, and so does the CPU that
//! dispatches it. Only the owner changes the word then. `parked` holds the record of each idle VP,
//! which nobody uses. Plain builds compile this module too, with its ghost code erased, because
//! the directory's fields name the tokens.

// The machine's module is named after it, and only ghost code reads the fields of its state.
#![allow(dead_code, non_snake_case)]

use core::marker::PhantomData;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::raw_ptr::PointsTo;

use super::Records;

verus! {

/// A VP slot's status.
pub enum Status {
    /// No VP.
    Empty,
    /// The VP's partition is in setup, and the partition calls own its record.
    Setup,
    /// The VP is idle in a finalized partition, and the directory keeps its record.
    Idle,
    /// The VP is idle in a finalized partition after a triple fault shut it down, and the
    /// directory keeps its record: the partition calls may hold it, but no dispatch runs it.
    Shut,
    /// A partition call, or a dispatch that checks the VP before it runs it, holds its record.
    Held,
    /// CPU `cpu` runs the VP, and holds its record.
    Running { cpu: nat },
}

/// A VP slot's word: the frame of the VP's record, 0 for no VP, and the slot's status.
pub struct Word {
    pub frame: nat,
    pub status: Status,
}

/// `perm` is the record of an idle VP whose record is in frame `frame`: it's at the frame's
/// address, initialized, and parked.
pub open spec fn fits<R, M: Records<R>>(frame: nat, perm: PointsTo<R>) -> bool {
    &&& perm.ptr() == M::page::<R>(frame)
    &&& perm.is_init()
    &&& M::parked(perm.value())
}

} // verus!

tokenized_state_machine! {
    RunProtocol<R, M: Records<R>> {
        fields {
            #[sharding(constant)]
            pub records: PhantomData<M>,

            /// Each slot's word.
            #[sharding(map)]
            pub word: Map<nat, Word>,

            /// The word of each slot whose record is owned: set up, held, or running.
            #[sharding(map)]
            pub holder: Map<nat, Word>,

            /// The record of each idle VP.
            #[sharding(storage_map)]
            pub parked: Map<nat, PointsTo<R>>,
        }

        init! {
            initialize(slots: Set<nat>) {
                init records = PhantomData;
                init word = Map::new(slots, |k: nat| Word { frame: 0, status: Status::Empty });
                init holder = Map::empty();
                init parked = Map::empty();
            }
        }

        // A partition call creates a VP in slot `k`, with its record in frame `frame`, in a
        // partition in setup.
        transition! {
            create(k: nat, frame: nat) {
                remove word -= [k => let w];
                require w.status is Empty;
                add word += [k => Word { frame, status: Status::Setup }];
                add holder += [k => Word { frame, status: Status::Setup }];
            }
        }

        // A partition call holds the idle VP in slot `k`, shut down or not, and takes its record.
        transition! {
            hold(k: nat) {
                remove word -= [k => let w];
                require w.status is Idle || w.status is Shut;
                add word += [k => Word { frame: w.frame, status: Status::Held }];
                add holder += [k => Word { frame: w.frame, status: Status::Held }];
                birds_eye let perm = pre.parked[k];
                withdraw parked -= [k => perm];
                assert fits::<R, M>(w.frame, perm);
            }
        }

        // A dispatch holds the idle VP in slot `k`, which isn't shut down, and takes its record.
        transition! {
            hold_idle(k: nat) {
                remove word -= [k => let w];
                require w.status is Idle;
                add word += [k => Word { frame: w.frame, status: Status::Held }];
                add holder += [k => Word { frame: w.frame, status: Status::Held }];
                birds_eye let perm = pre.parked[k];
                withdraw parked -= [k => perm];
                assert fits::<R, M>(w.frame, perm);
            }
        }

        // The dispatch that holds the VP in slot `k` runs it on CPU `cpu`.
        transition! {
            run(k: nat, cpu: nat) {
                remove holder -= [k => let h];
                require h.status is Held;
                add holder += [k => Word { frame: h.frame, status: Status::Running { cpu } }];
                remove word -= [k => let _w];
                add word += [k => Word { frame: h.frame, status: Status::Running { cpu } }];
            }
        }

        // The owner of the VP in slot `k` parks its record: the VP is idle, in a finalized
        // partition. The call that finalizes a partition parks each of its VPs.
        transition! {
            park(k: nat, perm: PointsTo<R>) {
                remove holder -= [k => let h];
                require fits::<R, M>(h.frame, perm);
                remove word -= [k => let _w];
                add word += [k => Word { frame: h.frame, status: Status::Idle }];
                deposit parked += [k => perm];
            }
        }

        // The owner of the VP in slot `k`, which a triple fault shut down, parks its record so that
        // no dispatch runs it until a partition call makes it active again.
        transition! {
            park_shut(k: nat, perm: PointsTo<R>) {
                remove holder -= [k => let h];
                require fits::<R, M>(h.frame, perm);
                remove word -= [k => let _w];
                add word += [k => Word { frame: h.frame, status: Status::Shut }];
                deposit parked += [k => perm];
            }
        }

        // A partition call deletes the VP in slot `k`, which it set up or holds, and keeps its
        // record to release its frames.
        transition! {
            discard(k: nat) {
                remove holder -= [k => let h];
                require h.status is Setup || h.status is Held;
                remove word -= [k => let _w];
                add word += [k => Word { frame: 0, status: Status::Empty }];
            }
        }

        /// Only slots have owners and parked records.
        #[invariant]
        pub fn slots(&self) -> bool {
            &&& forall|k: nat| #[trigger] self.holder.contains_key(k) ==> self.word.contains_key(k)
            &&& forall|k: nat| #[trigger] self.parked.contains_key(k) ==> self.word.contains_key(k)
        }

        /// A slot is owned exactly while it's set up, held, or running, and its owner knows its
        /// word.
        #[invariant]
        pub fn owned(&self) -> bool {
            forall|k: nat| #[trigger] self.word.contains_key(k) ==> {
                let s = self.word[k].status;
                &&& self.holder.contains_key(k) <==> (s is Setup || s is Held || s is Running)
                &&& self.holder.contains_key(k) ==> self.holder[k] == self.word[k]
            }
        }

        /// The directory keeps a record exactly while its VP is idle, shut down or not, and the
        /// record fits.
        #[invariant]
        pub fn parked_records(&self) -> bool {
            forall|k: nat| #[trigger] self.word.contains_key(k) ==> {
                &&& self.parked.contains_key(k) <==> (self.word[k].status is Idle
                    || self.word[k].status is Shut)
                &&& self.parked.contains_key(k) ==> fits::<R, M>(
                    self.word[k].frame,
                    self.parked[k],
                )
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, slots: Set<nat>) {}

        #[inductive(create)]
        fn create_inductive(pre: Self, post: Self, k: nat, frame: nat) {}

        #[inductive(hold)]
        fn hold_inductive(pre: Self, post: Self, k: nat) {}

        #[inductive(hold_idle)]
        fn hold_idle_inductive(pre: Self, post: Self, k: nat) {}

        #[inductive(run)]
        fn run_inductive(pre: Self, post: Self, k: nat, cpu: nat) {}

        #[inductive(park)]
        fn park_inductive(pre: Self, post: Self, k: nat, perm: PointsTo<R>) {}

        #[inductive(park_shut)]
        fn park_shut_inductive(pre: Self, post: Self, k: nat, perm: PointsTo<R>) {}

        #[inductive(discard)]
        fn discard_inductive(pre: Self, post: Self, k: nat) {}
    }
}
