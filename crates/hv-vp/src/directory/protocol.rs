// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The run-owner protocol, as a VerusSync tokenized state machine.
//!
//! `word` is each VP slot's word: the frame of the VP's record and the slot's status. `holder` is
//! what the owner of a VP's record knows of the word while the VP isn't idle: the partition calls
//! own it while the VP's partition is in setup or while they hold the VP, and so does the CPU that
//! dispatches it. Only the owner changes the word then. `parked` holds the record of each idle VP,
//! which nobody uses, and which carries its slot's VP tag (`tags`, fixed when the slots are made)
//! and the root of its partition's nested tables: an owner parks a record only with both, so each
//! VP of a slot keeps them for its life. `shut`
//! is the frame and record of each VP that a triple fault shut down, while it's parked: whoever
//! parked it keeps that token, and only the token's holder holds the VP again, so the record that
//! it gets back is the one that it parked. Plain builds compile this module too, with its ghost
//! code erased, because the directory's fields name the tokens.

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
    /// directory keeps its record: no dispatch takes it, and only the holder of its `shut` token
    /// holds it again.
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

/// `perm` is the record of an idle VP whose record is in frame `frame`, in slot `k`, whose VPs run
/// under VP tag `tag`: it's at the frame's address, initialized, and parked there under that tag.
pub open spec fn fits<R, M: Records<R>>(k: nat, tag: nat, frame: nat, perm: PointsTo<R>) -> bool {
    &&& perm.ptr() == M::page::<R>(frame)
    &&& perm.is_init()
    &&& M::parked(k, tag, perm.value())
}

} // verus!

tokenized_state_machine! {
    RunProtocol<R, M: Records<R>> {
        fields {
            #[sharding(constant)]
            pub records: PhantomData<M>,

            /// The VP tag under which each slot's VPs run, for good.
            #[sharding(constant)]
            pub tags: Map<nat, nat>,

            /// Each slot's word.
            #[sharding(map)]
            pub word: Map<nat, Word>,

            /// The word of each slot whose record is owned: set up, held, or running.
            #[sharding(map)]
            pub holder: Map<nat, Word>,

            /// The record of each idle VP.
            #[sharding(storage_map)]
            pub parked: Map<nat, PointsTo<R>>,

            /// The frame and record of each VP that a triple fault shut down, while it's parked.
            #[sharding(map)]
            pub shut: Map<nat, (nat, R)>,
        }

        init! {
            initialize(slots: Set<nat>, tags: Map<nat, nat>) {
                init records = PhantomData;
                init tags = tags;
                init word = Map::new(slots, |k: nat| Word { frame: 0, status: Status::Empty });
                init holder = Map::empty();
                init parked = Map::empty();
                init shut = Map::empty();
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

        // A partition call, or a dispatch, holds the idle VP in slot `k`, and takes its record.
        transition! {
            hold(k: nat) {
                remove word -= [k => let w];
                require w.status is Idle;
                add word += [k => Word { frame: w.frame, status: Status::Held }];
                add holder += [k => Word { frame: w.frame, status: Status::Held }];
                birds_eye let perm = pre.parked[k];
                withdraw parked -= [k => perm];
                assert fits::<R, M>(k, pre.tags[k], w.frame, perm);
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
        // partition, under its slot's VP tag. The call that finalizes a partition parks each of its
        // VPs.
        transition! {
            park(k: nat, perm: PointsTo<R>) {
                remove holder -= [k => let h];
                require fits::<R, M>(k, pre.tags[k], h.frame, perm);
                remove word -= [k => let _w];
                add word += [k => Word { frame: h.frame, status: Status::Idle }];
                deposit parked += [k => perm];
            }
        }

        // The owner of the VP in slot `k`, which a triple fault shut down, parks its record, and
        // keeps its frame and record as the `shut` token: no dispatch takes the VP, and only the
        // token's holder holds it again.
        transition! {
            park_shut(k: nat, perm: PointsTo<R>) {
                remove holder -= [k => let h];
                require fits::<R, M>(k, pre.tags[k], h.frame, perm);
                remove word -= [k => let _w];
                add word += [k => Word { frame: h.frame, status: Status::Shut }];
                deposit parked += [k => perm];
                add shut += [k => (h.frame, perm.value())];
            }
        }

        // The holder of the `shut` token of the VP in slot `k` holds it, and takes the record that
        // it parked.
        transition! {
            hold_shut(k: nat) {
                remove shut -= [k => let s];
                remove word -= [k => let w];
                add word += [k => Word { frame: w.frame, status: Status::Held }];
                add holder += [k => Word { frame: w.frame, status: Status::Held }];
                birds_eye let perm = pre.parked[k];
                withdraw parked -= [k => perm];
                assert fits::<R, M>(k, pre.tags[k], w.frame, perm) && w.frame == s.0
                    && perm.value() == s.1;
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

        /// Only slots have owners, parked records, and `shut` tokens.
        #[invariant]
        pub fn slots(&self) -> bool {
            &&& forall|k: nat| #[trigger] self.holder.contains_key(k) ==> self.word.contains_key(k)
            &&& forall|k: nat| #[trigger] self.parked.contains_key(k) ==> self.word.contains_key(k)
            &&& forall|k: nat| #[trigger] self.shut.contains_key(k) ==> self.word.contains_key(k)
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
        /// record fits, under its slot's VP tag.
        #[invariant]
        pub fn parked_records(&self) -> bool {
            forall|k: nat| #[trigger] self.word.contains_key(k) ==> {
                &&& self.parked.contains_key(k) <==> (self.word[k].status is Idle
                    || self.word[k].status is Shut)
                &&& self.parked.contains_key(k) ==> fits::<R, M>(
                    k,
                    self.tags[k],
                    self.word[k].frame,
                    self.parked[k],
                )
            }
        }

        /// A slot has a `shut` token exactly while its VP is shut down, and the token holds the
        /// frame and the parked record.
        #[invariant]
        pub fn shut_records(&self) -> bool {
            forall|k: nat| #[trigger] self.word.contains_key(k) ==> {
                &&& self.shut.contains_key(k) <==> self.word[k].status is Shut
                &&& self.shut.contains_key(k) ==> {
                    &&& self.shut[k].0 == self.word[k].frame
                    &&& self.parked.contains_key(k)
                    &&& self.shut[k].1 == self.parked[k].value()
                }
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, slots: Set<nat>, tags: Map<nat, nat>) {}

        #[inductive(create)]
        fn create_inductive(pre: Self, post: Self, k: nat, frame: nat) {}

        #[inductive(hold)]
        fn hold_inductive(pre: Self, post: Self, k: nat) {}

        #[inductive(run)]
        fn run_inductive(pre: Self, post: Self, k: nat, cpu: nat) {}

        #[inductive(park)]
        fn park_inductive(pre: Self, post: Self, k: nat, perm: PointsTo<R>) {}

        #[inductive(park_shut)]
        fn park_shut_inductive(pre: Self, post: Self, k: nat, perm: PointsTo<R>) {}

        #[inductive(hold_shut)]
        fn hold_shut_inductive(pre: Self, post: Self, k: nat) {}

        #[inductive(discard)]
        fn discard_inductive(pre: Self, post: Self, k: nat) {}
    }
}
