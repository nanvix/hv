// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The count protocol of a partition's words that DispatchVp reads without the lock, as a VerusSync
//! tokenized state machine (`Directory::word`, `Directory::set_words`).
//!
//! The writer, which holds the partition table's lock, holds its token (`writing`); the entry's
//! atomics hold the rest. A write opens with the count odd, stores the words, and closes with the
//! count even again: only an open write stores a word, so while the count is even, the words are as
//! the last complete write left them. The writer's token says which values they are (`Writer`).
//!
//! Plain builds compile this module too, with its ghost code erased, because the entry's fields
//! name the tokens.

// The machine's module is named after it, and only ghost code reads the fields of its state.
#![allow(dead_code, non_snake_case)]

use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

verus! {

/// The writer's view of a partition's words: whether its write is open, and the value that each
/// word holds.
pub struct Writer {
    pub open: bool,
    pub tsc_offset: u64,
    pub guest_os_id: u64,
    pub hypercall_msr: u64,
    pub reference_tsc: u64,
}

/// A new entry's writer: no write open, and every word 0.
pub open spec fn unwritten() -> Writer {
    Writer { open: false, tsc_offset: 0, guest_os_id: 0, hypercall_msr: 0, reference_tsc: 0 }
}

} // verus!

tokenized_state_machine! {
    CountProtocol {
        fields {
            /// The entry's count: odd while a write is open.
            #[sharding(variable)]
            pub count: u64,

            /// Whether a write is open, and the words' values. The writer holds it.
            #[sharding(variable)]
            pub writing: Writer,

            #[sharding(variable)]
            pub tsc_offset: u64,

            #[sharding(variable)]
            pub guest_os_id: u64,

            #[sharding(variable)]
            pub hypercall_msr: u64,

            #[sharding(variable)]
            pub reference_tsc: u64,
        }

        init! {
            initialize() {
                init count = 0;
                init writing = unwritten();
                init tsc_offset = 0;
                init guest_os_id = 0;
                init hypercall_msr = 0;
                init reference_tsc = 0;
            }
        }

        /// The writer's store of the odd count `odd`, before its words.
        transition! {
            open(odd: u64) {
                require !pre.writing.open;
                require odd % 2 == 1;
                update count = odd;
                update writing = Writer { open: true, ..pre.writing };
            }
        }

        /// The writer's store of the even count `even`, after its words.
        transition! {
            close(even: u64) {
                require pre.writing.open;
                require even % 2 == 0;
                update count = even;
                update writing = Writer { open: false, ..pre.writing };
            }
        }

        transition! {
            store_tsc_offset(v: u64) {
                require pre.writing.open;
                update tsc_offset = v;
                update writing = Writer { tsc_offset: v, ..pre.writing };
            }
        }

        transition! {
            store_guest_os_id(v: u64) {
                require pre.writing.open;
                update guest_os_id = v;
                update writing = Writer { guest_os_id: v, ..pre.writing };
            }
        }

        transition! {
            store_hypercall_msr(v: u64) {
                require pre.writing.open;
                update hypercall_msr = v;
                update writing = Writer { hypercall_msr: v, ..pre.writing };
            }
        }

        transition! {
            store_reference_tsc(v: u64) {
                require pre.writing.open;
                update reference_tsc = v;
                update writing = Writer { reference_tsc: v, ..pre.writing };
            }
        }

        /// The count is odd exactly while a write is open.
        #[invariant]
        pub fn parity(&self) -> bool {
            self.writing.open == (self.count % 2 == 1)
        }

        /// The writer's token holds the words' values.
        #[invariant]
        pub fn words(&self) -> bool {
            &&& self.writing.tsc_offset == self.tsc_offset
            &&& self.writing.guest_os_id == self.guest_os_id
            &&& self.writing.hypercall_msr == self.hypercall_msr
            &&& self.writing.reference_tsc == self.reference_tsc
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self) {
        }

        #[inductive(open)]
        fn open_inductive(pre: Self, post: Self, odd: u64) {
        }

        #[inductive(close)]
        fn close_inductive(pre: Self, post: Self, even: u64) {
        }

        #[inductive(store_tsc_offset)]
        fn store_tsc_offset_inductive(pre: Self, post: Self, v: u64) {
        }

        #[inductive(store_guest_os_id)]
        fn store_guest_os_id_inductive(pre: Self, post: Self, v: u64) {
        }

        #[inductive(store_hypercall_msr)]
        fn store_hypercall_msr_inductive(pre: Self, post: Self, v: u64) {
        }

        #[inductive(store_reference_tsc)]
        fn store_reference_tsc_inductive(pre: Self, post: Self, v: u64) {
        }
    }
}
