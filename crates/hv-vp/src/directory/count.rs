// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The count protocol of a partition's words that DispatchVp reads without the lock, as a VerusSync
//! tokenized state machine (`Directory::word`, `Directory::set_words`).
//!
//! The writer, which holds the partition table's lock, holds its token (`writing`); the entry's
//! atomics hold the rest. A write opens with the count odd, stores the words, and closes with the
//! count even again: only an open write stores a word, so while the count is even, the words are as
//! the last complete write left them.
//!
//! Plain builds compile this module too, with its ghost code erased, because the entry's fields
//! name the tokens.

// The machine's module is named after it, and only ghost code reads the fields of its state.
#![allow(dead_code, non_snake_case)]

use verus_state_machines_macros::tokenized_state_machine;
#[cfg(verus_only)]
use vstd::prelude::*;

tokenized_state_machine! {
    CountProtocol {
        fields {
            /// The entry's count: odd while a write is open.
            #[sharding(variable)]
            pub count: u64,

            /// Whether a write is open. The writer holds it.
            #[sharding(variable)]
            pub writing: bool,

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
                init writing = false;
                init tsc_offset = 0;
                init guest_os_id = 0;
                init hypercall_msr = 0;
                init reference_tsc = 0;
            }
        }

        /// The writer's store of the odd count `odd`, before its words.
        transition! {
            open(odd: u64) {
                require !pre.writing;
                require odd % 2 == 1;
                update count = odd;
                update writing = true;
            }
        }

        /// The writer's store of the even count `even`, after its words.
        transition! {
            close(even: u64) {
                require pre.writing;
                require even % 2 == 0;
                update count = even;
                update writing = false;
            }
        }

        transition! {
            store_tsc_offset(v: u64) {
                require pre.writing;
                update tsc_offset = v;
            }
        }

        transition! {
            store_guest_os_id(v: u64) {
                require pre.writing;
                update guest_os_id = v;
            }
        }

        transition! {
            store_hypercall_msr(v: u64) {
                require pre.writing;
                update hypercall_msr = v;
            }
        }

        transition! {
            store_reference_tsc(v: u64) {
                require pre.writing;
                update reference_tsc = v;
            }
        }

        /// The count is odd exactly while a write is open.
        #[invariant]
        pub fn parity(&self) -> bool {
            self.writing == (self.count % 2 == 1)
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
