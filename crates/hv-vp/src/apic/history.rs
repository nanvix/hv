// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's APIC side over logical time, as a VerusSync tokenized state machine, the
//! counterpart for the lock in the VP's slot of the event words' `EventProtocol`.
//!
//! `clock` is the number of writes so far, and the APIC side now: the lock's value owns its token,
//! so only a CPU that holds the lock writes. Each write under the lock is one `write` of the APIC
//! side after it, at the write's linearization point, and `history` records it by logical time, in
//! a persistent map whose entries readers keep: a reader that keeps an entry knows the APIC side at
//! that time for good. A sender's delivery, another VP's IPI or the VMM's interrupt, is a `grow`:
//! a write that keeps every pending event of the side, but a latched SIPI that an INIT drops
//! (`grown`), as hv-spec's `env::shut_run` lets other CPUs' runs change a shut-down VP's. Plain
//! builds compile this module too, with its ghost code erased, because the lock's value names the
//! tokens.

// The machine's module is named after it, and only ghost code reads the fields of its state.
#![allow(dead_code, non_snake_case)]

use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
#[cfg(verus_only)]
use hv_spec::exit::is_sipi;
use hv_spec::state::{Activity, Event};

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// What a stage B VP's APIC side is, as hv-spec's stage B VP takes it: the vLAPIC's registers
/// (`apic`), IA32_APIC_BASE, and IA32_TSC_DEADLINE; the VP's pending events that the APIC side
/// keeps, with their sources, the IRR's vectors and the NMI's, vector 2; and the VP's activity.
pub struct LocalView {
    pub apic: Apic,
    pub base: u64,
    pub deadline: u64,
    pub events: Set<Event>,
    pub activity: Activity,
}

/// The number of writes so far, and the APIC side now, or `None` while the slot holds no stage B
/// VP.
pub struct Clock {
    pub time: nat,
    pub now: Option<LocalView>,
}

/// Pending events `after` keep every event of `before` but a latched SIPI, which an INIT that
/// latches drops (hv-spec's `env::latch`): more may pend.
pub open spec fn grows(before: Set<Event>, after: Set<Event>) -> bool {
    forall|e: Event| #[trigger] before.contains(e) && !is_sipi(e) ==> after.contains(e)
}

/// APIC side `after` is `before` once a write that only adds pending events, but drops a latched
/// SIPI as an INIT latches (`grows`), took it: both are sides, or neither is.
pub open spec fn grown(before: Option<LocalView>, after: Option<LocalView>) -> bool {
    match (before, after) {
        (Some(b), Some(a)) => grows(b.events, a.events),
        (None, None) => true,
        _ => false,
    }
}

} // verus!

tokenized_state_machine! {
    LocalHistory {
        fields {
            /// The number of writes so far, and the APIC side now.
            #[sharding(variable)]
            pub clock: Clock,

            /// The APIC side after each write, from logical time 0 on.
            #[sharding(persistent_map)]
            pub history: Map<nat, Option<LocalView>>,
        }

        init! {
            initialize() {
                init clock = Clock { time: 0, now: None };
                init history = Map::empty().insert(0, None);
            }
        }

        // A write under the lock makes the APIC side `v`.
        transition! {
            write(v: Option<LocalView>) {
                update clock = Clock { time: pre.clock.time + 1, now: v };
                add history (union)= [pre.clock.time + 1 => v];
            }
        }

        // A sender's write under the lock makes the APIC side `v`, which keeps the side's pending
        // events but a latched SIPI (`grown`).
        transition! {
            grow(v: Option<LocalView>) {
                require grown(pre.clock.now, v);
                update clock = Clock { time: pre.clock.time + 1, now: v };
                add history (union)= [pre.clock.time + 1 => v];
            }
        }

        // A hold keeps the entry for now, without a write: the APIC side that it found.
        transition! {
            observe() {
                add history (union)= [pre.clock.time => pre.clock.now];
            }
        }

        // An entry of the history is from a time until now, and the entry for now is the APIC side
        // now.
        property! {
            latest(t: nat) {
                have history >= [t => let a];
                assert t <= pre.clock.time && (t == pre.clock.time ==> a == pre.clock.now);
            }
        }

        /// The history holds every time until now, and now's APIC side.
        #[invariant]
        pub fn recorded(&self) -> bool {
            &&& forall|t: nat| #[trigger] self.history.contains_key(t) <==> t <= self.clock.time
            &&& self.history[self.clock.time] == self.clock.now
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self) {
        }

        #[inductive(write)]
        fn write_inductive(pre: Self, post: Self, v: Option<LocalView>) {
            assert forall|t: nat| #[trigger] post.history.contains_key(t) <==> t
                <= post.clock.time by {
                if t <= pre.clock.time {
                    assert(pre.history.contains_key(t));
                }
            }
        }

        #[inductive(grow)]
        fn grow_inductive(pre: Self, post: Self, v: Option<LocalView>) {
            assert forall|t: nat| #[trigger] post.history.contains_key(t) <==> t
                <= post.clock.time by {
                if t <= pre.clock.time {
                    assert(pre.history.contains_key(t));
                }
            }
        }

        #[inductive(observe)]
        fn observe_inductive(pre: Self, post: Self) {
            assert(post.history =~= pre.history);
        }
    }
}
