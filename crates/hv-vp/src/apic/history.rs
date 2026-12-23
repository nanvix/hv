// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's APIC side over logical time, as a VerusSync tokenized state machine, the
//! counterpart for the lock in the VP's slot of the event words' `EventProtocol`.
//!
//! `clock` is the number of writes so far, and the APIC side now: the lock's value owns its token,
//! so only a CPU that holds the lock writes. Each write under the lock is one step of the APIC side
//! after it, at the write's linearization point, and `history` records it by logical time, in a
//! persistent map whose entries readers keep: a reader that keeps an entry knows the APIC side at
//! that time for good. Plain builds compile this module too, with its ghost code erased, because
//! the lock's value names the tokens.
//!
//! A write is one of two steps:
//! - a sender's delivery, another VP's IPI or the VMM's interrupt or pin pulse, is a `grow`: it
//!   keeps every pending event of the side, but a latched SIPI that an INIT drops, and the side's
//!   activity (`grown`), as hv-spec's `env::shut_run` lets other CPUs' runs change a shut-down VP's;
//! - every other write is a `write`, which may drop events, such as the VP's own dispatch's take of
//!   the event that it injects: it marks the side dirty (`Clock::dirty`).
//!
//! The VP port marks a stage B VP's side at its holds of the side (`clean`), and keeps the side's
//! `mark`, the pending events and the activity that it found there. While the side isn't dirty,
//! only `grow`s came since, so the side keeps the mark (`kept`): its events keep the mark's, but a
//! latched SIPI, and its activity is the mark's. The port also seals the side (`seal`) at the end
//! of each hold of a VP that it holds, and only the side's slot's holder unseals it (`sealed`), so
//! while the port holds the VP, or keeps it parked shut, the side stays clean.

// The machine's module is named after it, and only ghost code reads the fields of its state.
#![allow(dead_code, non_snake_case)]

use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::timer::Count;
#[cfg(verus_only)]
use hv_spec::exit::is_sipi;
use hv_spec::state::{Activity, Event};

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// What a stage B VP's APIC side is, as hv-spec's stage B VP takes it: the vLAPIC's registers
/// (`apic`), IA32_APIC_BASE, IA32_TSC_DEADLINE, the timer's count, and the rate of the clock that
/// it counts on; the VP's pending events that the APIC side keeps, with their sources, the IRR's
/// vectors and the NMI's, vector 2; and the VP's activity. `held` is hv's own: the clock value
/// before which the count raises no interrupt (hv-vlapic's `Counter::held`), of which hv-spec's VP
/// knows nothing, since the model lets an interrupt come late.
pub struct LocalView {
    pub apic: Apic,
    pub base: u64,
    pub deadline: u64,
    pub count: Count,
    pub held: nat,
    pub rate: u64,
    pub events: Set<Event>,
    pub activity: Activity,
}

/// The number of writes so far, and the APIC side now, or `None` while the slot holds no stage B
/// VP, and whether a write that isn't a `grow` came since the VP port last marked the side
/// (`dirty`), as one may drop pending events.
pub struct Clock {
    pub time: nat,
    pub now: Option<LocalView>,
    pub dirty: bool,
}

/// Pending events `after` keep every event of `before` but a latched SIPI, which an INIT that
/// latches drops (hv-spec's `env::latch`): more may pend.
pub open spec fn grows(before: Set<Event>, after: Set<Event>) -> bool {
    forall|e: Event| #[trigger] before.contains(e) && !is_sipi(e) ==> after.contains(e)
}

/// APIC side `after` is `before` once a write that only adds pending events, but drops a latched
/// SIPI as an INIT latches (`grows`), took it, and kept its activity: both are sides, or neither is.
pub open spec fn grown(before: Option<LocalView>, after: Option<LocalView>) -> bool {
    match (before, after) {
        (Some(b), Some(a)) => grows(b.events, a.events) && a.activity == b.activity,
        (None, None) => true,
        _ => false,
    }
}

/// What the VP port marks a stage B VP's APIC side with as it holds the side
/// (`LocalHistory::clean`): the side's pending events and its activity.
pub struct Mark {
    pub events: Set<Event>,
    pub activity: Activity,
}

/// The mark of APIC side `v`: its pending events and its activity.
pub open spec fn marks(v: LocalView) -> Mark {
    Mark { events: v.events, activity: v.activity }
}

/// APIC side `v` keeps mark `m`, as one that only `grow`s wrote since the VP port marked it does:
/// its pending events keep `m`'s, but a latched SIPI (`grows`), and its activity is `m`'s.
pub open spec fn keeps(m: Mark, v: LocalView) -> bool {
    grows(m.events, v.events) && v.activity == m.activity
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

            /// The side's pending events and activity as the VP port last marked the side.
            #[sharding(variable)]
            pub mark: Mark,

            /// The side is sealed: no write that marks it dirty comes until its holder unseals
            /// it. Only the side's slot's holder carries it, while it holds the slot: the slot's
            /// run claim (`crate::directory::slot::Claim`), or the VP port, which keeps it while
            /// it holds the VP, or parked it shut. The slot's word keeps it while no claim holds
            /// the slot. So only the slot's holder, the VP port or a dispatch, writes the side but
            /// for deliveries (`grow`). The port seals the side at the end of each of its holds of
            /// a VP that it holds, after it marks the side, so its next hold finds the side clean
            /// (`sealed_clean`) unless a dispatch unsealed it since.
            #[sharding(variable)]
            pub sealed: bool,
        }

        init! {
            initialize() {
                init clock = Clock { time: 0, now: None, dirty: true };
                init history = Map::empty().insert(0, None);
                init mark = Mark { events: Set::empty(), activity: Activity::Active };
                init sealed = false;
            }
        }

        // A write under the lock makes the APIC side `v`, which may drop pending events: it marks
        // the side dirty, so it needs the side unsealed.
        transition! {
            write(v: Option<LocalView>) {
                require !pre.sealed;
                update clock = Clock { time: pre.clock.time + 1, now: v, dirty: true };
                add history (union)= [pre.clock.time + 1 => v];
            }
        }

        // A sender's write under the lock makes the APIC side `v`, which keeps the side's pending
        // events but a latched SIPI, and its activity (`grown`), and leaves the side as dirty as it
        // was.
        transition! {
            grow(v: Option<LocalView>) {
                require grown(pre.clock.now, v);
                update clock = Clock { time: pre.clock.time + 1, now: v, ..pre.clock };
                add history (union)= [pre.clock.time + 1 => v];
            }
        }

        // A hold keeps the entry for now, without a write: the APIC side that it found.
        transition! {
            observe() {
                add history (union)= [pre.clock.time => pre.clock.now];
            }
        }

        // The VP port marks the side under the lock: the mark takes the side's pending events and
        // activity now, and the side isn't dirty.
        transition! {
            clean() {
                require pre.clock.now is Some;
                update clock = Clock { dirty: false, ..pre.clock };
                update mark = marks(pre.clock.now->Some_0);
            }
        }

        // The VP port seals a side that isn't dirty, under the lock.
        transition! {
            seal() {
                require !pre.clock.dirty;
                update sealed = true;
            }
        }

        // The seal's holder unseals the side, for its writes.
        transition! {
            unseal() {
                update sealed = false;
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

        // While only `grow`s came since the port marked the side, the side keeps the mark: its
        // pending events keep the mark's, but a latched SIPI, and its activity is the mark's.
        property! {
            kept() {
                require !pre.clock.dirty;
                assert pre.clock.now matches Some(n) && keeps(pre.mark, n);
            }
        }

        // A sealed side isn't dirty: no write but deliveries came since the port sealed it.
        property! {
            sealed_clean() {
                require pre.sealed;
                assert !pre.clock.dirty;
            }
        }

        /// The history holds every time until now, and now's APIC side.
        #[invariant]
        pub fn recorded(&self) -> bool {
            &&& forall|t: nat| #[trigger] self.history.contains_key(t) <==> t <= self.clock.time
            &&& self.history[self.clock.time] == self.clock.now
        }

        /// While the side isn't dirty, it keeps the mark: its pending events keep the mark's, but a
        /// latched SIPI, and its activity is the mark's.
        #[invariant]
        pub fn marked(&self) -> bool {
            !self.clock.dirty ==> (self.clock.now matches Some(n) && keeps(self.mark, n))
        }

        /// A sealed side isn't dirty.
        #[invariant]
        pub fn clean_sealed(&self) -> bool {
            self.sealed ==> !self.clock.dirty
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
            if !pre.clock.dirty {
                let (n, w) = (pre.clock.now->Some_0.events, v->Some_0.events);
                assert forall|e: Event| #[trigger]
                    pre.mark.events.contains(e) && !is_sipi(e) implies w.contains(e) by {
                    assert(n.contains(e));
                }
            }
        }

        #[inductive(observe)]
        fn observe_inductive(pre: Self, post: Self) {
            assert(post.history =~= pre.history);
        }

        #[inductive(clean)]
        fn clean_inductive(pre: Self, post: Self) {
        }

        #[inductive(seal)]
        fn seal_inductive(pre: Self, post: Self) {
        }

        #[inductive(unseal)]
        fn unseal_inductive(pre: Self, post: Self) {
        }
    }
}
