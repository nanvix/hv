// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The invalidation protocol, as a VerusSync tokenized state machine.
//!
//! `last` is the last generation issued, and `gens` the generation of each partition identifier,
//! which `closed` marks while it's retiring or free: a free identifier keeps its last
//! generation, closed. `rounds` is the last purge round issued. `word` is each
//! CPU's published word, and `purged` the round that each CPU read before it last purged its
//! whole TLB. `local` is each CPU's own state: what it dispatches, the generation that it last
//! flushed for each partition, its TLB, and the round that it read for a purge in progress. The
//! TLB is abstracted as pairs of a partition whose translations the CPU may cache and the
//! generation that the CPU had flushed for it when it cached them: the CPU read them from the
//! partition's EPT at that generation or a later one. `ops` holds what each partition identifier
//! is doing: it's free, live, in an unmap, or retiring. Plain builds compile this module too,
//! with its ghost code erased.

// The machine's module is named after it, and only ghost code reads the fields of its state.
#![allow(dead_code, non_snake_case)]

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
mod spec;

use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

verus! {

/// What a CPU does with the partition that it dispatches.
pub enum Phase {
    /// It dispatches no partition.
    Idle,
    /// It has published partition `p`, and not yet read p's generation.
    Published { p: nat },
    /// It has read generation `g` of partition `p`.
    Checked { p: nat, g: nat },
    /// It runs partition `p`, so it may use and cache p's translations, which its TLB holds
    /// under the generation that it flushed for `p`.
    Inside { p: nat },
}

/// A CPU's own state.
pub struct Local {
    pub phase: Phase,
    /// The generation that the CPU last flushed for each partition that it has flushed.
    pub flushed: Map<nat, nat>,
    /// The CPU's TLB: pairs of a partition whose translations it may cache, and the generation
    /// that it had flushed for the partition when it cached them.
    pub tlb: Set<(nat, nat)>,
    /// The last purge round issued when the CPU began the purge in progress, if any.
    pub purging: Option<nat>,
}

/// A CPU's published word: the partition that it dispatches, and the generation that it last
/// flushed for that partition.
pub struct Word {
    pub partition: Option<nat>,
    pub flushed: nat,
}

/// What a partition identifier is doing.
pub enum Op {
    /// No partition holds the identifier.
    Free,
    /// Its partition is live, with generation `generation`, and no unmap of it is in progress.
    Live { generation: nat },
    /// An unmap gave generation `generation` to the partition, and waits for the CPUs `waiting`.
    Unmap { generation: nat, waiting: Set<nat> },
    /// The partition is closed, and its retirement waits for the CPUs `waiting` to dispatch
    /// another partition.
    Closing { waiting: Set<nat> },
    /// The retirement took purge round `round`, and waits for the CPUs `waiting` to purge their
    /// TLBs in it or a later one.
    Purging { round: nat, waiting: Set<nat> },
}

} // verus!

tokenized_state_machine! {
    ShootdownProtocol {
        fields {
            /// The CPUs.
            #[sharding(constant)]
            pub cpus: Set<nat>,

            /// The last generation issued.
            #[sharding(variable)]
            pub last: nat,

            /// The last purge round issued.
            #[sharding(variable)]
            pub rounds: nat,

            /// The generation of each partition identifier.
            #[sharding(map)]
            pub gens: Map<nat, nat>,

            /// Whether each partition identifier is closed.
            #[sharding(map)]
            pub closed: Map<nat, bool>,

            /// Each CPU's published word.
            #[sharding(map)]
            pub word: Map<nat, Word>,

            /// The last purge round issued when each CPU began its latest purge.
            #[sharding(map)]
            pub purged: Map<nat, nat>,

            /// Each CPU's own state, which only the CPU changes.
            #[sharding(map)]
            pub local: Map<nat, Local>,

            /// What each partition identifier is doing.
            #[sharding(map)]
            pub ops: Map<nat, Op>,
        }

        init! {
            initialize(cpus: Set<nat>, ids: Set<nat>) {
                init cpus = cpus;
                init last = 0;
                init rounds = 0;
                init gens = Map::new(ids, |p: nat| 0nat);
                init closed = Map::new(ids, |p: nat| true);
                init word = Map::new(cpus, |c: nat| Word { partition: None, flushed: 0 });
                init purged = Map::new(cpus, |c: nat| 0nat);
                init local = Map::new(
                    cpus,
                    |c: nat| Local {
                        phase: Phase::Idle,
                        flushed: Map::empty(),
                        tlb: Set::empty(),
                        purging: None,
                    },
                );
                init ops = Map::new(ids, |p: nat| Op::Free);
            }
        }

        // Partition `p` is created, with the next generation, and opens.
        transition! {
            create(p: nat) {
                remove ops -= [p => Op::Free];
                update last = pre.last + 1;
                remove gens -= [p => let _g];
                add gens += [p => pre.last + 1];
                remove closed -= [p => let _c];
                add closed += [p => false];
                add ops += [p => Op::Live { generation: pre.last + 1 }];
            }
        }

        // CPU `c` publishes that it dispatches partition `p`.
        transition! {
            publish(c: nat, p: nat) {
                remove local -= [c => let l];
                remove word -= [c => let _w];
                let next = Local { phase: Phase::Published { p }, ..l };
                add word += [c => next.word()];
                add local += [c => next];
            }
        }

        // CPU `c` reads the generation of the partition that it dispatches, which isn't closed.
        transition! {
            check(c: nat, p: nat) {
                remove local -= [c => let l];
                require l.phase.partition() == Some(p);
                have gens >= [p => let g];
                have closed >= [p => false];
                add local += [c => Local { phase: Phase::Checked { p, g }, ..l }];
            }
        }

        // CPU `c` flushes the translations of the partition that it dispatches, at the
        // generation that it read, and shows it.
        transition! {
            flush(c: nat, p: nat, g: nat) {
                remove local -= [c => let l];
                require l.phase == (Phase::Checked { p, g });
                remove word -= [c => let _w];
                add word += [c => l.flush(p, g).word()];
                add local += [c => l.flush(p, g)];
            }
        }

        // CPU `c` enters partition `p`, having flushed it at the generation that it read. From
        // then on, it may cache p's translations, under the generation that it flushed.
        transition! {
            enter(c: nat, p: nat, g: nat) {
                remove local -= [c => let l];
                require l.phase == (Phase::Checked { p, g });
                require l.flushed_gen(p) >= g;
                add local += [c => Local {
                    phase: Phase::Inside { p },
                    tlb: l.tlb.insert((p, l.flushed_gen(p))),
                    ..l
                }];
            }
        }

        // An unmap of partition `p`, done with its EPT, gives the partition the next generation,
        // and waits for every CPU. An unmap in progress may take a newer one, as each rep of a
        // call does, and then waits for every CPU again.
        transition! {
            bump(p: nat) {
                remove ops -= [p => let op];
                require op is Live || op is Unmap;
                update last = pre.last + 1;
                remove gens -= [p => let _g];
                add gens += [p => pre.last + 1];
                add ops += [p => Op::Unmap { generation: pre.last + 1, waiting: pre.cpus }];
            }
        }

        // The unmap of partition `p` reads the word of CPU `c`: another partition, or `p`
        // flushed at the unmap's generation or later.
        transition! {
            observe(p: nat, c: nat) {
                remove ops -= [p => let op];
                require op is Unmap;
                have word >= [c => let w];
                require w.partition != Some(p) || w.flushed >= op.generation();
                add ops += [p => Op::Unmap {
                    generation: op.generation(),
                    waiting: op.waiting().remove(c),
                }];
            }
        }

        // The unmap of partition `p` has seen every CPU.
        transition! {
            finish(p: nat) {
                remove ops -= [p => let op];
                require op is Unmap && op.waiting().is_empty();
                add ops += [p => Op::Live { generation: op.generation() }];
            }
        }

        // The retirement of partition `p` closes it, so that no CPU reads its generation again,
        // and waits for every CPU to dispatch another partition.
        transition! {
            close(p: nat) {
                remove ops -= [p => let op];
                require op is Live;
                remove closed -= [p => false];
                add closed += [p => true];
                add ops += [p => Op::Closing { waiting: pre.cpus }];
            }
        }

        // The retirement of partition `p` reads the word of CPU `c`: another partition.
        transition! {
            observe_left(p: nat, c: nat) {
                remove ops -= [p => let op];
                require op is Closing;
                have word >= [c => let w];
                require w.partition != Some(p);
                add ops += [p => Op::Closing { waiting: op.waiting().remove(c) }];
            }
        }

        // The retirement of partition `p`, which every CPU has left, takes the next purge round,
        // and waits for every CPU to purge its TLB in it.
        transition! {
            retire(p: nat) {
                remove ops -= [p => let op];
                require op is Closing && op.waiting().is_empty();
                update rounds = pre.rounds + 1;
                add ops += [p => Op::Purging { round: pre.rounds + 1, waiting: pre.cpus }];
            }
        }

        // CPU `c` reads the last purge round issued, before it purges its TLB.
        transition! {
            begin_purge(c: nat) {
                remove local -= [c => let l];
                add local += [c => Local { purging: Some(pre.rounds), ..l }];
            }
        }

        // CPU `c` purges its whole TLB, and shows the round that it read before. If it runs a
        // partition, it caches the partition's translations again as it goes on running it.
        transition! {
            purge(c: nat) {
                remove local -= [c => let l];
                require l.purging is Some;
                remove purged -= [c => let _r];
                add purged += [c => l.purging->0];
                add local += [c => Local { tlb: l.purged(), purging: None, ..l }];
            }
        }

        // The retirement of partition `p` reads CPU `c`'s latest purge: in the retirement's
        // round or a later one.
        transition! {
            observe_purged(p: nat, c: nat) {
                remove ops -= [p => let op];
                require op is Purging;
                have purged >= [c => let r];
                require r >= op.round();
                add ops += [p => Op::Purging { round: op.round(), waiting: op.waiting().remove(c) }];
            }
        }

        // The retirement of partition `p` has seen every CPU purge, so its identifier is free. It
        // keeps its last generation, closed.
        transition! {
            free(p: nat) {
                remove ops -= [p => let op];
                require op is Purging && op.waiting().is_empty();
                add ops += [p => Op::Free];
            }
        }

        // A partition that's live or in an unmap isn't closed.
        property! {
            open(p: nat) {
                have ops >= [p => let op];
                require op is Live || op is Unmap;
                have closed >= [p => let c];
                assert(!c);
            }
        }

        /// The CPUs have words, purges, and states, and the partition identifiers have
        /// generations and closed marks.
        #[invariant]
        pub fn shapes(&self) -> bool {
            &&& self.word.dom() == self.cpus
            &&& self.purged.dom() == self.cpus
            &&& self.local.dom() == self.cpus
            &&& self.gens.dom() == self.ops.dom()
            &&& self.closed.dom() == self.ops.dom()
        }

        /// No generation or purge round is newer than the last one issued, and a partition's
        /// live or unmap state holds its generation.
        #[invariant]
        pub fn generations(&self) -> bool {
            &&& forall|p: nat| #[trigger] self.gens.contains_key(p) ==> self.gens[p] <= self.last
            &&& forall|p: nat| #[trigger]
                self.ops.contains_key(p) ==> self.ops[p].ok(self.gens[p])
                    && self.ops[p].round() <= self.rounds
            &&& forall|c: nat| #[trigger]
                self.purged.contains_key(c) ==> self.purged[c] <= self.rounds
            &&& forall|c: nat| #[trigger]
                self.local.contains_key(c) && self.local[c].purging is Some
                    ==> self.local[c].purging->0 <= self.rounds
        }

        /// A partition identifier is closed exactly while it's retiring or free.
        #[invariant]
        pub fn closing(&self) -> bool {
            forall|p: nat| #[trigger]
                self.closed.contains_key(p) ==> (self.closed[p] <==> (self.ops[p] is Closing
                    || self.ops[p] is Purging || self.ops[p] is Free))
        }

        /// Each CPU's state is well formed, and its word is the one that it publishes.
        #[invariant]
        pub fn locals(&self) -> bool {
            forall|c: nat| #[trigger]
                self.local.contains_key(c) ==> {
                    &&& self.local[c].ok(self.gens, self.last)
                    &&& self.word[c] == self.local[c].word()
                }
        }

        /// Every CPU is fresh for the generation of each partition, but those that an unmap in
        /// progress hasn't seen yet.
        #[invariant]
        pub fn freshness(&self) -> bool {
            forall|c: nat, p: nat|
                #![trigger self.local[c], self.ops[p]]
                self.local.contains_key(c) && self.ops.contains_key(p) ==> match self.ops[p] {
                    Op::Unmap { generation, waiting } => !waiting.contains(c)
                        ==> self.local[c].fresh(p, generation),
                    _ => self.local[c].fresh(p, self.gens[p]),
                }
        }

        /// Once the retirement of a partition has seen a CPU dispatch another partition, the CPU
        /// doesn't run the partition, and once it has seen a purge of the CPU in the
        /// retirement's round or a later one, the CPU caches none of the partition's
        /// translations. No CPU runs a free identifier's partition or caches its translations.
        #[invariant]
        pub fn retirement(&self) -> bool {
            forall|c: nat, p: nat|
                #![trigger self.local[c], self.ops[p]]
                self.local.contains_key(c) && self.ops.contains_key(p) ==> match self.ops[p] {
                    Op::Closing { waiting } => !waiting.contains(c) ==> !self.local[c].runs(p),
                    Op::Purging { round, waiting } => {
                        &&& !self.local[c].runs(p)
                        &&& (!waiting.contains(c) || self.purged[c] >= round)
                            ==> self.local[c].clean(p)
                    },
                    Op::Free => !self.local[c].runs(p) && self.local[c].clean(p),
                    _ => true,
                }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, cpus: Set<nat>, ids: Set<nat>) {}

        #[inductive(create)]
        fn create_inductive(pre: Self, post: Self, p: nat) {}

        #[inductive(publish)]
        fn publish_inductive(pre: Self, post: Self, c: nat, p: nat) {}

        #[inductive(check)]
        fn check_inductive(pre: Self, post: Self, c: nat, p: nat) {}

        #[inductive(flush)]
        fn flush_inductive(pre: Self, post: Self, c: nat, p: nat, g: nat) {}

        #[inductive(enter)]
        fn enter_inductive(pre: Self, post: Self, c: nat, p: nat, g: nat) {}

        #[inductive(bump)]
        fn bump_inductive(pre: Self, post: Self, p: nat) {}

        #[inductive(observe)]
        fn observe_inductive(pre: Self, post: Self, p: nat, c: nat) {}

        #[inductive(finish)]
        fn finish_inductive(pre: Self, post: Self, p: nat) {}

        #[inductive(close)]
        fn close_inductive(pre: Self, post: Self, p: nat) {}

        #[inductive(observe_left)]
        fn observe_left_inductive(pre: Self, post: Self, p: nat, c: nat) {}

        #[inductive(retire)]
        fn retire_inductive(pre: Self, post: Self, p: nat) {}

        #[inductive(begin_purge)]
        fn begin_purge_inductive(pre: Self, post: Self, c: nat) {}

        #[inductive(purge)]
        fn purge_inductive(pre: Self, post: Self, c: nat) {}

        #[inductive(observe_purged)]
        fn observe_purged_inductive(pre: Self, post: Self, p: nat, c: nat) {}

        #[inductive(free)]
        fn free_inductive(pre: Self, post: Self, p: nat) {}
    }
}
