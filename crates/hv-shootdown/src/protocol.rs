// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The invalidation protocol, as a VerusSync tokenized state machine.
//!
//! `last` is the last generation issued, and `gens` the generation of each live partition. `word`
//! is each CPU's published word, and `local` each CPU's own state: what it dispatches, the
//! generation that it last flushed for each partition, and its TLB. The TLB is abstracted as
//! pairs of a partition whose translations the CPU may cache and the generation that the CPU had
//! flushed for it when it cached them: the CPU read them from the partition's EPT at that
//! generation or a later one. `ops` holds what each partition identifier is doing: it's free,
//! live, or in an unmap. Plain builds compile this module too, with its ghost code erased.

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
    /// It runs partition `p`, so it may use and cache p's translations.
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
    /// Its partition is live, and no unmap of it is in progress.
    Live,
    /// An unmap took generation `generation`, which it hasn't yet given to the partition.
    Issued { generation: nat },
    /// An unmap gave generation `generation` to the partition, and waits for the CPUs `waiting`.
    Unmap { generation: nat, waiting: Set<nat> },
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

            /// The generation of each live partition.
            #[sharding(map)]
            pub gens: Map<nat, nat>,

            /// Each CPU's published word.
            #[sharding(map)]
            pub word: Map<nat, Word>,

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
                init gens = Map::empty();
                init word = Map::new(cpus, |c: nat| Word { partition: None, flushed: 0 });
                init local = Map::new(
                    cpus,
                    |c: nat| Local { phase: Phase::Idle, flushed: Map::empty(), tlb: Set::empty() },
                );
                init ops = Map::new(ids, |p: nat| Op::Free);
            }
        }

        // Partition `p` is created, with the next generation.
        transition! {
            create(p: nat) {
                remove ops -= [p => Op::Free];
                update last = pre.last + 1;
                add gens += [p => pre.last + 1];
                add ops += [p => Op::Live];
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

        // CPU `c` reads the generation of the partition that it dispatches.
        transition! {
            check(c: nat, p: nat) {
                remove local -= [c => let l];
                require l.phase.partition() == Some(p);
                have gens >= [p => let g];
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

        // CPU `c` enters partition `p`, having flushed it at the generation that it read.
        transition! {
            enter(c: nat, p: nat, g: nat) {
                remove local -= [c => let l];
                require l.phase == (Phase::Checked { p, g });
                require l.flushed_gen(p) >= g;
                add local += [c => Local { phase: Phase::Inside { p }, ..l }];
            }
        }

        // CPU `c` caches translations of the partition that it runs.
        transition! {
            fill(c: nat, p: nat) {
                remove local -= [c => let l];
                require l.phase == (Phase::Inside { p });
                add local += [c => Local { tlb: l.tlb.insert((p, l.flushed_gen(p))), ..l }];
            }
        }

        // An unmap of partition `p`, done with its EPT, takes the next generation.
        transition! {
            issue(p: nat) {
                remove ops -= [p => Op::Live];
                update last = pre.last + 1;
                add ops += [p => Op::Issued { generation: pre.last + 1 }];
            }
        }

        // The unmap gives its generation to partition `p`, and waits for every CPU.
        transition! {
            bump(p: nat) {
                remove ops -= [p => let op];
                require op is Issued;
                remove gens -= [p => let _g];
                add gens += [p => op.generation()];
                add ops += [p => Op::Unmap { generation: op.generation(), waiting: pre.cpus }];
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
                add ops += [p => Op::Live];
            }
        }

        /// The CPUs have words and states, and the identifiers that aren't free have
        /// generations.
        #[invariant]
        pub fn shapes(&self) -> bool {
            &&& self.word.dom() == self.cpus
            &&& self.local.dom() == self.cpus
            &&& forall|p: nat| #[trigger] self.gens.contains_key(p) ==> self.ops.contains_key(p)
            &&& forall|p: nat| #[trigger]
                self.ops.contains_key(p) ==> (self.gens.contains_key(p) <==> !(self.ops[p] is Free))
        }

        /// No generation is newer than the last one issued, and an unmap's generation is newer
        /// than its partition's until the unmap gives it to the partition.
        #[invariant]
        pub fn generations(&self) -> bool {
            &&& forall|p: nat| #[trigger] self.gens.contains_key(p) ==> self.gens[p] <= self.last
            &&& forall|p: nat| #[trigger]
                self.ops.contains_key(p) ==> self.ops[p].ok(self.gens[p], self.last)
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

        #[inductive(fill)]
        fn fill_inductive(pre: Self, post: Self, c: nat, p: nat) {}

        #[inductive(issue)]
        fn issue_inductive(pre: Self, post: Self, p: nat) {}

        #[inductive(bump)]
        fn bump_inductive(pre: Self, post: Self, p: nat) {}

        #[inductive(observe)]
        fn observe_inductive(pre: Self, post: Self, p: nat, c: nat) {}

        #[inductive(finish)]
        fn finish_inductive(pre: Self, post: Self, p: nat) {}
    }
}
