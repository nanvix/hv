// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partition table's EPT generations (hv-partition's `Shootdown` port) over hv-shootdown's
//! protocol (docs/PLAN.md §4.5, T4).
//!
//! hv runs one protocol for all its CPUs and partition identifiers, which `start` splits three
//! ways. The CPUs share their words, the identifiers' generation words, and the purge rounds
//! (`Shared`), which dispatches and NMIs read without the partition table's lock. The partition
//! table holds the generations' counter and each identifier's slot under its lock (`Table`, the
//! port). Each CPU keeps its own dispatcher. The root's identifier is live from the start, with
//! the first generation. hv stops if the generations run out, after 2^48 of them, since no
//! partition call may fail for that.

use alloc::vec::Vec;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

use hv_partition::ports::Shootdown as Port;
use hv_shootdown::Shootdown;
use hv_shootdown::cpu::{Dispatcher, Words};
use hv_shootdown::partition::{Counter, Generation, Kick, Purge, Slot};
#[cfg(verus_only)]
use hv_shootdown::protocol::{Local, Op};
#[cfg(verus_only)]
use hv_shootdown::refinement::start_state;
#[cfg(verus_only)]
use hv_shootdown::words::MAX_PARTITION;

#[cfg(test)]
mod tests;

verus! {

/// The root's partition identifier (hv-spec's `ROOT`).
pub const ROOT: u16 = 0;

/// What the protocol needs from hv besides its words: kicks, purges, and a way to stop.
pub trait Cpus: Kick + Purge {
    /// Stops hv for good, as the protocol can't go on: the generations ran out, or the partition
    /// table asked for an identifier beyond the protocol's.
    fn stop(&self) -> !;
}

/// The protocol's parts that every CPU reads without the partition table's lock: its instance and
/// purge rounds, each CPU's words, and each partition identifier's generation word.
pub struct Shared {
    shootdown: Shootdown,
    words: Vec<Words>,
    generations: Vec<Generation>,
}

/// The protocol's parts that the partition table holds under its lock, before it has a `Table`:
/// the generations' counter and each identifier's slot.
pub struct Owned {
    counter: Counter,
    slots: Vec<Slot>,
}

/// The partition table's EPT generations, over a protocol whose shared parts it reads, with `cpus`
/// for its kicks and purges.
pub struct Table<'a, C: Cpus> {
    held: Option<Held<'a>>,
    cpus: C,
}

/// The table's parts of the protocol: the generations' counter and each identifier's slot, and the
/// shared parts. The port's calls have no well-formedness precondition, so these parts carry it as
/// a type invariant. A call moves them out and back rather than borrow their fields mutably, which
/// Verus allows only into calls that can't unwind (`no_unwind`), as hv-shootdown's aren't marked.
struct Held<'a> {
    counter: Counter,
    slots: Vec<Slot>,
    shared: &'a Shared,
}

/// The protocol on CPUs 0 to `cpus - 1`, with the partition identifiers below `ids`, all free:
/// what the CPUs share, what the partition table holds, and each CPU's dispatcher.
pub fn start(cpus: usize, ids: u16) -> (r: (Shared, Owned, Vec<Dispatcher>))
    requires
        1 <= ids <= MAX_PARTITION + 1,
    ensures
        r.0.cpus() == cpus,
        r.0.ids() == ids,
        r.1.fits(r.0),
        r.2.len() == cpus,
        forall|c: int|
            #![trigger r.2[c]]
            0 <= c < cpus ==> {
                &&& r.2[c].wf()
                &&& r.2[c].cpu() == c
                &&& r.2[c].ids() == ids
                &&& r.2[c].instance_id() == r.0.instance_id()
                &&& r.2[c].local() == Local::idle()
            },
{
    let parts = hv_shootdown::new(cpus, ids);
    let shared = Shared {
        shootdown: parts.shootdown,
        words: parts.words,
        generations: parts.generations,
    };
    (shared, Owned { counter: parts.counter, slots: parts.slots }, parts.dispatchers)
}

impl Shared {
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        &&& forall|c: int|
            #![trigger self.words[c]]
            0 <= c < self.words.len() ==> self.words[c].cpu() == c && self.words[c].instance_id()
                == self.shootdown.instance_id()
        &&& forall|p: int|
            #![trigger self.generations[p]]
            0 <= p < self.generations.len() ==> self.generations[p].partition() == p
                && self.generations[p].instance_id() == self.shootdown.instance_id()
    }

    pub closed spec fn instance_id(&self) -> InstanceId {
        self.shootdown.instance_id()
    }

    /// The CPUs that the protocol runs on: those below it.
    pub closed spec fn cpus(&self) -> nat {
        self.words.len() as nat
    }

    /// The partition identifiers: those below it.
    pub closed spec fn ids(&self) -> nat {
        self.generations.len() as nat
    }

    /// The protocol's instance and purge rounds.
    pub fn shootdown(&self) -> (s: &Shootdown)
        ensures
            s.instance_id() == self.instance_id(),
    {
        &self.shootdown
    }

    /// Every CPU's words, by index.
    pub fn all_words(&self) -> (w: &[Words])
        ensures
            w.len() == self.cpus(),
            forall|c: int|
                #![trigger w[c]]
                0 <= c < w.len() ==> w[c].cpu() == c && w[c].instance_id() == self.instance_id(),
    {
        proof {
            use_type_invariant(self);
        }
        self.words.as_slice()
    }

    /// CPU `cpu`'s words.
    pub fn words(&self, cpu: usize) -> (w: &Words)
        requires
            cpu < self.cpus(),
        ensures
            w.cpu() == cpu,
            w.instance_id() == self.instance_id(),
    {
        proof {
            use_type_invariant(self);
        }
        &self.words[cpu]
    }

    /// Partition `p`'s generation word.
    pub fn generation(&self, p: u16) -> (g: &Generation)
        requires
            p < self.ids(),
        ensures
            g.partition() == p,
            g.instance_id() == self.instance_id(),
    {
        proof {
            use_type_invariant(self);
        }
        &self.generations[p as usize]
    }
}

impl Owned {
    /// These are the table's parts of the protocol whose shared parts are `shared`, with every
    /// identifier free, and having taken no generation yet.
    pub closed spec fn fits(&self, shared: Shared) -> bool {
        &&& self.counter.wf()
        &&& self.counter@ == 0
        &&& self.counter.instance_id() == shared.instance_id()
        &&& 1 <= self.slots.len() == shared.ids()
        &&& forall|p: int|
            #![trigger self.slots[p]]
            0 <= p < self.slots.len() ==> {
                &&& self.slots[p].wf()
                &&& self.slots[p].id() == p
                &&& self.slots[p].op() is Free
                &&& self.slots[p].last() == 0
                &&& self.slots[p].instance_id() == shared.instance_id()
                &&& self.slots[p].cpus() == Set::<nat>::range(0, shared.cpus())
            }
    }
}

impl<'a> Held<'a> {
    /// Each slot is its identifier's, in the protocol that `shared` belongs to, and free, live, or
    /// in an unmap that waits for some of the CPUs.
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        &&& self.counter.wf()
        &&& self.counter.instance_id() == self.shared.instance_id()
        &&& self.slots.len() == self.shared.ids()
        &&& forall|p: int|
            #![trigger self.slots[p]]
            0 <= p < self.slots.len() ==> {
                &&& self.slots[p].wf()
                &&& self.slots[p].id() == p
                &&& self.slots[p].instance_id() == self.shared.instance_id()
                &&& self.slots[p].cpus() == Set::<nat>::range(0, self.shared.cpus())
                &&& self.slots[p].op() is Free || self.slots[p].op() is Live
                    || self.slots[p].op() is Unmap
                &&& self.slots[p].op() is Unmap ==> self.slots[p].op().waiting().subset_of(
                    self.slots[p].cpus(),
                )
            }
    }

    spec fn generation(&self, p: nat) -> Option<nat> {
        if p < self.slots.len() && (self.slots[p as int].op() is Live
            || self.slots[p as int].op() is Unmap) {
            Some(self.slots[p as int].op().generation())
        } else {
            None
        }
    }

    spec fn pending(&self, p: nat) -> bool {
        p < self.slots.len() && self.slots[p as int].op() is Unmap
    }

    /// What identifier `p` is doing between the port's calls: its slot's operation, which the type
    /// invariant keeps free, live, or in an unmap.
    spec fn op(&self, p: nat) -> Op {
        let op = self.slots[p as int].op();
        if op is Live || op is Unmap {
            op
        } else {
            Op::Free
        }
    }

    /// The generation of identifier `p`: its partition's while it's live or in an unmap, and
    /// otherwise the last one that it took.
    spec fn latest(&self, p: nat) -> nat {
        let op = self.slots[p as int].op();
        if op is Live || op is Unmap {
            op.generation()
        } else {
            self.slots[p as int].last()
        }
    }
}

impl<'a, C: Cpus> Table<'a, C> {
    /// The table of the protocol whose shared parts are `shared` and whose other parts are
    /// `owned`, with `cpus` for its kicks and purges. The root's identifier is live, with the
    /// first generation, and the others are free: the identifiers' operations and generations are
    /// those of the protocol's state when hv starts (`start_state`), whose invariant hv-shootdown
    /// proves (`lemma_start_state`).
    pub fn new(owned: Owned, shared: &'a Shared, cpus: C) -> (t: Self)
        requires
            owned.fits(*shared),
        ensures
            t.last() == 1,
            t.ops() == start_state(shared.cpus(), shared.ids()).ops,
            t.gens() == start_state(shared.cpus(), shared.ids()).gens,
            forall|p: nat| #[trigger] t.generation(p) is Some <==> p == ROOT as nat,
            forall|p: nat| !#[trigger] t.pending(p),
    {
        let Owned { counter: mut c, slots: mut s } = owned;
        proof {
            use_type_invariant(shared);
        }
        if c.create(&mut s[0], shared.generation(ROOT)).is_err() {
            cpus.stop();
        }
        let t = Table { held: Some(Held { counter: c, slots: s, shared }), cpus };
        proof {
            broadcast use vstd::set_lib::range_set_properties;

            let start = start_state(shared.cpus(), shared.ids());
            assert(t.ops() =~= start.ops);
            assert(t.gens() =~= start.gens);
        }
        t
    }

    /// Takes the table's parts out for a call, which puts them back.
    fn take(&mut self) -> (h: Held<'a>)
        ensures
            old(self).held == Some(h),
            final(self).held is None,
            final(self).cpus == old(self).cpus,
    {
        match self.held.take() {
            Some(held) => held,
            None => self.cpus.stop(),
        }
    }
}

impl<'a, C: Cpus> Port for Table<'a, C> {
    closed spec fn last(&self) -> nat {
        match self.held {
            Some(held) => held.counter@,
            None => 0,
        }
    }

    closed spec fn generation(&self, p: nat) -> Option<nat> {
        match self.held {
            Some(held) => held.generation(p),
            None => None,
        }
    }

    closed spec fn pending(&self, p: nat) -> bool {
        match self.held {
            Some(held) => held.pending(p),
            None => false,
        }
    }

    closed spec fn ops(&self) -> Map<nat, Op> {
        match self.held {
            Some(held) => Map::new(
                Set::<nat>::range(0, held.slots.len() as nat),
                |p: nat| held.op(p),
            ),
            None => Map::empty(),
        }
    }

    closed spec fn gens(&self) -> Map<nat, nat> {
        match self.held {
            Some(held) => Map::new(
                Set::<nat>::range(0, held.slots.len() as nat),
                |p: nat| held.latest(p),
            ),
            None => Map::empty(),
        }
    }

    proof fn lemma_view(&self) {
        broadcast use vstd::set_lib::range_set_properties;

        assert(self.ops().dom() =~= self.gens().dom());
    }

    fn create(&mut self, p: u16) -> (generation: u64) {
        let held = self.take();
        proof {
            use_type_invariant(&held);
            use_type_invariant(held.shared);
        }
        let Held { counter: mut c, slots: mut s, shared: sh } = held;
        if p as usize >= s.len() {
            self.cpus.stop();
        }
        let generation = match c.create(&mut s[p as usize], sh.generation(p)) {
            Ok(generation) => generation,
            Err(_) => self.cpus.stop(),
        };
        self.held = Some(Held { counter: c, slots: s, shared: sh });
        generation
    }

    fn bump(&mut self, p: u16) -> (generation: u64) {
        let held = self.take();
        proof {
            use_type_invariant(&held);
            use_type_invariant(held.shared);
        }
        let Held { counter: mut c, slots: mut s, shared: sh } = held;
        let generation = match c.bump(&mut s[p as usize], sh.generation(p)) {
            Ok(generation) => generation,
            Err(_) => self.cpus.stop(),
        };
        self.held = Some(Held { counter: c, slots: s, shared: sh });
        generation
    }

    fn wait(&mut self, p: u16) {
        let held = self.take();
        proof {
            use_type_invariant(&held);
            use_type_invariant(held.shared);
        }
        let Held { counter: c, slots: mut s, shared: sh } = held;
        s[p as usize].wait(sh.all_words(), &self.cpus);
        self.held = Some(Held { counter: c, slots: s, shared: sh });
    }

    fn retire(&mut self, p: u16) {
        let held = self.take();
        proof {
            use_type_invariant(&held);
            use_type_invariant(held.shared);
        }
        let Held { counter: c, slots: mut s, shared: sh } = held;
        s[p as usize].retire(
            sh.generation(p),
            sh.shootdown(),
            sh.all_words(),
            &self.cpus,
            &self.cpus,
        );
        self.held = Some(Held { counter: c, slots: s, shared: sh });
    }
}

} // verus!
