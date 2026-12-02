// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partition table's side of the protocol: the generations' counter, each partition's
//! generation word, and each identifier's slot. The table holds them under its lock.

use vstd::atomic_ghost::AtomicU64;
use vstd::atomic_with_ghost;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

#[cfg(test)]
mod tests;

use crate::cpu::Words;
#[cfg(verus_keep_ghost)]
use crate::protocol::Op;
use crate::protocol::ShootdownProtocol;
#[cfg(verus_keep_ghost)]
use crate::words::MAX_PARTITION;
use crate::words::{self, MAX_GENERATION, partition_of};

verus! {

/// The generations ran out: the counter reached [`MAX_GENERATION`].
#[derive(Debug, PartialEq, Eq)]
pub struct Exhausted;

/// What has a CPU leave the translations of the partition that it runs behind: an NMI, which makes
/// it exit to hv. The protocol's safety doesn't depend on it, only how long [`Slot::wait`] takes,
/// as long as a CPU checks its partition's generation again before it re-enters it. A kick may
/// send nothing while an earlier one is still in flight to the CPU, since that one makes it exit
/// too. `cpu` is the CPU's index among the words that `wait` reads.
pub trait Kick {
    /// Has CPU `cpu` stop running its partition soon.
    fn kick(&self, cpu: usize);
}

/// The counter of the partitions' generations: it issues the next one for each new partition
/// and each unmap.
pub struct Counter {
    last: u64,
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    token: Tracked<ShootdownProtocol::last>,
    #[allow(dead_code)]
    instance: Tracked<ShootdownProtocol::Instance>,
}

struct_with_invariants! {
    /// A partition's generation word, which CPUs read before they enter the partition.
    pub struct Generation {
        pub(crate) word: AtomicU64<_, (ShootdownProtocol::gens, ShootdownProtocol::closed), _>,
        // Only ghost code reads them, and plain builds erase ghost code.
        #[allow(dead_code)]
        pub(crate) instance: Tracked<ShootdownProtocol::Instance>,
        #[allow(dead_code)]
        pub(crate) partition: Ghost<nat>,
    }

    #[verifier::type_invariant]
    pub(crate) open spec fn wf(&self) -> bool {
        invariant on word with (instance, partition)
            is (v: u64, g: (ShootdownProtocol::gens, ShootdownProtocol::closed)) {
            &&& g.0.instance_id() == instance@.id()
            &&& g.0.key() == partition@
            &&& g.0.value() == words::generation_of(v)
            &&& g.1.instance_id() == instance@.id()
            &&& g.1.key() == partition@
            &&& g.1.value() == words::closed_of(v)
        }
    }
}

/// What a partition identifier is doing: it's free, live, in an unmap, or retiring.
pub struct Slot {
    id: u16,
    generation: u64,
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    token: Tracked<Option<ShootdownProtocol::ops>>,
    #[allow(dead_code)]
    instance: Tracked<ShootdownProtocol::Instance>,
}

impl View for Counter {
    type V = nat;

    /// The last generation issued.
    closed spec fn view(&self) -> nat {
        self.last as nat
    }
}

impl Counter {
    /// The counter of a new protocol, which holds the token `last`.
    pub(crate) fn new(
        Tracked(last): Tracked<ShootdownProtocol::last>,
        Tracked(instance): Tracked<ShootdownProtocol::Instance>,
    ) -> (r: Counter)
        requires
            last.instance_id() == instance.id(),
            last.value() == 0,
        ensures
            r.wf(),
            r@ == 0,
            r.instance_id() == instance.id(),
    {
        Counter { last: 0, token: Tracked(last), instance: Tracked(instance) }
    }

    /// The counter is consistent with the protocol's last generation.
    pub closed spec fn wf(&self) -> bool {
        &&& self.token@.instance_id() == self.instance@.id()
        &&& self.token@.value() == self.last as nat
        &&& self.last <= MAX_GENERATION
    }

    pub closed spec fn instance_id(&self) -> InstanceId {
        self.instance@.id()
    }

    /// Gives the partition of free slot `slot` the next generation.
    /// Gives the partition of free slot `slot`, whose generation word is `generation`, the next
    /// generation, and opens the word.
    pub fn create(&mut self, slot: &mut Slot, generation: &Generation) -> (r: Result<
        u64,
        Exhausted,
    >)
        requires
            old(self).wf(),
            old(slot).wf(),
            old(slot).op() is Free,
            old(slot).instance_id() == old(self).instance_id(),
            generation.instance_id() == old(self).instance_id(),
            generation.partition() == old(slot).id(),
        ensures
            final(self).wf(),
            final(slot).wf(),
            final(self).instance_id() == old(self).instance_id(),
            final(slot).instance_id() == old(slot).instance_id(),
            final(slot).cpus() == old(slot).cpus(),
            final(slot).id() == old(slot).id(),
            match r {
                Ok(g) => {
                    &&& g == final(self)@
                    &&& final(self)@ == old(self)@ + 1
                    &&& final(slot).op() == (Op::Live { generation: g as nat })
                },
                Err(_) => {
                    &&& old(self)@ == MAX_GENERATION
                    &&& final(self)@ == old(self)@
                    &&& final(slot).op() == old(slot).op()
                },
            },
    {
        proof {
            use_type_invariant(generation);
        }
        if self.last == MAX_GENERATION {
            return Err(Exhausted);
        }
        self.last += 1;
        let word = words::generation_word(self.last, false);
        let ghost id = slot.id();
        let tracked op = slot.token.borrow_mut().tracked_take();
        let tracked mut next: Option<ShootdownProtocol::ops> = None;
        atomic_with_ghost!(
            &generation.word => store(word);
            ghost g => {
                let tracked (gens, closed) = g;
                let tracked (Tracked(gens), Tracked(closed), Tracked(op)) =
                    slot.instance.borrow().create(id, self.token.borrow_mut(), gens, closed, op);
                next = Some(op);
                g = (gens, closed);
            }
        );
        slot.token = Tracked(next);
        slot.generation = self.last;
        Ok(self.last)
    }

    /// Gives the partition of slot `slot`, whose generation word is `generation`, the next
    /// generation, once an unmap or a narrowing of rights has changed its EPT. It doesn't wait:
    /// the slot is left in an unmap that waits for every CPU, and the call that bumped it must
    /// have it wait for them before the call returns to its caller's partition.
    pub fn bump(&mut self, slot: &mut Slot, generation: &Generation) -> (r: Result<u64, Exhausted>)
        requires
            old(self).wf(),
            old(slot).wf(),
            old(slot).op() is Live || old(slot).op() is Unmap,
            old(slot).instance_id() == old(self).instance_id(),
            generation.instance_id() == old(self).instance_id(),
            generation.partition() == old(slot).id(),
        ensures
            final(self).wf(),
            final(slot).wf(),
            final(self).instance_id() == old(self).instance_id(),
            final(slot).instance_id() == old(slot).instance_id(),
            final(slot).cpus() == old(slot).cpus(),
            final(slot).id() == old(slot).id(),
            match r {
                Ok(g) => {
                    &&& g == final(self)@
                    &&& final(self)@ == old(self)@ + 1
                    &&& final(slot).op() == (Op::Unmap {
                        generation: g as nat,
                        waiting: final(slot).cpus(),
                    })
                },
                Err(_) => {
                    &&& old(self)@ == MAX_GENERATION
                    &&& final(self)@ == old(self)@
                    &&& final(slot).op() == old(slot).op()
                },
            },
    {
        proof {
            use_type_invariant(generation);
        }
        if self.last == MAX_GENERATION {
            return Err(Exhausted);
        }
        self.last += 1;
        let word = words::generation_word(self.last, false);
        let ghost id = slot.id();
        let tracked op = slot.token.borrow_mut().tracked_take();
        let tracked mut next: Option<ShootdownProtocol::ops> = None;
        atomic_with_ghost!(
            &generation.word => store(word);
            ghost g => {
                let tracked (gens, closed) = g;
                slot.instance.borrow().open(id, &closed, &op);
                let tracked (Tracked(gens), Tracked(op)) = slot.instance.borrow().bump(
                    id,
                    self.token.borrow_mut(),
                    gens,
                    op,
                );
                next = Some(op);
                g = (gens, closed);
            }
        );
        slot.token = Tracked(next);
        slot.generation = self.last;
        Ok(self.last)
    }
}

impl Generation {
    /// The generation word of a free identifier, which holds the tokens `gens` and `closed`: its
    /// generation is 0, and it's closed.
    pub(crate) fn new(
        Tracked(gens): Tracked<ShootdownProtocol::gens>,
        Tracked(closed): Tracked<ShootdownProtocol::closed>,
        Tracked(instance): Tracked<ShootdownProtocol::Instance>,
    ) -> (r: Generation)
        requires
            gens.instance_id() == instance.id(),
            closed.instance_id() == instance.id(),
            closed.key() == gens.key(),
            gens.value() == 0,
            closed.value(),
        ensures
            r.partition() == gens.key(),
            r.instance_id() == instance.id(),
    {
        let word = words::generation_word(0, true);
        let partition = Ghost(gens.key());
        let instance = Tracked(instance);
        Generation {
            word: AtomicU64::new(Ghost((instance, partition)), word, Tracked((gens, closed))),
            instance,
            partition,
        }
    }

    /// The partition whose generation the word holds.
    pub open(crate) spec fn partition(&self) -> nat {
        self.partition@
    }

    pub open(crate) spec fn instance_id(&self) -> InstanceId {
        self.instance@.id()
    }

    /// The generation and closed mark that the word holds now.
    pub fn load(&self) -> (r: (u64, bool))
        ensures
            r.0 <= MAX_GENERATION,
    {
        proof {
            use_type_invariant(self);
        }
        let w = atomic_with_ghost!(&self.word => load(); ghost g => {});
        words::read_generation(w)
    }
}

impl Slot {
    /// The free slot of identifier `id`, which holds the token `op`.
    pub(crate) fn new(
        id: u16,
        Tracked(op): Tracked<ShootdownProtocol::ops>,
        Tracked(instance): Tracked<ShootdownProtocol::Instance>,
    ) -> (r: Slot)
        requires
            id <= MAX_PARTITION,
            op.instance_id() == instance.id(),
            op.key() == id as nat,
            op.value() is Free,
        ensures
            r.wf(),
            r.id() == id,
            r.op() is Free,
            r.instance_id() == instance.id(),
            r.cpus() == instance.cpus(),
    {
        let tracked op = Some(op);
        Slot { id, generation: 0, token: Tracked(op), instance: Tracked(instance) }
    }

    /// The slot holds its identifier's token, and its partition's generation while it's live or
    /// in an unmap.
    pub closed spec fn wf(&self) -> bool {
        &&& self.token@ is Some
        &&& self.token@->0.instance_id() == self.instance@.id()
        &&& self.token@->0.key() == self.id as nat
        &&& self.id <= MAX_PARTITION
        &&& self.generation <= MAX_GENERATION
        &&& (self.op() is Live || self.op() is Unmap) ==> self.op().generation()
            == self.generation as nat
    }

    /// What the identifier is doing.
    pub closed spec fn op(&self) -> Op {
        self.token@->0.value()
    }

    /// The partition identifier.
    pub closed spec fn id(&self) -> nat {
        self.id as nat
    }

    pub closed spec fn instance_id(&self) -> InstanceId {
        self.instance@.id()
    }

    /// The CPUs that the protocol runs on.
    pub closed spec fn cpus(&self) -> Set<nat> {
        self.instance@.cpus()
    }

    /// Waits until every CPU dispatches another partition or shows the slot's generation, and
    /// kicks those that don't. Then no CPU that runs the partition can use a translation from
    /// before the generation (T4).
    #[verifier::exec_allows_no_decreases_clause]
    pub fn wait(&mut self, cpus: &[Words], kick: &impl Kick)
        requires
            old(self).wf(),
            old(self).op() is Unmap,
            old(self).op().waiting().subset_of(old(self).cpus()),
            old(self).cpus() == Set::<nat>::range(0, cpus.len() as nat),
            forall|c: int|
                #![trigger cpus[c]]
                0 <= c < cpus.len() ==> cpus[c].cpu() == c && cpus[c].instance_id() == old(
                    self,
                ).instance_id(),
        ensures
            final(self).wf(),
            final(self).instance_id() == old(self).instance_id(),
            final(self).cpus() == old(self).cpus(),
            final(self).id() == old(self).id(),
            final(self).op() == (Op::Live { generation: old(self).op().generation() }),
    {
        let ghost start = self.op();
        let mut c = 0;
        while c < cpus.len()
            invariant
                self.wf(),
                0 <= c <= cpus.len(),
                self.instance_id() == old(self).instance_id(),
                self.id() == old(self).id(),
                self.cpus() == old(self).cpus(),
                self.op() is Unmap,
                self.op().generation() == start.generation(),
                self.op().waiting().subset_of(start.waiting()),
                start.waiting().subset_of(old(self).cpus()),
                old(self).cpus() == Set::<nat>::range(0, cpus.len() as nat),
                forall|d: nat| d < c ==> !#[trigger] self.op().waiting().contains(d),
                forall|d: int|
                    #![trigger cpus[d]]
                    0 <= d < cpus.len() ==> cpus[d].cpu() == d && cpus[d].instance_id() == old(
                        self,
                    ).instance_id(),
            decreases cpus.len() - c,
        {
            if !self.observe(&cpus[c]) {
                kick.kick(c);
                while !self.observe(&cpus[c])
                    invariant
                        self.wf(),
                        0 <= c < cpus.len(),
                        self.instance_id() == old(self).instance_id(),
                        self.id() == old(self).id(),
                        self.cpus() == old(self).cpus(),
                        self.op() is Unmap,
                        self.op().generation() == start.generation(),
                        self.op().waiting().subset_of(start.waiting()),
                        forall|d: nat| d < c ==> !#[trigger] self.op().waiting().contains(d),
                        cpus[c as int].cpu() == c,
                        cpus[c as int].instance_id() == old(self).instance_id(),
                {
                }
            }
            c += 1;
        }
        self.finish(Ghost(cpus.len() as nat));
    }

    /// Reads CPU `words`'s word, and takes the CPU off the unmap's waiting list if it shows
    /// another partition or the unmap's generation.
    fn observe(&mut self, words: &Words) -> (seen: bool)
        requires
            old(self).wf(),
            old(self).op() is Unmap,
            words.instance_id() == old(self).instance_id(),
        ensures
            final(self).wf(),
            final(self).instance_id() == old(self).instance_id(),
            final(self).cpus() == old(self).cpus(),
            final(self).id() == old(self).id(),
            final(self).op() is Unmap,
            final(self).op().generation() == old(self).op().generation(),
            final(self).op().waiting() == if seen {
                old(self).op().waiting().remove(words.cpu())
            } else {
                old(self).op().waiting()
            },
    {
        proof {
            use_type_invariant(words);
        }
        let id = self.id;
        let generation = self.generation;
        let tracked op = self.token.borrow_mut().tracked_take();
        let tracked mut next = None;
        let w =
            atomic_with_ghost!(
            &words.word => load();
            returning w;
            ghost g => {
                let shown = words::word_of(w);
                if shown.partition != Some(id as nat) || shown.flushed >= generation {
                    next = Some(self.instance.borrow().observe(id as nat, words.cpu(), &g, op));
                } else {
                    next = Some(op);
                }
            }
        );
        self.token = Tracked(next);
        partition_of(w) != Some(id) || words::flushed_of(w) >= generation
    }

    /// Ends the unmap, whose waiting list has no CPU below `n` left, when the protocol runs on
    /// CPUs 0 to `n - 1`.
    fn finish(&mut self, Ghost(n): Ghost<nat>)
        requires
            old(self).wf(),
            old(self).op() is Unmap,
            old(self).cpus() == Set::<nat>::range(0, n),
            old(self).op().waiting().subset_of(old(self).cpus()),
            forall|d: nat| d < n ==> !#[trigger] old(self).op().waiting().contains(d),
        ensures
            final(self).wf(),
            final(self).instance_id() == old(self).instance_id(),
            final(self).cpus() == old(self).cpus(),
            final(self).id() == old(self).id(),
            final(self).op() == (Op::Live { generation: old(self).op().generation() }),
    {
        let tracked op = self.token.borrow_mut().tracked_take();
        proof {
            broadcast use vstd::set_lib::range_set_properties;

            assert(op.value().waiting() =~= Set::empty());
        }
        let tracked next = self.instance.borrow().finish(self.id as nat, op);
        let tracked next = Some(next);
        self.token = Tracked(next);
    }
}

} // verus!
