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

#[cfg(verus_keep_ghost)]
use crate::protocol::Op;
use crate::protocol::ShootdownProtocol;
use crate::words::{self, MAX_GENERATION};

verus! {

/// The generations ran out: the counter reached [`MAX_GENERATION`].
#[derive(Debug, PartialEq, Eq)]
pub struct Exhausted;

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
        word: AtomicU64<_, (ShootdownProtocol::gens, ShootdownProtocol::closed), _>,
        // Only ghost code reads them, and plain builds erase ghost code.
        #[allow(dead_code)]
        instance: Tracked<ShootdownProtocol::Instance>,
        #[allow(dead_code)]
        partition: Ghost<nat>,
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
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
    pub fn create(&mut self, slot: &mut Slot) -> (r: Result<Generation, Exhausted>)
        requires
            old(self).wf(),
            old(slot).wf(),
            old(slot).op() is Free,
            old(slot).instance_id() == old(self).instance_id(),
        ensures
            final(self).wf(),
            final(slot).wf(),
            final(self).instance_id() == old(self).instance_id(),
            final(slot).instance_id() == old(slot).instance_id(),
            final(slot).cpus() == old(slot).cpus(),
            final(slot).id() == old(slot).id(),
            match r {
                Ok(generation) => {
                    &&& final(self)@ == old(self)@ + 1
                    &&& final(slot).op() == (Op::Live { generation: final(self)@ })
                    &&& generation.partition() == old(slot).id()
                    &&& generation.instance_id() == old(self).instance_id()
                },
                Err(_) => {
                    &&& old(self)@ == MAX_GENERATION
                    &&& final(self)@ == old(self)@
                    &&& final(slot).op() == old(slot).op()
                },
            },
    {
        if self.last == MAX_GENERATION {
            return Err(Exhausted);
        }
        self.last += 1;
        let ghost id = slot.id();
        let tracked op = slot.token.borrow_mut().tracked_take();
        let tracked (Tracked(gens), Tracked(closed), Tracked(op)) = slot.instance.borrow().create(
            id,
            self.token.borrow_mut(),
            op,
        );
        let tracked op = Some(op);
        slot.token = Tracked(op);
        let word = words::generation_word(self.last, false);
        let tracked instance = slot.instance.borrow().clone();
        let instance = Tracked(instance);
        let partition = Ghost(id);
        Ok(
            Generation {
                word: AtomicU64::new(Ghost((instance, partition)), word, Tracked((gens, closed))),
                instance,
                partition,
            },
        )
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
        Ok(self.last)
    }
}

impl Generation {
    /// The partition whose generation the word holds.
    pub closed spec fn partition(&self) -> nat {
        self.partition@
    }

    pub closed spec fn instance_id(&self) -> InstanceId {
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
    /// The free slot that holds the token `op`.
    pub(crate) fn new(
        Tracked(op): Tracked<ShootdownProtocol::ops>,
        Tracked(instance): Tracked<ShootdownProtocol::Instance>,
    ) -> (r: Slot)
        requires
            op.instance_id() == instance.id(),
            op.value() is Free,
        ensures
            r.wf(),
            r.id() == op.key(),
            r.op() is Free,
            r.instance_id() == instance.id(),
            r.cpus() == instance.cpus(),
    {
        let tracked op = Some(op);
        Slot { token: Tracked(op), instance: Tracked(instance) }
    }

    /// The slot holds its identifier's token.
    pub closed spec fn wf(&self) -> bool {
        &&& self.token@ is Some
        &&& self.token@->0.instance_id() == self.instance@.id()
    }

    /// What the identifier is doing.
    pub closed spec fn op(&self) -> Op {
        self.token@->0.value()
    }

    /// The partition identifier.
    pub closed spec fn id(&self) -> nat {
        self.token@->0.key()
    }

    pub closed spec fn instance_id(&self) -> InstanceId {
        self.instance@.id()
    }

    /// The CPUs that the protocol runs on.
    pub closed spec fn cpus(&self) -> Set<nat> {
        self.instance@.cpus()
    }
}

} // verus!
