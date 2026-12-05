// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's EPT invalidation protocol (docs/PLAN.md §4.3, §4.5; T4): EPT generations, the lazy flush
//! at dispatch, and the shootdowns that unmaps run.
//!
//! Each partition has an EPT generation, which an unmap renews from one global counter once it
//! has removed or narrowed translations. Each CPU publishes the partition that it dispatches, with
//! the generation that it last flushed for it, in one atomic word. A dispatch publishes before it
//! reads the partition's generation, and flushes the partition's translations if it's behind. An
//! unmap renews the generation before it reads each CPU's word, and waits until every CPU
//! dispatches another partition or shows the new generation, kicking those that don't. So either
//! the unmap sees a CPU, or the CPU sees the new generation: once the unmap is done, no CPU that
//! runs the partition can use a translation from before it. CPUs that don't run it may still
//! cache such translations, but their flushed generation is behind, so they flush before they
//! run it again.
//!
//! Deleting a partition retires it. The retirement closes the partition, so that no dispatch
//! reads its generation again, and waits until every CPU dispatches another partition. It then
//! takes a new purge round from a second counter, and has every CPU purge its whole TLB, each
//! showing the last round that it read before its purge. Once every CPU shows the retirement's
//! round or a later one, no CPU caches the partition's translations, so its identifier, and the
//! hardware tags that stand for it, can be reused.
//!
//! The protocol is a VerusSync tokenized state machine ([`protocol`]), whose invariants give T4.
//! Its shared state lives in atomic words ([`words`]). The code follows it through ghost atomics,
//! as hv-smp's protocols do: each atomic carries the tokens of the protocol's fields that it
//! holds, and the partition table holds the rest under its lock ([`partition`]). Each CPU's word
//! is in [`cpu`]. Under Verus, the `refinement` module relates the protocol's state to hv-spec's
//! CPUs: with no unmap or retirement in progress, the protocol's invariant gives hv-spec's
//! invariant for the CPUs' caches.

#![no_std]

extern crate alloc;

// Only the refinement uses hv-spec, and plain builds leave it out.
use hv_spec as _;

pub mod cpu;
pub mod partition;
pub mod protocol;
#[cfg(verus_keep_ghost)]
pub mod refinement;
pub mod words;

use alloc::vec::Vec;
use vstd::atomic_ghost::AtomicU64;
use vstd::prelude::*;

use cpu::{Dispatcher, Words};
use partition::{Counter, Generation, Slot};
use protocol::ShootdownProtocol;

verus! {

struct_with_invariants! {
    /// The protocol's instance, with the counter of purge rounds, which every CPU reads before
    /// it purges.
    pub struct Shootdown {
        pub(crate) rounds: AtomicU64<_, ShootdownProtocol::rounds, _>,
        // Only ghost code reads it, and plain builds erase ghost code.
        #[allow(dead_code)]
        pub(crate) instance: Tracked<ShootdownProtocol::Instance>,
    }

    #[verifier::type_invariant]
    pub open(crate) spec fn wf(&self) -> bool {
        invariant on rounds with (instance) is (v: u64, g: ShootdownProtocol::rounds) {
            g.instance_id() == instance@.id() && g.value() == v as nat
        }
    }
}

impl Shootdown {
    pub open(crate) spec fn instance_id(&self) -> vstd::tokens::InstanceId {
        self.instance@.id()
    }
}

/// What [`new`] returns.
pub struct Parts {
    /// The protocol's instance and purge rounds, which the CPUs share.
    pub shootdown: Shootdown,
    /// The generations' counter, which the partition table holds under its lock.
    pub counter: Counter,
    /// Each CPU's words, which the CPUs share.
    pub words: Vec<Words>,
    /// Each CPU's dispatcher, which only the CPU uses.
    pub dispatchers: Vec<Dispatcher>,
    /// Each partition identifier's slot, which the partition table holds under its lock.
    pub slots: Vec<Slot>,
    /// Each partition identifier's generation word, which the CPUs share and read outside the
    /// table's lock.
    pub generations: Vec<Generation>,
}

/// The protocol on CPUs 0 to `cpus - 1`, with the partition identifiers 0 to `ids - 1`, all
/// free.
pub fn new(cpus: usize, ids: u16) -> (r: Parts)
    requires
        ids <= words::MAX_PARTITION + 1,
    ensures
        r.counter.wf(),
        r.counter@ == 0,
        r.counter.instance_id() == r.shootdown.instance_id(),
        r.words.len() == cpus,
        r.dispatchers.len() == cpus,
        forall|c: int|
            #![trigger r.words[c]]
            0 <= c < cpus ==> r.words[c].cpu() == c && r.words[c].instance_id()
                == r.shootdown.instance_id(),
        forall|c: int|
            #![trigger r.dispatchers[c]]
            0 <= c < cpus ==> {
                &&& r.dispatchers[c].wf()
                &&& r.dispatchers[c].cpu() == c
                &&& r.dispatchers[c].ids() == ids
                &&& r.dispatchers[c].instance_id() == r.shootdown.instance_id()
                &&& r.dispatchers[c].local() == protocol::Local::idle()
            },
        r.slots.len() == ids,
        r.generations.len() == ids,
        forall|p: int|
            #![trigger r.slots[p]]
            0 <= p < ids ==> {
                &&& r.slots[p].wf()
                &&& r.slots[p].id() == p
                &&& r.slots[p].op() is Free
                &&& r.slots[p].last() == 0
                &&& r.slots[p].instance_id() == r.shootdown.instance_id()
                &&& r.slots[p].cpus() == Set::<nat>::range(0, cpus as nat)
            },
        forall|p: int|
            #![trigger r.generations[p]]
            0 <= p < ids ==> r.generations[p].partition() == p && r.generations[p].instance_id()
                == r.shootdown.instance_id(),
{
    let tracked (
        Tracked(instance),
        Tracked(last),
        Tracked(rounds),
        Tracked(gens),
        Tracked(closed),
        Tracked(word),
        Tracked(purged),
        Tracked(local),
        Tracked(ops),
    ) = ShootdownProtocol::Instance::initialize(
        Set::<nat>::range(0, cpus as nat),
        Set::<nat>::range(0, ids as nat),
    );
    proof {
        broadcast use vstd::set_lib::range_set_properties;

        words::proofs::lemma_zero();
    }
    let tracked mut word = word;
    let tracked mut purged = purged;
    let tracked mut local = local;
    let mut all: Vec<Words> = Vec::with_capacity(cpus);
    let mut dispatchers: Vec<Dispatcher> = Vec::with_capacity(cpus);
    let mut c: usize = 0;
    while c < cpus
        invariant
            c <= cpus,
            ids <= words::MAX_PARTITION + 1,
            all.len() == c,
            dispatchers.len() == c,
            word.instance_id() == instance.id(),
            purged.instance_id() == instance.id(),
            local.instance_id() == instance.id(),
            forall|d: nat|
                c <= d < cpus ==> #[trigger] word.dom().contains(d) && word[d] == words::word_of(0),
            forall|d: nat| c <= d < cpus ==> #[trigger] purged.dom().contains(d) && purged[d] == 0,
            forall|d: nat|
                c <= d < cpus ==> #[trigger] local.dom().contains(d) && local[d]
                    == protocol::Local::idle(),
            forall|d: int|
                #![trigger all[d]]
                0 <= d < c ==> all[d].cpu() == d && all[d].instance_id() == instance.id(),
            forall|d: int|
                #![trigger dispatchers[d]]
                0 <= d < c ==> {
                    &&& dispatchers[d].wf()
                    &&& dispatchers[d].cpu() == d
                    &&& dispatchers[d].ids() == ids
                    &&& dispatchers[d].instance_id() == instance.id()
                    &&& dispatchers[d].local() == protocol::Local::idle()
                },
        decreases cpus - c,
    {
        proof {
            assert(word.dom().contains(c as nat));
            assert(purged.dom().contains(c as nat));
            assert(local.dom().contains(c as nat));
        }
        let tracked w = word.remove(c as nat);
        let tracked u = purged.remove(c as nat);
        let tracked l = local.remove(c as nat);
        let tracked owner = instance.clone();
        all.push(Words::new(Tracked(w), Tracked(u), Tracked(owner)));
        let tracked owner = instance.clone();
        dispatchers.push(Dispatcher::new(Tracked(l), Tracked(owner), ids));
        c += 1;
    }
    let tracked mut ops = ops;
    let tracked mut gens = gens;
    let tracked mut closed = closed;
    let mut slots: Vec<Slot> = Vec::with_capacity(ids as usize);
    let mut generations: Vec<Generation> = Vec::with_capacity(ids as usize);
    let mut p: u16 = 0;
    while p < ids
        invariant
            p <= ids <= words::MAX_PARTITION + 1,
            slots.len() == p,
            generations.len() == p,
            ops.instance_id() == instance.id(),
            gens.instance_id() == instance.id(),
            closed.instance_id() == instance.id(),
            instance.cpus() == Set::<nat>::range(0, cpus as nat),
            forall|q: nat| p <= q < ids ==> #[trigger] ops.dom().contains(q) && ops[q] is Free,
            forall|q: nat| p <= q < ids ==> #[trigger] gens.dom().contains(q) && gens[q] == 0,
            forall|q: nat| p <= q < ids ==> #[trigger] closed.dom().contains(q) && closed[q],
            forall|q: int|
                #![trigger slots[q]]
                0 <= q < p ==> {
                    &&& slots[q].wf()
                    &&& slots[q].id() == q
                    &&& slots[q].op() is Free
                    &&& slots[q].last() == 0
                    &&& slots[q].instance_id() == instance.id()
                    &&& slots[q].cpus() == Set::<nat>::range(0, cpus as nat)
                },
            forall|q: int|
                #![trigger generations[q]]
                0 <= q < p ==> generations[q].partition() == q && generations[q].instance_id()
                    == instance.id(),
        decreases ids - p,
    {
        proof {
            assert(ops.dom().contains(p as nat));
            assert(gens.dom().contains(p as nat));
            assert(closed.dom().contains(p as nat));
        }
        let tracked op = ops.remove(p as nat);
        let tracked g = gens.remove(p as nat);
        let tracked k = closed.remove(p as nat);
        let tracked owner = instance.clone();
        slots.push(Slot::new(p, Tracked(op), Tracked(owner)));
        let tracked owner = instance.clone();
        generations.push(Generation::new(Tracked(g), Tracked(k), Tracked(owner)));
        p += 1;
    }
    let tracked owner = instance.clone();
    let counter = Counter::new(Tracked(last), Tracked(owner));
    let instance = Tracked(instance);
    let shootdown = Shootdown {
        rounds: AtomicU64::new(Ghost(instance), 0, Tracked(rounds)),
        instance,
    };
    Parts { shootdown, counter, words: all, dispatchers, slots, generations }
}

} // verus!
