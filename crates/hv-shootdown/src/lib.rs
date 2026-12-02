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
//! is in [`cpu`].

#![no_std]

extern crate alloc;

pub mod cpu;
pub mod partition;
pub mod protocol;
pub mod words;

use alloc::vec::Vec;
use vstd::prelude::*;

use cpu::{Dispatcher, Words};
use partition::{Counter, Generation, Slot};
#[cfg(verus_keep_ghost)]
use protocol::ShootdownProtocol;

verus! {

/// What [`new`] returns: the generations' counter, each CPU's words and dispatcher, and the slot
/// and generation word of each partition identifier.
pub type Parts = (Counter, Vec<Words>, Vec<Dispatcher>, Vec<Slot>, Vec<Generation>);

/// The protocol on CPUs 0 to `cpus - 1`: the generations' counter, each CPU's words and
/// dispatcher, and the slots and generation words of the partition identifiers 0 to `ids - 1`,
/// all free. The CPUs share the generation words, and read them outside the table's lock.
pub fn new(cpus: usize, ids: u16) -> (r: Parts)
    requires
        ids <= words::MAX_PARTITION + 1,
    ensures
        r.0.wf(),
        r.0@ == 0,
        r.1.len() == cpus,
        r.2.len() == cpus,
        forall|c: int|
            #![trigger r.1[c]]
            0 <= c < cpus ==> r.1[c].cpu() == c && r.1[c].instance_id() == r.0.instance_id(),
        forall|c: int|
            #![trigger r.2[c]]
            0 <= c < cpus ==> {
                &&& r.2[c].wf()
                &&& r.2[c].cpu() == c
                &&& r.2[c].ids() == ids
                &&& r.2[c].instance_id() == r.0.instance_id()
                &&& r.2[c].local() == protocol::Local::idle()
            },
        r.3.len() == ids,
        r.4.len() == ids,
        forall|p: int|
            #![trigger r.3[p]]
            0 <= p < ids ==> {
                &&& r.3[p].wf()
                &&& r.3[p].id() == p
                &&& r.3[p].op() is Free
                &&& r.3[p].instance_id() == r.0.instance_id()
                &&& r.3[p].cpus() == Set::<nat>::range(0, cpus as nat)
            },
        forall|p: int|
            #![trigger r.4[p]]
            0 <= p < ids ==> r.4[p].partition() == p && r.4[p].instance_id() == r.0.instance_id(),
{
    let tracked (
        Tracked(instance),
        Tracked(last),
        _,
        Tracked(gens),
        Tracked(closed),
        Tracked(word),
        _,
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
    let tracked mut local = local;
    let mut all: Vec<Words> = Vec::new();
    let mut dispatchers: Vec<Dispatcher> = Vec::new();
    let mut c: usize = 0;
    while c < cpus
        invariant
            c <= cpus,
            ids <= words::MAX_PARTITION + 1,
            all.len() == c,
            dispatchers.len() == c,
            word.instance_id() == instance.id(),
            local.instance_id() == instance.id(),
            forall|d: nat|
                c <= d < cpus ==> #[trigger] word.dom().contains(d) && word[d] == words::word_of(0),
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
            assert(local.dom().contains(c as nat));
        }
        let tracked w = word.remove(c as nat);
        let tracked l = local.remove(c as nat);
        let tracked owner = instance.clone();
        all.push(Words::new(Tracked(w), Tracked(owner)));
        let tracked owner = instance.clone();
        dispatchers.push(Dispatcher::new(Tracked(l), Tracked(owner), ids));
        c += 1;
    }
    let tracked mut ops = ops;
    let tracked mut gens = gens;
    let tracked mut closed = closed;
    let mut slots: Vec<Slot> = Vec::new();
    let mut generations: Vec<Generation> = Vec::new();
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
    (Counter::new(Tracked(last), Tracked(instance)), all, dispatchers, slots, generations)
}

} // verus!
