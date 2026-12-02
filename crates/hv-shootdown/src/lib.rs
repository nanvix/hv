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
//! holds, and the partition table holds the rest under its lock ([`partition`]).

#![no_std]

extern crate alloc;

pub mod partition;
pub mod protocol;
pub mod words;

use alloc::vec::Vec;
use vstd::prelude::*;

use partition::{Counter, Slot};
#[cfg(verus_keep_ghost)]
use protocol::ShootdownProtocol;

verus! {

/// The protocol on CPUs 0 to `cpus - 1`: the generations' counter, and the slots of the
/// partition identifiers 0 to `ids - 1`, all free.
pub fn new(Ghost(cpus): Ghost<nat>, ids: u16) -> (r: (Counter, Vec<Slot>))
    requires
        ids <= words::MAX_PARTITION + 1,
    ensures
        r.0.wf(),
        r.0@ == 0,
        r.1.len() == ids,
        forall|p: int|
            #![trigger r.1[p]]
            0 <= p < ids ==> {
                &&& r.1[p].wf()
                &&& r.1[p].id() == p
                &&& r.1[p].op() is Free
                &&& r.1[p].instance_id() == r.0.instance_id()
                &&& r.1[p].cpus() == Set::<nat>::range(0, cpus)
            },
{
    let tracked (Tracked(instance), Tracked(last), _, _, _, _, _, _, Tracked(ops)) =
        ShootdownProtocol::Instance::initialize(
        Set::<nat>::range(0, cpus),
        Set::<nat>::range(0, ids as nat),
    );
    proof {
        broadcast use vstd::set_lib::range_set_properties;

    }
    let tracked mut ops = ops;
    let mut slots: Vec<Slot> = Vec::new();
    let mut p: u16 = 0;
    while p < ids
        invariant
            p <= ids <= words::MAX_PARTITION + 1,
            slots.len() == p,
            ops.instance_id() == instance.id(),
            instance.cpus() == Set::<nat>::range(0, cpus),
            forall|q: nat| p <= q < ids ==> #[trigger] ops.dom().contains(q) && ops[q] is Free,
            forall|q: int|
                #![trigger slots[q]]
                0 <= q < p ==> {
                    &&& slots[q].wf()
                    &&& slots[q].id() == q
                    &&& slots[q].op() is Free
                    &&& slots[q].instance_id() == instance.id()
                    &&& slots[q].cpus() == Set::<nat>::range(0, cpus)
                },
        decreases ids - p,
    {
        proof {
            assert(ops.dom().contains(p as nat));
        }
        let tracked op = ops.remove(p as nat);
        let tracked owner = instance.clone();
        slots.push(Slot::new(Tracked(op), Tracked(owner)));
        p += 1;
    }
    (Counter::new(Tracked(last), Tracked(instance)), slots)
}

} // verus!
