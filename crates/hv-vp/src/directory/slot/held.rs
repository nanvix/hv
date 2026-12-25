// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The held events' registers of a stage A VP (hv-abi's `HELD_EVENTS0` and `HELD_EVENTS1`,
//! hv-spec's `abi::held`), read and written in its slot's event words by the VP port, which owns
//! the VP's record: the words are sealed then, so they hold the events of the port's mark, and
//! only the port writes them (`super::super::events::protocol`).
use vstd::prelude::*;

use hv_abi_verus::register::held_events::{NMI as NMI_BIT, RESERVED};
#[cfg(verus_only)]
use hv_partition::ports::spec::held_regs;
#[cfg(verus_only)]
use hv_spec::abi::held;

use super::super::Records;
use super::super::events::protocol::{EventProtocol, Words};
#[cfg(verus_only)]
use super::super::events::spec::standing;
use super::super::events::{NMI, WORDS};
use super::{Claim, Slot};

#[cfg(verus_keep_ghost)]
pub mod proofs;

#[cfg(verus_only)]
use proofs::{lemma_high, lemma_low, lemma_set_high, lemma_set_low, lemma_write_both};

verus! {

/// The two registers that event words `words` hold, which stand for the events of `w`: vectors 0
/// to 127, with the NMI as vector 2, and vectors 128 to 255.
fn registers(words: &[u64; WORDS], Ghost(w): Ghost<Words>) -> (r: (u128, u128))
    requires
        words@ == w.words,
        standing(w),
    ensures
        r.0 == held::bits(w.events, 0, 128),
        r.1 == held::bits(w.events, 128, 128),
{
    let nmi = if words[NMI] != 0 {
        NMI_BIT
    } else {
        0
    };
    let low = (words[1] as u128 | (words[2] as u128) << 64) & !RESERVED | nmi;
    let high = words[3] as u128 | (words[4] as u128) << 64;
    proof {
        assert(NMI_BIT == 4) by (compute);
        lemma_low(w, low, nmi);
        lemma_high(w, high);
    }
    (low, high)
}

impl<R, M: Records<R>> Slot<R, M> {
    /// The held events' registers of the slot's VP, whose record the VP port owns with `claim`, the
    /// words' seal in it shut, and whose event words the port's `mark` follows.
    // Only ghost code reads `claim`, and plain builds erase ghost code.
    #[allow(unused_variables)]
    pub fn held_events(
        &self,
        claim: &Claim<R, M>,
        Tracked(mark): Tracked<&EventProtocol::mark>,
    ) -> (r: (u128, u128))
        requires
            self.owns(*claim),
            claim.words() matches Some(s) && s.value() is Shut,
            mark.instance_id() == self.events_id(),
        ensures
            r.0 == held::bits(mark.value().events, 0, 128),
            r.1 == held::bits(mark.value().events, 128, 128),
    {
        let words = self.events.held(Tracked(mark), Tracked(claim.words.borrow().tracked_borrow()));
        registers(&words, Ghost(mark.value()))
    }

    /// Writes the held events' registers of the slot's VP, as `held_events` reads them: each of
    /// `low` and `high`, if it has a value, replaces the events with its vectors, and the port's
    /// `mark` follows. The caller has refused values with reserved bits (hv-spec's `held::valid`):
    /// `held_events` doesn't show those bits, but the words would keep them as events.
    // Only ghost code reads `claim`, and plain builds erase ghost code.
    #[allow(unused_variables)]
    pub fn set_held_events(
        &self,
        low: Option<u128>,
        high: Option<u128>,
        claim: &Claim<R, M>,
        Tracked(mark): Tracked<&mut EventProtocol::mark>,
    )
        requires
            self.owns(*claim),
            claim.words() matches Some(s) && s.value() is Shut,
            old(mark).instance_id() == self.events_id(),
        ensures
            final(mark).instance_id() == self.events_id(),
            final(mark).value().events == held::write(
                old(mark).value().events,
                held_regs(low, high),
            ),
    {
        let ghost before = mark.value();
        let tracked seal = claim.words.borrow().tracked_borrow();
        if let Some(v) = low {
            let (nmi, w1, w2) = (((v >> 2) & 1) as u64, v as u64 & !4, (v >> 64) as u64);
            proof {
                lemma_set_low(before, v);
            }
            self.events.store(NMI, nmi, Tracked(mark), Tracked(seal));
            self.events.store(1, w1, Tracked(mark), Tracked(seal));
            self.events.store(2, w2, Tracked(mark), Tracked(seal));
        }
        let ghost mid = mark.value();
        if let Some(v) = high {
            let (w3, w4) = (v as u64, (v >> 64) as u64);
            proof {
                lemma_set_high(mid, v);
            }
            self.events.store(3, w3, Tracked(mark), Tracked(seal));
            self.events.store(4, w4, Tracked(mark), Tracked(seal));
        }
        proof {
            lemma_write_both(before.events, low, high);
        }
    }
}

} // verus!
