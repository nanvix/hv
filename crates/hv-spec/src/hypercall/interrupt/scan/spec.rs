// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::super::{input_valid, least, names, takes};
use super::{Hold, Request};
use crate::abi::apic::software_enabled;
use crate::env::received;
use crate::prim::*;
use crate::state::*;

verus! {

impl Request {
    /// Matching, including for the empty-destination counter, uses each VP's own observation.
    pub open spec fn named(self, holds: Map<VpIndex, Hold>) -> Set<VpIndex> {
        holds.dom().filter(|i: VpIndex| names(holds[i].before, self.kind, self.dest, self.logical))
    }

    /// Whether this call increments the partition counter once, independently of drops and wakes.
    pub open spec fn empty_destination(self, holds: Map<VpIndex, Hold>) -> bool {
        self.named(holds).is_empty()
    }

    pub open spec fn enabled(self, holds: Map<VpIndex, Hold>) -> Set<VpIndex> {
        self.named(holds).filter(|i: VpIndex| software_enabled(holds[i].before.regs))
    }

    /// Only a lowest-priority call stops early, at the first matching software-enabled VP.
    pub open spec fn stop(self, holds: Map<VpIndex, Hold>) -> Option<VpIndex> {
        if self.kind is LowestPriority {
            least(self.enabled(holds))
        } else {
            None
        }
    }

    /// Visit every existing index through the stopping index, or the whole membership. Holes
    /// aren't VPs; no observation of the suffix is required or permitted after an early stop.
    pub open spec fn complete(self, members: Set<VpIndex>, holds: Map<VpIndex, Hold>) -> bool {
        &&& holds.dom() == match self.stop(holds) {
            Some(w) => members.filter(|i: VpIndex| i <= w),
            None => members,
        }
        &&& forall|i: VpIndex, j: VpIndex|
            #![trigger holds[i], holds[j]]
            holds.contains_key(i) && holds.contains_key(j) && i < j ==> holds[i].at < holds[j].at
    }

    pub open spec fn receivers(self, holds: Map<VpIndex, Hold>) -> Set<VpIndex> {
        if self.kind is LowestPriority {
            match self.stop(holds) {
                Some(i) => set![i],
                None => match least(self.named(holds)) {
                    Some(i) => set![i],
                    None => Set::empty(),
                },
            }
        } else {
            self.named(holds)
        }
    }

    pub open spec fn receipts(
        self,
        holds: Map<VpIndex, Hold>,
        took: Map<VpIndex, (nat, Receipt)>,
    ) -> bool {
        &&& took.dom() == self.receivers(holds)
        &&& forall|i: VpIndex| #[trigger]
            took.contains_key(i) ==> takes(
                holds[i].before,
                self.kind,
                self.vector,
                self.level,
                took[i],
            )
    }

    /// A valid call, with the local effect at each visited VP. A disabled lowest-priority
    /// fallback is a no-op in its original hold, never a later write (`proofs::lemma_fallback`).
    pub open spec fn run(
        self,
        p: PartitionId,
        members: Set<VpIndex>,
        holds: Map<VpIndex, Hold>,
        took: Map<VpIndex, (nat, Receipt)>,
    ) -> bool {
        &&& input_valid(self.kind, self.logical, self.vector)
        &&& self.complete(members, holds)
        &&& self.receipts(holds, took)
        &&& forall|i: VpIndex| #[trigger]
            holds.contains_key(i) ==> holds[i].after == if took.contains_key(i) {
                received(
                    holds[i].before,
                    VpRef { partition: p, index: i },
                    Event { source: IrqSource::Vmm, vector: took[i].0 },
                    took[i].1,
                )
            } else {
                holds[i].before
            }
    }
}

/// Accumulated when each receiver takes its receipt, not by rereading its activity at return.
pub open spec fn wakes(holds: Map<VpIndex, Hold>, took: Map<VpIndex, (nat, Receipt)>) -> Set<
    VpIndex,
> {
    took.dom().filter(
        |i: VpIndex|
            holds.contains_key(i) && holds[i].before.activity is Halted && !(took[i].1 is Dropped),
    )
}

} // verus!
