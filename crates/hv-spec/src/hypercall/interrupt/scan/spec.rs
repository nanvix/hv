// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::super::{input_valid, least, names, takes};
use super::{Hold, Request, Visit};
use crate::abi::apic::software_enabled;
use crate::env::{received, runs_settle};
use crate::hypercall::{Call, Hypercall, Outcome, Output, Status, returned, root_caller, valid};
use crate::prim::*;
use crate::state::*;
use crate::system::{Step, next};

verus! {

impl Request {
    /// Only a disabled lowest-priority candidate can be named without taking a receipt.
    /// A later enabled match can win; the whole scan decides arbitration.
    #[verifier::opaque]
    pub open spec fn allows(self, x: Vp, take: Option<(nat, Receipt)>) -> bool {
        let named = names(x, self.kind, self.dest, self.logical);
        match take {
            Some(r) => named && takes(x, self.kind, self.vector, self.level, r),
            None => !named || (self.kind is LowestPriority && !software_enabled(x.regs)),
        }
    }

    pub open spec fn visit(
        self,
        pre: State,
        post: State,
        cpu: CpuId,
        vp: VpRef,
        take: Option<(nat, Receipt)>,
    ) -> bool {
        &&& root_caller(pre, cpu)
        &&& valid(pre, self.call(vp.partition))
        &&& pre.partitions[vp.partition].phase is Finalized
        &&& pre.has_vp(vp)
        &&& self.allows(pre.vp(vp), take)
        &&& post == match take {
            Some((vector, receipt)) => pre.with_vp(
                vp,
                received(pre.vp(vp), vp, Event { source: IrqSource::Vmm, vector }, receipt),
            ),
            None => pre,
        }
    }

    /// Return without touching any receiver. `execution` accounts for the output with the visits.
    pub open spec fn finish(
        self,
        pre: State,
        post: State,
        cpu: CpuId,
        p: PartitionId,
        outcome: Outcome,
        len: nat,
    ) -> bool {
        &&& root_caller(pre, cpu)
        &&& valid(pre, self.call(p))
        &&& pre.partitions[p].phase is Finalized
        &&& outcome.status == Some(Status::Success)
        &&& outcome.reps == 0
        &&& outcome.out.len() == 1
        &&& outcome.out[0] is Interrupts
        &&& post == returned(pre, cpu, outcome, len)
    }

    pub open spec fn outcome(
        self,
        h: Map<VpIndex, Hold>,
        took: Map<VpIndex, (nat, Receipt)>,
    ) -> Outcome {
        let out = Output::Interrupts {
            took,
            wake: wakes(h, took),
            empty_destination: self.empty_destination(h),
        };
        Outcome { status: Some(Status::Success), reps: 0, out: seq![out] }
    }

    /// Walk the actual system states in order. Other CPUs may run between holds, but cannot
    /// supply either endpoint of a receiver's own step. A repeated VP cannot have both positions.
    pub open spec fn walk(
        self,
        pre: State,
        end: State,
        cpu: CpuId,
        p: PartitionId,
        visits: Seq<Visit>,
        at: nat,
        holds: Map<VpIndex, Hold>,
        took: Map<VpIndex, (nat, Receipt)>,
    ) -> bool
        decreases visits.len(),
    {
        if visits.len() == 0 {
            runs_settle(pre, end, cpu)
        } else {
            let v = visits[0];
            let vp = VpRef { partition: p, index: v.index };
            let take = if took.contains_key(v.index) {
                Some(took[v.index])
            } else {
                None
            };
            &&& holds.contains_key(v.index)
            &&& holds[v.index] == (Hold { at, before: v.before.vp(vp), after: v.after.vp(vp) })
            &&& runs_settle(pre, v.before, cpu)
            &&& next(v.before, v.after, Step::InterruptVisit { cpu, request: self, vp, take })
            &&& self.walk(v.after, end, cpu, p, visits.drop_first(), at + 1, holds, took)
        }
    }

    /// No selected hold may be omitted from the walk, including a miss or a dropped receipt.
    #[verifier::opaque]
    pub open spec fn steps(
        self,
        pre: State,
        end: State,
        cpu: CpuId,
        p: PartitionId,
        visits: Seq<Visit>,
        holds: Map<VpIndex, Hold>,
        took: Map<VpIndex, (nat, Receipt)>,
    ) -> bool {
        &&& self.run(p, pre.partitions[p].vps.dom(), holds, took)
        &&& holds.dom() == visits.map_values(|v: Visit| v.index).to_set()
        &&& self.walk(pre, end, cpu, p, visits, 0, holds, took)
    }
}

/// T7's successful finalized call. No single `output(pre, ..)` or `delivered(pre, ..)` describes
/// it: the return uses the receipts and activity from the same holds as the local effects.
#[verifier::opaque]
pub open spec fn execution(
    pre: State,
    post: State,
    cpu: CpuId,
    hc: Hypercall,
    outcome: Outcome,
    len: nat,
    holds: Map<VpIndex, Hold>,
) -> bool {
    &&& root_caller(pre, cpu)
    &&& hc matches Hypercall::Simple { call } && call matches Call::AssertVirtualInterrupt {
        partition,
        kind,
        level,
        logical,
        destination,
        vector,
    } && valid(pre, call) && pre.partitions[partition].phase is Finalized && {
        let q = Request { kind, level, logical, dest: destination, vector };
        exists|visits: Seq<Visit>, took: Map<VpIndex, (nat, Receipt)>, end: State|
            {
                &&& #[trigger] q.steps(pre, end, cpu, partition, visits, holds, took)
                &&& outcome == q.outcome(holds, took)
                &&& next(
                    end,
                    post,
                    Step::InterruptReturn { cpu, request: q, partition, outcome, len },
                )
            }
    }
}

impl Request {
    pub open spec fn call(self, partition: PartitionId) -> Call {
        Call::AssertVirtualInterrupt {
            partition,
            kind: self.kind,
            vector: self.vector,
            level: self.level,
            logical: self.logical,
            destination: self.dest,
        }
    }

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
