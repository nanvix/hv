// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::VpRef;
use hv_vlapic::vlapic::Destination;
use vstd::prelude::*;

use super::{Activity, Directory, Fixed, MAX_VPS, Outcome, Pend, Receipt, Records, Visit};
use crate::apic::send::{Sender, spec::receipt};
use crate::directory::ipi::spec::bits;

verus! {

impl<R, M: Records<R>> Directory<R, M> {
    pub open spec fn bus_visit(
        &self,
        p: u64,
        dest: u64,
        logical: bool,
        pend: Pend,
        i: int,
        v: Visit,
    ) -> bool {
        let destination = if logical {
            Destination::Logical(dest)
        } else {
            Destination::Physical(dest)
        };
        &&& receipt(
            v.entries,
            self.history_id(p as nat, i as nat),
            VpRef { partition: p as nat, index: i as nat },
            Sender::Vmm,
            pend,
            Some(destination),
            v.result,
        )
        &&& pend is Nmi ==> !(v.result is Dropped)
    }

    pub open spec fn fixed_visit(&self, p: u64, q: Fixed, i: int, v: Visit) -> bool {
        self.bus_visit(p, q.dest, q.logical, Pend::Fixed { vector: q.vector, level: q.level }, i, v)
    }

    /// The prefix contains one actual receipt per slot visited in index order. The bitmap and
    /// the empty flag describe those observations, not the state after the last receiver.
    pub open spec fn bus_scan(
        &self,
        p: u64,
        dest: u64,
        logical: bool,
        pend: Pend,
        visits: Seq<Visit>,
        out: Outcome,
    ) -> bool {
        &&& forall|i: int|
            0 <= i < visits.len() ==> self.bus_visit(
                p,
                dest,
                logical,
                pend,
                i,
                #[trigger] visits[i],
            )
        &&& out.empty_destination == (forall|i: int|
            0 <= i < visits.len() ==> (#[trigger] visits[i]).result is NotNamed)
        &&& forall|i: int|
            0 <= i < MAX_VPS ==> #[trigger] bits(out.wake)[i] == (i < visits.len()
                && visits[i].result matches Receipt::Taken(Activity::Halted))
    }

    pub open spec fn fixed_scan(&self, p: u64, q: Fixed, visits: Seq<Visit>, out: Outcome) -> bool {
        self.bus_scan(
            p,
            q.dest,
            q.logical,
            Pend::Fixed { vector: q.vector, level: q.level },
            visits,
            out,
        )
    }
}

} // verus!
