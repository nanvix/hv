// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::VpRef;
use hv_spec::state::Receipt as ModelReceipt;
use hv_vlapic::local::Pin;
use hv_vlapic::vlapic::Destination;
use vstd::prelude::*;

use super::{
    Activity, Directory, Fixed, MAX_VPS, Outcome, Pend, Receipt, Records, Route, Trace, Visit,
};
use crate::apic::send::{Sender, spec::receipt};
use crate::directory::ipi::spec::bits;

verus! {

impl Visit {
    /// A named pulse, even a drop, has its own LVT or direct-signal result. A miss has none.
    pub open spec fn pin_take(self, pin: Pin) -> Option<(nat, ModelReceipt)> {
        match (self.pin, self.entries.0.value(), self.entries.1.value()) {
            (Some(r), Some(b), Some(a)) => Some(
                crate::apic::pin::spec::outcome(b.apic, pin@, a.apic, r),
            ),
            _ => None,
        }
    }
}

impl Route {
    pub(super) open spec fn valid(self, lowest: bool) -> bool {
        match self {
            Route::Bus { pend, .. } => (!lowest && pend is Nmi) || (pend matches Pend::Fixed {
                vector,
                ..
            } && vector >= 16),
            Route::Pin { .. } => !lowest,
        }
    }
}

/// No receipt in this prefix was taken. Keep exactly its first named drop, if any.
pub open spec fn fallback(visits: Seq<Visit>, first: Option<nat>) -> bool {
    &&& forall|j: int| 0 <= j < visits.len() ==> !((#[trigger] visits[j]).result is Taken)
    &&& match first {
        None => forall|j: int| 0 <= j < visits.len() ==> (#[trigger] visits[j]).result is NotNamed,
        Some(i) => {
            &&& i < visits.len()
            &&& visits[i as int].result is Dropped
            &&& forall|j: int| 0 <= j < i ==> (#[trigger] visits[j]).result is NotNamed
        },
    }
}

/// A taken receipt ends the visited prefix at the winner. Without one, every slot was visited
/// and the first disabled match is the sole selected drop, not another delivery.
pub open spec fn arbitrated(t: Trace) -> bool {
    let n = t.visits.len();
    &&& 0 < n <= MAX_VPS
    &&& if t.visits.last().result is Taken {
        &&& t.receiver == Some((n - 1) as nat)
        &&& forall|j: int| 0 <= j < n - 1 ==> !((#[trigger] t.visits[j]).result is Taken)
    } else {
        &&& n == MAX_VPS
        &&& fallback(t.visits, t.receiver)
    }
}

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
        &&& v.pin is None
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

    pub open spec fn route_visit(&self, p: u64, q: Route, i: int, v: Visit) -> bool {
        match q {
            Route::Bus { dest, logical, pend } => self.bus_visit(p, dest, logical, pend, i, v),
            Route::Pin { dest, pin } => crate::apic::pin::spec::held(
                v.entries,
                self.history_id(p as nat, i as nat),
                VpRef { partition: p as nat, index: i as nat },
                dest,
                pin@,
                v.result,
                v.pin,
            ),
        }
    }

    /// The prefix contains one actual receipt per slot visited in index order. The bitmap and
    /// the empty flag describe those observations, not the state after the last receiver.
    pub open spec fn scan(&self, p: u64, q: Route, visits: Seq<Visit>, out: Outcome) -> bool {
        &&& forall|i: int| 0 <= i < visits.len() ==> self.route_visit(p, q, i, #[trigger] visits[i])
        &&& out.empty_destination == (forall|i: int|
            0 <= i < visits.len() ==> (#[trigger] visits[i]).result is NotNamed)
        &&& forall|i: int|
            0 <= i < MAX_VPS ==> #[trigger] bits(out.wake)[i] == (i < visits.len()
                && visits[i].result matches Receipt::Taken(Activity::Halted))
    }

    pub open spec fn bus_scan(
        &self,
        p: u64,
        dest: u64,
        logical: bool,
        pend: Pend,
        visits: Seq<Visit>,
        out: Outcome,
    ) -> bool {
        self.scan(p, Route::Bus { dest, logical, pend }, visits, out)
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
