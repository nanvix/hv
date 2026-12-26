// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_partition::ports::interrupt::{Kind, Request as PortRequest};
use hv_spec::abi::apic::{apic_of, base, count, deadline, vlapic_events, written_regs};
use hv_spec::env::received;
use hv_spec::exit::NMI_VECTOR;
use hv_spec::hypercall::InterruptKind;
use hv_spec::hypercall::interrupt::{
    names,
    scan::{Hold, Request},
};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, Receipt as ModelReceipt, Vp};
use hv_virt::event::spec::pic_alone;
use hv_vlapic::local::Pin;
use hv_vlapic::vlapic::Destination;
use vstd::prelude::*;

use super::{
    Activity, Directory, Fixed, MAX_VPS, Outcome, Pend, Receipt, Records, Route, Trace, Visit,
};
use crate::apic::pin::spec::vmm;
use crate::apic::send::{Sender, spec::receipt};
use crate::directory::ipi::spec::bits;

verus! {

impl Visit {
    /// The VP's view at the first entry of this hold, excluding the run-page PIC from the side:
    /// with the side's activity, or shut down, which only the VP's record holds, if the side isn't
    /// halted, as hv leaves a VP that shut down (`apic::shut`). Neither the receipt nor the
    /// receiver's step reads the VP's activity; only its wake does.
    pub open spec fn starts_at(self, x: Vp) -> bool {
        self.entries.0.value() matches Some(b) && {
            &&& apic_of(x) == b.apic
            &&& base(x.regs) == b.base && deadline(x.regs) == b.deadline
            &&& count(x.regs) == b.count
            &&& vlapic_events(x.events) == b.events
            &&& x.activity == b.activity || (x.activity is Shutdown && !(b.activity is Halted))
        }
    }

    /// Fixed and NMI bus receipts come from the disposition at this hold. Only an accepted
    /// fixed vector uses the APIC image after delivery.
    pub open spec fn bus_take(self, pend: Pend) -> Option<(nat, ModelReceipt)> {
        match (pend, self.result) {
            (Pend::Nmi, Receipt::Taken(_)) => Some((NMI_VECTOR, ModelReceipt::Pend)),
            (Pend::Fixed { vector, .. }, Receipt::Dropped) => Some(
                (vector as nat, ModelReceipt::Dropped),
            ),
            (Pend::Fixed { vector, .. }, Receipt::Taken(_)) => match self.entries.1.value() {
                Some(a) => Some((vector as nat, ModelReceipt::Fixed { apic: a.apic })),
                None => None,
            },
            _ => None,
        }
    }

    /// A named pulse, even a drop, has its own LVT or direct-signal result. A miss has none.
    pub open spec fn pin_take(self, pin: Pin) -> Option<(nat, ModelReceipt)> {
        match (self.pin, self.entries.0.value(), self.entries.1.value()) {
            (Some(r), Some(b), Some(a)) => Some(
                crate::apic::pin::spec::outcome(b.apic, pin@, a.apic, r),
            ),
            _ => None,
        }
    }

    /// The local effect of a selected receipt, or the unchanged hold of a VP that took nothing.
    /// The wake bit and PIC event are accounted for at this hold, not at return. The receipt
    /// keeps the VP's own activity, as hv-spec's `received` does, even a shutdown.
    pub open spec fn local_effect(
        self,
        x: Vp,
        vp: VpRef,
        take: Option<(nat, ModelReceipt)>,
        wake: bool,
        pic: Option<u8>,
    ) -> bool {
        let a = self.entries.1.value()->Some_0;
        let accepted = take matches Some(t) && !(t.1 is Dropped);
        &&& self.entries.1.value() is Some
        &&& (take is None || !(self.result is Taken)) ==> self.entries.1 == self.entries.0
        &&& wake == (x.activity is Halted && accepted)
        &&& take matches Some(t) ==> {
            let y = received(x, vp, vmm(t.0), t.1);
            &&& pic_alone(y.events, pic)
            &&& y == Vp {
                regs: if t.1 is Fixed {
                    written_regs(x.regs, a.apic, a.base, a.deadline, a.count)
                } else {
                    x.regs
                },
                events: a.events.union(x.events.filter(|e: Event| e.source is Pic)),
                ..x
            }
        }
    }

    /// Fixed, NMI and LINT deliver to every match; for them only a miss lacks a model receipt.
    pub open spec fn observation(
        self,
        x: Vp,
        vp: VpRef,
        q: Request,
        take: Option<(nat, ModelReceipt)>,
        wake: bool,
        pic: Option<u8>,
    ) -> bool {
        &&& q.allows(x, take)
        &&& take is Some <==> names(x, q.kind, q.dest, q.logical)
        &&& take is None <==> self.result is NotNamed
        &&& self.local_effect(x, vp, take, wake, pic)
    }
}

impl Fixed {
    pub open spec fn lowest_request(self) -> Request {
        Request {
            kind: InterruptKind::LowestPriority,
            dest: self.dest,
            logical: self.logical,
            vector: self.vector as nat,
            level: self.level,
        }
    }
}

impl Trace {
    /// The observed APIC images, not the table's cached VPs. An empty slot has no model hold,
    /// and an early stop has no holds in its unvisited suffix. Matching does not read activity.
    pub open spec fn address_holds(self, h: Map<nat, Hold>) -> bool {
        &&& forall|i: nat| #[trigger]
            h.contains_key(i) == (i < self.visits.len()
                && self.visits[i as int].entries.0.value() is Some)
        &&& forall|i: nat| #[trigger]
            h.contains_key(i) ==> {
                let b = self.visits[i as int].entries.0.value()->Some_0;
                &&& apic_of(h[i].before) == b.apic
                &&& base(h[i].before.regs) == b.base
            }
    }

    /// Includes named drops and disabled candidates passed over by lowest priority.
    pub open spec fn named_at(self, i: nat) -> bool {
        i < self.visits.len() && !(self.visits[i as int].result is NotNamed)
    }

    pub open spec fn destinations(self, q: Request, out: Outcome) -> bool {
        forall|h: Map<nat, Hold>| #[trigger]
            self.address_holds(h) ==> {
                &&& forall|i: nat| #[trigger] q.named(h).contains(i) == self.named_at(i)
                &&& q.empty_destination(h) == out.empty_destination
            }
    }

    /// A named drop is the call's receipt only when this VP was selected as the fallback.
    pub open spec fn lowest_take(self, f: Fixed, i: nat) -> Option<(nat, ModelReceipt)> {
        if i < self.visits.len() && self.receiver == Some(i) {
            self.visits[i as int].bus_take(Pend::Fixed { vector: f.vector, level: f.level })
        } else {
            None
        }
    }
}

impl Route {
    pub(crate) open spec fn of(q: PortRequest) -> Route {
        match q.kind {
            Kind::Fixed | Kind::LowestPriority => Route::Bus {
                dest: q.dest,
                logical: q.logical,
                pend: Pend::Fixed { vector: q.vector as u8, level: q.level },
            },
            Kind::Nmi => Route::Bus { dest: q.dest, logical: q.logical, pend: Pend::Nmi },
            Kind::Lint0 => Route::Pin { dest: q.dest, pin: Pin::Lint0 },
            Kind::Lint1 => Route::Pin { dest: q.dest, pin: Pin::Lint1 },
        }
    }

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
