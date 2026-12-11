// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::abi::apic::{apic_of, base, x2apic};
use hv_spec::env::received;
use hv_spec::exit::NMI_VECTOR;
use hv_spec::hypercall::InterruptKind;
use hv_spec::hypercall::interrupt::{addressed, fits, proofs::lemma_icr, scan::Request};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, Vp};
use hv_virt::event::spec::pic_alone;
use hv_vlapic::local::Pin;
use hv_vlapic::vlapic::Destination;

use super::spec::{arbitrated, fallback};
use super::{Activity, Directory, MAX_VPS, Outcome, Pend, Receipt, Records, Route, Trace, Visit};
use crate::apic::pin::{proofs as pin_proofs, spec::vmm};
use crate::apic::send::proofs::lemma_owned_fixed;
use crate::directory::ipi::spec::bits;
use vstd::prelude::*;

verus! {

/// Match the receiver's own APIC registers; no partition-wide VP map is needed.
proof fn lemma_bus_destination(x: Vp, dest: u64, logical: bool)
    ensures
        ({
            let d = if logical {
                Destination::Logical(dest)
            } else {
                Destination::Physical(dest)
            };
            d.names(base(x.regs), apic_of(x)) == addressed(x, dest, logical)
        }),
{
    reveal(addressed);
    if x2apic(x.regs) && fits(dest, true) {
        lemma_icr(dest, logical, true);
    }
}

impl<R, M: Records<R>> Directory<R, M> {
    /// Interpret a `deliver_fixed` or `deliver_nmi` visit at this VP, even if it is running.
    /// A named fixed drop has a model receipt; a bus miss has none.
    pub proof fn lemma_bus_observation(
        &self,
        p: u64,
        pend: Pend,
        q: Request,
        visits: Seq<Visit>,
        out: Outcome,
        i: int,
        x: Vp,
        pic: Option<u8>,
    )
        requires
            match pend {
                Pend::Nmi => q.kind is Nmi,
                Pend::Fixed { vector, level } => q.kind is Fixed && vector >= 16 && q.vector
                    == vector as nat && q.level == level,
                _ => false,
            },
            self.bus_scan(p, q.dest, q.logical, pend, visits, out),
            0 <= i < visits.len() <= MAX_VPS,
            visits[i].starts_at(x),
            pic_alone(x.events, pic),
        ensures
            visits[i].observation(
                x,
                VpRef { partition: p as nat, index: i as nat },
                q,
                visits[i].bus_take(pend),
                bits(out.wake)[i],
                pic,
            ),
    {
        let v = visits[i];
        let vp = VpRef { partition: p as nat, index: i as nat };
        let (b, a) = (v.entries.0.value()->Some_0, v.entries.1.value()->Some_0);
        let pics = x.events.filter(|e: Event| e.source is Pic);
        assert(self.route_visit(p, Route::Bus { dest: q.dest, logical: q.logical, pend }, i, v));
        lemma_bus_destination(x, q.dest, q.logical);
        reveal(Request::allows);
        assert(x.events =~= b.events.union(pics));
        if !(v.result is NotNamed) {
            match pend {
                Pend::Fixed { vector, level } => {
                    let took = match v.result {
                        Receipt::Taken(act) => Some(act),
                        _ => None,
                    };
                    lemma_owned_fixed(x, vp, b, a, vector, level, took);
                },
                Pend::Nmi => {
                    assert(x.events.insert(vmm(NMI_VECTOR)) =~= a.events.union(pics));
                },
                _ => {},
            }
            let t = v.bus_take(pend)->Some_0;
            let y = received(x, vp, vmm(t.0), t.1);
            assert(y.events.filter(|e: Event| e.source is Pic) =~= pics);
        }
    }

    /// Interpret one present VP's hold from `deliver_pin`, not a snapshot of the partition.
    /// Given the VP at the first entry, the receipt, new side and wake all come from this
    /// visit. The VP need not be idle.
    pub proof fn lemma_pin_observation(
        &self,
        p: u64,
        pin: Pin,
        q: Request,
        visits: Seq<Visit>,
        out: Outcome,
        i: int,
        x: Vp,
        pic: Option<u8>,
    )
        requires
            q.kind == (InterruptKind::Lint { pin: pin@ }),
            !q.logical,
            self.scan(p, Route::Pin { dest: q.dest, pin }, visits, out),
            0 <= i < visits.len() <= MAX_VPS,
            visits[i].starts_at(x),
            pic_alone(x.events, pic),
        ensures
            visits[i].observation(
                x,
                VpRef { partition: p as nat, index: i as nat },
                q,
                visits[i].pin_take(pin),
                bits(out.wake)[i],
                pic,
            ),
    {
        let v = visits[i];
        assert(self.route_visit(p, Route::Pin { dest: q.dest, pin }, i, v));
        reveal(Request::allows);
        if let Some(r) = v.pin {
            let vp = VpRef { partition: p as nat, index: i as nat };
            let (b, a) = (v.entries.0.value()->Some_0, v.entries.1.value()->Some_0);
            pin_proofs::lemma_model(x, vp, b, a, pin@, r);
            pin_proofs::lemma_pic_events(x.events, vp, a.apic, r);
        }
    }
}

/// A later disabled candidate cannot replace the first; a taken receipt completes arbitration.
pub(super) proof fn lemma_candidate(visits: Seq<Visit>, first: Option<nat>, v: Visit)
    requires
        visits.len() < MAX_VPS,
        fallback(visits, first),
    ensures
        if v.result is Taken {
            arbitrated(Trace { visits: visits.push(v), receiver: Some(visits.len()) })
        } else {
            fallback(
                visits.push(v),
                if first is None && v.result is Dropped {
                    Some(visits.len())
                } else {
                    first
                },
            )
        },
{
    let next = visits.push(v);
    assert(next.last() == v);
    assert forall|j: int| 0 <= j < visits.len() implies #[trigger] next[j] == visits[j] by {}
}

/// Extending the prefix cannot undo a match or change a prior receiver's wake bit.
pub(super) proof fn lemma_visit<R, M: Records<R>>(
    d: &Directory<R, M>,
    p: u64,
    q: Route,
    visits: Seq<Visit>,
    v: Visit,
    before: Outcome,
    after: Outcome,
)
    requires
        visits.len() < MAX_VPS,
        d.scan(p, q, visits, before),
        d.route_visit(p, q, visits.len() as int, v),
        after.empty_destination == (before.empty_destination && v.result is NotNamed),
        bits(after.wake) == if v.result matches Receipt::Taken(Activity::Halted) {
            bits(before.wake).update(visits.len() as int, true)
        } else {
            bits(before.wake)
        },
    ensures
        d.scan(p, q, visits.push(v), after),
{
    let n = visits.len() as int;
    let next = visits.push(v);
    if !before.empty_destination {
        let i = choose|i: int| 0 <= i < n && !((#[trigger] visits[i]).result is NotNamed);
        assert(next[i] == visits[i]);
    }
    assert(next[n] == v);
    assert forall|i: int| 0 <= i < MAX_VPS implies #[trigger] bits(after.wake)[i] == (i < next.len()
        && next[i].result matches Receipt::Taken(Activity::Halted)) by {
        if i < n {
            assert(next[i] == visits[i]);
            assert(bits(before.wake)[i] == (visits[i].result matches Receipt::Taken(
                Activity::Halted,
            )));
        } else {
            assert(!bits(before.wake)[i]);
        }
    }
}

} // verus!
