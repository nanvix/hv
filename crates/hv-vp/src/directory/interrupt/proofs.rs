// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::abi::apic::{apic_of, base, deadline, vlapic_events, written_regs};
use hv_spec::env::received;
use hv_spec::hypercall::InterruptKind;
use hv_spec::hypercall::interrupt::{names, scan::Request};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, Vp};
use hv_virt::event::spec::pic_alone;
use hv_vlapic::local::Pin;

use super::spec::{arbitrated, fallback};
use super::{Activity, Directory, MAX_VPS, Outcome, Receipt, Records, Route, Trace, Visit};
use crate::apic::pin::{proofs as pin_proofs, spec::vmm};
use crate::directory::ipi::spec::bits;
use vstd::prelude::*;

verus! {

impl<R, M: Records<R>> Directory<R, M> {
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
            visits[i].entries.0.value() matches Some(b) && {
                &&& apic_of(x) == b.apic
                &&& base(x.regs) == b.base && deadline(x.regs) == b.deadline
                &&& x.activity == b.activity && vlapic_events(x.events) == b.events
            },
            pic_alone(x.events, pic),
        ensures
            visits[i].entries.1.value() is Some,
            ({
                let v = visits[i];
                let a = v.entries.1.value()->Some_0;
                let take = v.pin_take(pin);
                let accepted = take matches Some(t) && !(t.1 is Dropped);
                &&& q.allows(x, take)
                &&& take is Some <==> names(x, q.kind, q.dest, q.logical)
                &&& take is None <==> v.result is NotNamed
                &&& !(v.result is Taken) ==> v.entries.1 == v.entries.0
                &&& bits(out.wake)[i] == (x.activity is Halted && accepted)
                &&& take matches Some(t) ==> {
                    let y = received(
                        x,
                        VpRef { partition: p as nat, index: i as nat },
                        vmm(t.0),
                        t.1,
                    );
                    &&& pic_alone(y.events, pic)
                    &&& y == Vp {
                        regs: if t.1 is Fixed {
                            written_regs(x.regs, a.apic, a.base, a.deadline)
                        } else {
                            x.regs
                        },
                        events: a.events.union(x.events.filter(|e: Event| e.source is Pic)),
                        activity: a.activity,
                        ..x
                    }
                }
            }),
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
