// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP port's finalized scan in hv-spec's terms. Each hold found the VP `seen`, the port's view of
//! it once other CPUs ran (hv-partition's `ports::interrupt::finalized::settles`), and observed the
//! call's request there as hv-spec's step at the VP does (`Visit::observation`), with the receipt
//! that it took (`take`) and the wake that the scan reports (`woke`). So the whole scan is a run of
//! hv-spec's call, with its holds (`holds_of`) and receipts (`took_of`), as hv-partition's
//! `finalized::scanned` states it (`run::lemma_scanned`).

use hv_partition::ports::interrupt::Request as PortRequest;
use hv_partition::ports::interrupt::finalized::{Hold, model};
use hv_spec::env::received;
use hv_spec::hypercall::InterruptKind;
use hv_spec::hypercall::interrupt::scan::Request;
use hv_spec::prim::{VpIndex, VpRef};
use hv_spec::state::{Activity, Receipt, Vp};
use vstd::prelude::*;

use super::{Held, Scan};
use crate::apic::history::LocalView;
use crate::apic::pin::spec::vmm;
use crate::directory::interrupt::{Route, Visit};
use crate::directory::slot::addressed::spec::at;
use crate::directory::slot::spec::at_receiver;

pub mod proofs;
pub mod refresh;
pub mod run;

verus! {

/// The VP as its hold found it, from the port's view `v` and the APIC side `b` at the hold's start:
/// the view with the side's vLAPIC registers and pending events (`at`), and the side's activity, but
/// that a VP whose view is shut down stays shut down. The side doesn't encode a shutdown, which only
/// the VP's record holds, and hv-spec's `env::shut_run` keeps a shut-down VP's activity across other
/// CPUs' runs. The port's mark shows that the side of a VP shut down isn't halted.
pub open spec fn seen(v: Vp, b: LocalView) -> Vp {
    Vp {
        activity: if v.activity is Shutdown {
            Activity::Shutdown
        } else {
            b.activity
        },
        ..at(v, b)
    }
}

/// The directory's record of hold `h` (`Visit`), whose per-hold specs the port's holds share.
pub open spec fn visit(h: Held) -> Visit {
    Visit { entries: h.entries, result: at_receiver(h.receipt), pin: h.pin }
}

/// The request whose step a hold for `q` observes: `q`'s, but that a lowest-priority hold observes
/// a fixed interrupt's, as the directory's scan's does. Which VP takes a lowest-priority one is the
/// whole scan's choice.
pub(crate) open spec fn held_request(q: PortRequest) -> Request {
    if q.kind is LowestPriority {
        Request { kind: InterruptKind::Fixed, ..q@ }
    } else {
        q@
    }
}

/// The receipt that hold `h` for `q` took, if any, as hv-spec's step at the VP for the request
/// that the hold observes (`held_request`) takes it. For lowest priority, hv-spec's call takes it
/// only at the receiver that the whole scan picks (`Request::receivers`): every disabled match
/// took a dropped receipt, but hv-spec's step takes one only at the first, and only if no match
/// took the interrupt.
pub(crate) open spec fn take(q: PortRequest, h: Held) -> Option<(nat, Receipt)> {
    match Route::of(q) {
        Route::Bus { pend, .. } => visit(h).bus_take(pend),
        Route::Pin { pin, .. } => visit(h).pin_take(pin),
    }
}

/// The VP that hold `h` for `q` of VP `i` of child `p`, whose view is `v`, left: the VP that it found
/// (`seen`) once it took the hold's receipt (`take`), as hv-spec's `env::received` gives it. A dropped
/// receipt leaves the VP as it was.
pub(crate) open spec fn left(v: Vp, p: nat, i: nat, q: PortRequest, h: Held) -> Vp {
    let x = seen(v, h.entries.0.value()->Some_0);
    match take(q, h) {
        Some(t) => received(x, VpRef { partition: p, index: i }, vmm(t.0), t.1),
        None => x,
    }
}

/// Scan `t`'s holds for `q` of child `p`'s VPs, whose views are `vps`, in hv-spec's terms (`Hold`):
/// each one's position among them, and the VP that it found (`seen`) and left (`left`).
pub(crate) open spec fn holds_of(vps: Map<nat, Vp>, p: nat, q: PortRequest, t: Scan) -> Map<
    VpIndex,
    Hold,
> {
    Map::new(
        t.holds.dom(),
        |i: nat|
            Hold {
                at: t.holds[i].at,
                before: seen(vps[i], t.holds[i].entries.0.value()->Some_0),
                after: left(vps[i], p, i, q, t.holds[i]),
            },
    )
}

/// The receipts of scan `t` for `q` that hv-spec's call takes: its receivers' (`Request::receivers`),
/// by VP index, which their holds took (`take`).
pub(crate) open spec fn took_of(vps: Map<nat, Vp>, p: nat, q: PortRequest, t: Scan) -> Map<
    VpIndex,
    (nat, Receipt),
> {
    Map::new(q@.receivers(model(holds_of(vps, p, q, t))), |i: nat| take(q, t.holds[i])->Some_0)
}

} // verus!
