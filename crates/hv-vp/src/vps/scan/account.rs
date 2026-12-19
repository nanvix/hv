// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Each hold of the VP port's finalized scan in hv-spec's terms. The hold found the VP `seen`, the
//! port's view of it once other CPUs ran (`settles`, after hv-spec's `env::vps_run`), and observed
//! the call's request there as hv-spec's step at the VP does (`Visit::observation`), with the
//! receipt that it took (`take`) and the wake that the scan reports (`woke`).

use hv_partition::ports::interrupt::Request as PortRequest;
use hv_partition::ports::spec::stage_b;
use hv_partition::ports::vps::from_child;
use hv_spec::abi::apic::vlapic_names;
use hv_spec::env::shut_run;
use hv_spec::hypercall::InterruptKind;
use hv_spec::hypercall::interrupt::scan::Request;
use hv_spec::state::{Activity, Event, Receipt, Vp};
use vstd::prelude::*;

use super::Held;
use crate::apic::history::LocalView;
use crate::directory::interrupt::{Route, Visit};
use crate::directory::slot::addressed::spec::at;
use crate::directory::slot::spec::at_receiver;

pub mod proofs;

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

/// VP `x` of partition `p` is VP `v` once other CPUs ran, as hv-spec's `env::vps_run` lets them
/// change it: only its registers, the vLAPIC's alone, its pending events, from sources that hv-spec
/// permits there, and its activity changed, and a VP that a triple fault shut down changed only as
/// `env::shut_run` lets IPIs change one. It's still a stage B VP.
pub open spec fn settles(v: Vp, x: Vp, p: nat) -> bool {
    &&& x == Vp { regs: x.regs, events: x.events, activity: x.activity, ..v }
    &&& x.regs.remove_keys(vlapic_names()) == v.regs.remove_keys(vlapic_names())
    &&& stage_b(x)
    &&& forall|e: Event| #[trigger] x.events.contains(e) ==> from_child(e, p)
    &&& v.activity is Shutdown ==> shut_run(true, v, x)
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

/// The receipt that hold `h` for `q` took, as hv-spec's step at the VP takes it, if any.
pub(crate) open spec fn take(q: PortRequest, h: Held) -> Option<(nat, Receipt)> {
    match Route::of(q) {
        Route::Bus { pend, .. } => visit(h).bus_take(pend),
        Route::Pin { pin, .. } => visit(h).pin_take(pin),
    }
}

} // verus!
