// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the VP port's scan of a finalized child for the VMM's destination-based interrupt
//! (AssertVirtualInterrupt, 0303h) gives, in hv-spec's terms (`hypercall::interrupt::scan`): one
//! hold per VP that it visited, by index, with the VP before and after the hold, and the receipts
//! of hv-spec's receivers (`Request::receivers`). It's a run of hv-spec's call (`Request::run`) whose
//! holds each found the VP that the port's view settles to once other CPUs ran, and whose wake set
//! and empty destination are the outcome's.

#[cfg(verus_only)]
use hv_spec::abi::apic::vlapic_names;
#[cfg(verus_only)]
use hv_spec::env::shut_run;
#[cfg(verus_only)]
use hv_spec::hypercall::interrupt::proofs::flags;
#[cfg(verus_only)]
use hv_spec::hypercall::interrupt::scan;
#[cfg(verus_only)]
use hv_spec::hypercall::interrupt::scan::spec::wakes;
use hv_spec::prim::VpIndex;
#[cfg(verus_only)]
use hv_spec::state::Event;
use hv_spec::state::{Receipt, Vp};
use vstd::prelude::*;

#[cfg(verus_only)]
use super::spec::bits;
#[cfg(verus_only)]
use super::{Outcome, Request};
#[cfg(verus_only)]
use crate::ports::spec::stage_b;
#[cfg(verus_only)]
use crate::ports::vps::{MAX_VPS, from_child};

verus! {

/// VP `x` of child `p` is VP `v` once other CPUs ran, as hv-spec's `env::vps_run` lets them change
/// it: only its registers, the vLAPIC's alone, its pending events, from sources that hv-spec
/// permits there, and its activity changed, and a VP that a triple fault shut down changed only as
/// `env::shut_run` lets IPIs change one. It's still a stage B VP.
pub open spec fn settles(v: Vp, x: Vp, p: nat) -> bool {
    &&& x == Vp { regs: x.regs, events: x.events, activity: x.activity, ..v }
    &&& x.regs.remove_keys(vlapic_names()) == v.regs.remove_keys(vlapic_names())
    &&& stage_b(x)
    &&& forall|e: Event| #[trigger] x.events.contains(e) ==> from_child(e, p)
    &&& v.activity is Shutdown ==> shut_run(true, v, x)
}

/// One VP's hold in a finalized scan: its position among the scan's holds, and the VP before and
/// after it, as hv-spec's `hypercall::interrupt::scan::Hold` has them (`model`), which plain builds
/// don't compile.
pub ghost struct Hold {
    pub at: nat,
    pub before: Vp,
    pub after: Vp,
}

/// A finalized scan in hv-spec's terms: its holds, by VP index, and the receipts that hv-spec's
/// receivers took (`Request::receivers`), by VP index, and the VPs that it held, by index, in the
/// order of their holds.
pub ghost struct Scanned {
    pub holds: Map<VpIndex, Hold>,
    pub took: Map<VpIndex, (nat, Receipt)>,
    pub order: Seq<VpIndex>,
}

/// Holds `holds` as hv-spec's.
pub open spec fn model(holds: Map<VpIndex, Hold>) -> Map<VpIndex, scan::Hold> {
    Map::new(
        holds.dom(),
        |i: VpIndex| scan::Hold { at: holds[i].at, before: holds[i].before, after: holds[i].after },
    )
}

/// Scan `s` of child `p`, whose VPs' views were `vps`, for valid request `q`, with outcome `out`:
/// a run of hv-spec's call over the views' VPs (`Request::run`), each of whose holds found the VP
/// that its view settles to (`settles`), with the run's wake set (`wakes`) and empty destination.
/// Each hold sits at its position in the scan's order, from the first, as hv-spec's walk visits
/// the holds (`Request::walk`).
pub open spec fn scanned(
    vps: Map<VpIndex, Vp>,
    p: nat,
    q: Request,
    s: Scanned,
    out: Outcome,
) -> bool {
    &&& q@.run(p, vps.dom(), model(s.holds), s.took)
    &&& forall|k: int|
        #![trigger s.order[k]]
        0 <= k < s.order.len() ==> s.holds.contains_key(s.order[k]) && s.holds[s.order[k]].at == k
    &&& forall|i: VpIndex| #[trigger]
        s.holds.contains_key(i) ==> s.holds[i].at < s.order.len() && s.order[s.holds[i].at as int]
            == i
    &&& forall|i: VpIndex| #[trigger]
        s.holds.contains_key(i) ==> settles(vps[i], s.holds[i].before, p)
    &&& bits(out.wake) == flags(wakes(model(s.holds), s.took), MAX_VPS as nat)
    &&& out.empty_destination == q@.empty_destination(model(s.holds))
}

/// Child `p`'s views `views` once scan `s` of its VPs, whose views were `vps`, refreshed the view of
/// each VP that it held from what the hold left there: it shows the VP that the hold left once other
/// CPUs ran (`settles`), with only its registers and pending events changed, as hv-spec's
/// `env::runs_settle` from the call's end needs of a VP that a triple fault shut down. The views of
/// the VPs that it didn't hold stay.
pub open spec fn refreshed(
    vps: Map<VpIndex, Vp>,
    views: Map<VpIndex, Vp>,
    p: nat,
    s: Scanned,
) -> bool {
    &&& views.dom() == vps.dom()
    &&& forall|i: VpIndex| #[trigger]
        views.contains_key(i) ==> if s.holds.contains_key(i) {
            &&& views[i] == Vp { regs: views[i].regs, events: views[i].events, ..vps[i] }
            &&& settles(s.holds[i].after, views[i], p)
        } else {
            views[i] == vps[i]
        }
}

} // verus!
