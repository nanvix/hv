// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the VP port's scan of a finalized child for the VMM's destination-based interrupt
//! (AssertVirtualInterrupt, 0303h) gives, in hv-spec's terms (`hypercall::interrupt::scan`): one
//! hold per VP that it visited, by index, with the VP before and after the hold, and the receipts
//! of the VPs that received the interrupt. It's a run of hv-spec's call (`Request::run`) whose
//! holds each found the VP that the port's view settles to once other CPUs ran, and whose wake set
//! and empty destination are the outcome's.

use hv_spec::abi::apic::vlapic_names;
use hv_spec::env::shut_run;
use hv_spec::hypercall::interrupt::proofs::flags;
use hv_spec::hypercall::interrupt::scan::Hold;
use hv_spec::hypercall::interrupt::scan::spec::wakes;
use hv_spec::prim::VpIndex;
use hv_spec::state::{Event, Receipt, Vp};
use vstd::prelude::*;

use super::spec::bits;
use super::{Outcome, Request};
use crate::ports::spec::stage_b;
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

/// A finalized scan in hv-spec's terms: its holds, by VP index, and the receipts that its
/// receivers took, by VP index.
pub ghost struct Scanned {
    pub holds: Map<VpIndex, Hold>,
    pub took: Map<VpIndex, (nat, Receipt)>,
}

/// Scan `s` of child `p`, whose VPs' views were `vps`, for valid request `q`, with outcome `out`:
/// a run of hv-spec's call over the views' VPs (`Request::run`), each of whose holds found the VP
/// that its view settles to (`settles`), with the run's wake set (`wakes`) and empty destination.
pub open spec fn scanned(
    vps: Map<VpIndex, Vp>,
    p: nat,
    q: Request,
    s: Scanned,
    out: Outcome,
) -> bool {
    &&& q@.run(p, vps.dom(), s.holds, s.took)
    &&& forall|i: VpIndex| #[trigger]
        s.holds.contains_key(i) ==> settles(vps[i], s.holds[i].before, p)
    &&& bits(out.wake) == flags(wakes(s.holds, s.took), MAX_VPS as nat)
    &&& out.empty_destination == q@.empty_destination(s.holds)
}

} // verus!
