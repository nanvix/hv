// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a dispatch's hold that applies a stage B VP's latches does to the VP's APIC side
//! (`super::latch_hold`).

use vstd::prelude::*;

use hv_hwspec::lapic::mode::apic_wf;
use hv_spec::abi::xsave::table_result;
use hv_spec::exit::{CHILD_CODE_ATTRIBUTES, child_init_state, sipi_state};
use hv_spec::prim::VpRef;
use hv_spec::state::{Activity, Event};
use hv_virt::block::ControlBlock;

use crate::apic::halt::spec::{decision, pended};
use crate::apic::halt::{Halt, Waiting};
use crate::apic::history::LocalView;
use crate::apic::latch::spec::applied;
use crate::apic::plan::spec::{expires, tied_view, vlapic_regs_wf};
use crate::apic::timer::Now;
use crate::apic::timer::spec::due_at;
use crate::child::{Latched, both_pending};
use crate::record::Record;
use crate::vps::regs::spec::kept;

verus! {

/// A hold of stage B VP `vp`'s lock found APIC side `start`, and `before` once the timer expired:
/// the same side (`same`), unless the timer was due at the time `now` and expired, pending its
/// events from `vp`, as hv-spec's `Step::Expire` does (`plan::spec::expires`), with `start` tied
/// and its vLAPIC as hv-vlapic's always is (`plan::spec::vlapic_regs_wf`), so that hv-spec's model
/// of the VP reads it (`switch::stage_b::expire`), on the refusal's path too, whose T5 hook carries
/// this alone (`child::LatchRefused`). It's opaque, as `latch_holds` is, so that the dispatch's
/// proofs of a refusal carry it as it is.
#[verifier::opaque]
pub open spec fn expiry(
    start: LocalView,
    before: LocalView,
    same: bool,
    vp: VpRef,
    now: Now,
) -> bool {
    &&& tied_view(start)
    &&& vlapic_regs_wf(start)
    &&& same == !due_at(start, now)
    &&& same ==> before == start
    &&& !same ==> expires(start, vp, now, before)
}

/// A dispatch's hold of a stage B VP's lock found APIC side `start`, decided from `before` once
/// the VMM's NMI pended if `nmi` (`apic::halt::spec::pended`) and the latches applied
/// (`apic::latch::spec::applied`), and left `after`, with decision `d`, with `w` and the PIC's
/// vector `pic` in the VP's run page, and the time `now`: `before` is `start` (`same`), unless the
/// timer was due at `now` and expired, pending its events from VP `vp` (`expiry`); `d` is none
/// for a VP that the latches leave active, and otherwise `decision` in the activity that they
/// leave; and `after` is the side that they leave, active if the VP wakes. The three are tied,
/// and `before`'s registers are well formed. It's opaque, so that a caller that reads none of it
/// doesn't unfold it.
#[verifier::opaque]
pub open spec fn latch_holds(
    start: LocalView,
    before: LocalView,
    after: LocalView,
    same: bool,
    vp: VpRef,
    nmi: bool,
    w: Waiting,
    pic: Option<u8>,
    now: Now,
    d: Option<Halt>,
) -> bool {
    let read = applied(pended(before, nmi));
    &&& tied_view(start)
    &&& tied_view(before)
    &&& tied_view(after)
    &&& apic_wf(before.apic)
    &&& expiry(start, before, same, vp, now)
    &&& d == if read.activity is Active {
        None
    } else {
        Some(decision(read.activity, read, w, pic))
    }
    &&& after == LocalView {
        activity: if d == Some(Halt::Wake) {
            Activity::Active
        } else {
            read.activity
        },
        ..read
    }
}

/// INIT, if `inits`, and then the SIPI of vector `starts`, if any, took stage B VP record `rec`
/// to `mid` and then to `after`, as hv-spec's DispatchVp applies them to the VP's registers
/// (`exit::child_init_state`, with the signature that the VP's CPUID table gives, and
/// `sipi_state`), with its CPUID table and run page kept (`switch::latch::lemma_latched_ok`). It's
/// opaque, so that the hold passes it on without unfolding the VP's model.
#[verifier::opaque]
pub open spec fn latched_regs<B: ControlBlock>(
    rec: Record<B>,
    mid: Record<B>,
    after: Record<B>,
    inits: bool,
    starts: Option<u8>,
) -> bool {
    let (r, m, a) = (
        rec.view(Set::<Event>::empty()),
        mid.view(Set::<Event>::empty()),
        after.view(Set::<Event>::empty()),
    );
    &&& m.regs == if inits {
        child_init_state(r.regs, table_result(r.cpuid, 1, 0).0)
    } else {
        r.regs
    }
    &&& a.regs == match starts {
        Some(x) => sipi_state(m.regs, x as nat, CHILD_CODE_ATTRIBUTES),
        None => m.regs,
    }
    &&& m.cpuid == r.cpuid
    &&& a.cpuid == m.cpuid
    &&& mid.run_page == rec.run_page
    &&& after.run_page == mid.run_page
}

/// A dispatch's hold applied the latches of a stage B VP whose record was `rec` and whose APIC side
/// it read as `l`, once the timer expired, with the run page's NMI if `nmi` and the PIC's vector
/// `pic` in the run page, as hv-spec's DispatchVp applies them (T5, `child::Latched::ok`): to the
/// side with the NMI pended (`apic::halt::spec::pended`), giving record `latched`, which it then
/// checked, on the refusal's path too. `l` is tied, and `latched` keeps `rec`'s parts that a
/// register write keeps (`vps::regs::spec::kept`) and has both a delivery to redo and a pending
/// exception event only if `rec` has (`child::both_pending`), as INIT clears the delivery and a
/// SIPI keeps it.
#[verifier::opaque]
pub open spec fn latched_as<B: ControlBlock>(
    rec: Record<B>,
    l: LocalView,
    nmi: bool,
    pic: Option<u8>,
    latched: Record<B>,
) -> bool {
    let apic = pended(l, nmi);
    &&& tied_view(l)
    &&& (Latched { rec, apic, pic, latched, applied: applied(apic) }).ok()
    &&& kept(rec, latched)
    &&& both_pending(latched) ==> both_pending(rec)
}

} // verus!
