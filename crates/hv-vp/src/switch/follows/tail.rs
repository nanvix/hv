// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The rest of a stage B VP's run once hv's work for an exit called for a stop (`child::steps::Own::Ends`):
//! a HLT after which the VP sleeps, or an EOI for the VMM (`super`).
//!
//! hv-spec's VP is idle from there on (`Leg::ends`), so hv-spec has no step for what's left of the list: the
//! exit's handling ends, and the CPU goes back to the root. That the VP that the run returns is still the
//! one that hv-spec left is `lemma_tail`'s: the list alone gives it, if the exit cut no delivery short.

use vstd::prelude::*;

use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;

use super::live::{lemma_live_kept, live, on_cpu};
use super::spec::{kept, point};
use crate::child::steps::{Own, Phase, Point, Step, Steps};
use crate::child::{Exited, Stop, concluded, spec_is_pic};
use crate::record::Record;

verus! {

/// hv's work for the exit at point `p`, a stage B VP's, called for the stop `due`, one that such work calls
/// for: it neither shuts the VP down nor stops the machine.
pub open spec fn returning<B: ControlBlock>(p: Point<B>, due: Stop) -> bool {
    &&& p.rec.apic
    &&& p.phase matches Phase::Exited { did, .. } && did.own == Own::Ends(due)
    &&& !(due is Shutdown || due is Reset || due is MachineCheck)
}

/// A step that does hv's work for an exit calls for no other stop (`returning`).
proof fn lemma_called<B: ControlBlock>(step: Step<B>, from: Point<B>, to: Point<B>)
    requires
        step.ok(from, to),
        step.stop() is None,
        !(from.phase matches Phase::Exited { did, .. } && did.own is Ends),
        to.phase matches Phase::Exited { did, .. } && did.own is Ends,
    ensures
        returning(to, to.phase->did.own->Ends_0),
{
}

/// `lemma_tail`, from point `i` on, where hv's work called for `due`. If the exit cut no delivery short, no
/// event went back there either, and the PIC's vectors go where they belong for the delivery that the entry
/// held back, if they haven't yet: what the exit's own step says of them at the end (`none_lost`) holds all
/// along, since `Did::back` only grows.
proof fn lemma_returns<B: ControlBlock>(
    run: Steps<B>,
    rec: Record<B>,
    left: Option<u8>,
    stop: Stop,
    due: Stop,
    i: nat,
)
    requires
        run.ends(rec, left, Phase::Out, Some(stop)),
        i <= run.steps.len(),
        returning(run.at(i as int), due),
    ensures
        stop == due,
        rec == kept(run.at(i as int)),
        run.at(i as int).phase matches Phase::Exited { info, held, did, .. } && (
        info.interrupted is None ==> {
            &&& left == run.at(i as int).left
            &&& did.back == Set::<Injection>::empty()
            &&& did.pic matches Some(redo) ==> redo == held
            &&& forall|j: int|
                i <= j < run.steps.len() ==> !((#[trigger] run.steps[j]).0 is Untaken)
        }),
    decreases run.steps.len() - i,
{
    run.lemma_steps(rec, left, Phase::Out, Some(stop));
    let (step, to) = run.steps[i as int];
    assert(step.ok(run.at(i as int), to) && run.at(i as int + 1) == to);
    if to.phase is Exited {
        assert(i + 1 < run.steps.len() && step.stop() is None);
        lemma_returns(run, rec, left, stop, due, i + 1);
        reveal(spec_is_pic);
        if let Step::Untaken(u) = step {
            assert(to.phase->did.back.contains(u.injection));
        }
    } else {
        reveal(concluded);
        reveal(Exited::ok);
        assert(Set::<Injection>::empty().union(Set::empty()) =~= Set::empty());
    }
}

/// Where hv's work for the exit called for a stop at step `i` of a stage B VP's run (`Leg::ends`), the rest
/// of the run only returns, for that stop: the record that it returns is the one of the point after the
/// step, as the exit's end leaves it (`kept`), with which `Leg::end` compares hv-spec's idle VP. And if the
/// exit cut no delivery short, no event goes back after the step (`Step::Untaken`), so the run writes the
/// VP's APIC side no more, and the run page's vector stays.
///
/// An exit that cuts a delivery short while its entry held another one back displaces that one, and after an
/// EOI, hv gives it back only once hv-spec's VP is idle, which has no `Untake`. No processor reports a
/// cut-short delivery for an instruction's own exit, but nothing here says so (`ExitInfo::wf`).
pub proof fn lemma_tail<B: ControlBlock>(
    run: Steps<B>,
    rec: Record<B>,
    left: Option<u8>,
    stop: Stop,
    i: nat,
)
    requires
        run.ends(rec, left, Phase::Out, Some(stop)),
        i < run.steps.len(),
        !(run.at(i as int).phase matches Phase::Exited { did, .. } && did.own is Ends),
        run.steps[i as int].1.phase matches Phase::Exited { did, .. } && did.own is Ends,
    ensures
        ({
            let to = run.steps[i as int].1;
            &&& rec == kept(to)
            &&& to.phase matches Phase::Exited { info, did, .. } && {
                &&& did.own == Own::Ends(stop)
                &&& info.interrupted is None ==> {
                    &&& left == to.left
                    &&& forall|j: int|
                        i < j < run.steps.len() ==> !((#[trigger] run.steps[j]).0 is Untaken)
                }
            }
        }),
{
    run.lemma_steps(rec, left, Phase::Out, Some(stop));
    let (step, to) = run.steps[i as int];
    assert(step.ok(run.at(i as int), to) && run.at(i as int + 1) == to);
    assert(i + 1 < run.steps.len() && step.stop() is None);
    lemma_called(step, run.at(i as int), to);
    lemma_returns(run, rec, left, stop, to.phase->did.own->Ends_0, i + 1);
}

/// Once hv's work for an exit called for a stop, the VP runs no more, so what the CPU holds of it stays to the
/// run's end.
proof fn lemma_rests<B: ControlBlock>(
    run: Steps<B>,
    after: spec_fn(nat) -> Record<B>,
    rec: Record<B>,
    left: Option<u8>,
    stop: Stop,
    i: nat,
    j: nat,
)
    requires
        run.ends(rec, left, Phase::Out, Some(stop)),
        0 < i <= j <= run.steps.len(),
        run.at(i as int).phase matches Phase::Exited { did, .. } && did.own is Ends,
    ensures
        on_cpu(run, after, j) == on_cpu(run, after, i),
        j < run.steps.len() ==> (run.at(j as int).phase matches Phase::Exited { did, .. }
            && did.own is Ends),
    decreases j - i,
{
    run.lemma_steps(rec, left, Phase::Out, Some(stop));
    if i < j {
        let k = (j - 1) as nat;
        lemma_rests(run, after, rec, left, stop, i, k);
        let (step, to) = run.steps[k as int];
        assert(step.ok(run.at(k as int), to) && run.at(k as int + 1) == to);
        if j < run.steps.len() {
            assert(step.stop() is None);
        }
    }
}

/// `lemma_tail` with what the CPU holds of the VP: the record that the run returns, with what the CPU holds at the
/// run's end (`live`), which the host then saves (`live::lemma_live_shown`), is the one with which `Leg::end`
/// compares hv-spec's idle VP.
pub proof fn lemma_returned<B: ControlBlock>(
    run: Steps<B>,
    after: spec_fn(nat) -> Record<B>,
    rec: Record<B>,
    left: Option<u8>,
    stop: Stop,
    i: nat,
)
    requires
        run.ends(rec, left, Phase::Out, Some(stop)),
        i < run.steps.len(),
        !(run.at(i as int).phase matches Phase::Exited { did, .. } && did.own is Ends),
        run.steps[i as int].1.phase matches Phase::Exited { did, .. } && did.own is Ends,
    ensures
        live(rec, on_cpu(run, after, run.steps.len())) == kept(point(run, after, i + 1)),
{
    run.lemma_steps(rec, left, Phase::Out, Some(stop));
    let (step, to) = run.steps[i as int];
    assert(step.ok(run.at(i as int), to) && run.at(i as int + 1) == to);
    lemma_tail(run, rec, left, stop, i);
    lemma_rests(run, after, rec, left, stop, i + 1, run.steps.len());
    lemma_live_kept(to, on_cpu(run, after, i + 1));
}

} // verus!
