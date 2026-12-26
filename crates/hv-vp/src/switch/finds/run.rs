// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child runs on the registers of hv-spec's VP all along a dispatch's run (T6, #3026):
//! `lemma_finds`.
//!
//! hv-spec follows the run (`follows`, T7), and its VP has registers all the time. Where hv enters
//! the VP, the entry's first run finds what that VP has (`lemma_state`). Where its last run ends,
//! hv-spec's `Run` takes the VP to what that run left (`lemma_run_to`). And every run that the
//! CPU made for the dispatch is one of these (`lemma_all`). So the VP that hv-spec follows is the
//! one that the CPU ran, and what it ran on is no other VP's, nor the root's.
//!
//! While the VP runs, only the CPU has its XSAVE state and the MSRs that hv switches in software,
//! so T7 has a record stand for what the CPU holds after each of the VP's runs to an exit
//! (`follows::live`), whichever it is. Here, it's one that has what the CPU held there (`mirrors`),
//! as hv's host would save it (`child::Host::leave`). That there's one is a premise. The run's own
//! record always has the VP's XCR0 and IA32_XSS, and that the CPU holds these is proved.
//!
//! The proof goes along the run's steps (`lasts`). Between two entries, hv changes neither what the
//! CPU holds of the VP nor what the record has of it, but for the XCR0 and the IA32_XSS that an
//! exit of the VP's asks for, which it sets in both.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::regs::Reg as HwReg;
use hv_spec::abi::apic::vlapic_names;
use hv_spec::abi::reg_value;
use hv_spec::abi::xsave::XSAVE_REST;
use hv_spec::prim::{CpuId, Regs, VpRef};
use hv_spec::state::State;
use hv_virt::block::ControlBlock;
use hv_virt::guest::spec::Guest;
use hv_virt::held::Held;
use hv_virt::processor::Processor;

use super::{ends, finds, goes_on, leaves, lemma_runs, same_regs, stays};
use crate::child::own::spec::effect as own_effect;
use crate::child::runs::{count, found, last, left, lemma_count, lemma_entry};
use crate::child::spec::vlapic_access;
use crate::child::steps::{Phase, Point, Step, Steps};
use crate::child::{Exited, Handled, Served, Stop, concluded, reflected_on, requeued, serves};
use crate::dispatch::ran::{Ran, lemma_current, loaded as loaded_in, on_own};
use crate::record::Record;
use crate::switch::IA32_XSS;
use crate::switch::follows::live::lemma_live_own;
use crate::switch::follows::side::lemma_held_over;
use crate::switch::follows::spec::{Leg, at, kept, leg, point};
use crate::switch::held::{Switched, due, recorded, stands, syscalls};
use crate::switch::proofs::{lemma_disjoint, lemma_switched_msrs};
use crate::switch::spec::software_switched;
use crate::switch::view::loaded;
use crate::vps::regs::spec::{at as at_place, held, loc, names};

verus! {

/// How many runs of the guest the CPU made in the entries of a run's first `i` steps.
pub open spec fn made<B: ControlBlock>(run: Steps<B>, i: nat) -> nat {
    count(run.upto(i as int).entries())
}

/// `after` has a record of what the CPU held of the VP after each of its runs to an exit, as the
/// host would save it there (`child::Host::leave`): with it, the run's record there has what the
/// CPU held (`mirrored`).
pub open spec fn mirrors<B: ControlBlock>(run: Steps<B>, after: spec_fn(nat) -> Record<B>) -> bool {
    forall|i: nat|
        i < run.steps.len() ==> (#[trigger] run.steps[i as int].0 matches Step::Ran(m) ==> mirrored(
            m.has,
            point(run, after, i + 1).rec,
        ))
}

/// Record `rec` has what the CPU holds of its VP, `held`, as `held::stands` says it, but for XCR0
/// and IA32_XSS (`has_all`). Under SVM, the VP's control block has the record's SYSCALL MSRs.
pub open spec fn mirrored<B: ControlBlock>(held: Held, rec: Record<B>) -> bool {
    &&& has_all(held, rec)
    &&& B::switches_syscall() ==> rec.block.guest().syscall == Some(syscalls(rec))
}

/// The CPU holds, `held`, what record `rec` has in each register that hv switches itself and the
/// record has, but for XCR0 and IA32_XSS.
pub open spec fn has_all<B: ControlBlock>(held: Held, rec: Record<B>) -> bool {
    forall|r: HwReg|
        software_switched::<B>(r) && recorded(rec, r) && !(r is Xcr0) && r != HwReg::Msr(IA32_XSS)
            ==> #[trigger] held.at(r) == due(rec, r)
}

/// An exit that hv serves itself changes neither what the VP's CPUID enables nor the SYSCALL MSRs
/// that its control block has.
proof fn lemma_served<B: ControlBlock>(x: Served<B>)
    requires
        x.ok(),
    ensures
        x.exited.rec.limits == x.exited.ran.limits,
        x.exited.rec.block.guest().syscall == x.exited.ran.block.guest().syscall,
{
    let e = x.exited;
    if e.info.exit is Exception {
        reveal(reflected_on);
        reveal(Exited::injected);
    } else {
        reveal(Exited::effected);
        let (mid, h) = choose|mid: Record<B>, h: Handled| #[trigger]
            serves(e.ran, mid, e.info, x.calls, x.read, x.syscfg, h) && !(h is Vmm) && concluded(
                mid,
                Record { redo_pic: mid.redo_pic, ..e.rec },
                e.info,
                e.held,
                h,
            );
        assert(mid.limits == e.ran.limits && mid.block.guest().syscall
            == e.ran.block.guest().syscall) by {
            reveal(serves);
            reveal(own_effect);
            reveal(crate::child::mtrr::spec::access);
        }
        reveal(concluded);
    }
}

/// A step that leads from point `from` to point `to` is a run of the VP to an exit, or it changes
/// neither the SYSCALL MSRs that the VP's control block has, nor what the VP's CPUID enables.
spec fn frames<B: ControlBlock>(step: Step<B>, from: Point<B>, to: Point<B>) -> bool {
    if step is Ran {
        to.phase is Exited
    } else {
        &&& to.rec.limits == from.rec.limits
        &&& to.rec.block.guest().syscall == from.rec.block.guest().syscall
    }
}

/// Only the VP's own runs change the SYSCALL MSRs that its control block has, and no step of a run
/// that goes on changes what the VP's CPUID enables: hv's plans and its handling of an exit leave
/// both.
proof fn lemma_frames<B: ControlBlock>(step: Step<B>, from: Point<B>, to: Point<B>)
    requires
        step.ok(from, to),
        step.stop() is None,
    ensures
        frames(step, from, to),
{
    match step {
        Step::Passed(_) => {
            reveal(Exited::ok);
        },
        Step::Served(x) => lemma_served(x),
        Step::Accessed(_) => {
            reveal(vlapic_access);
        },
        Step::Finished(_) => {
            reveal(concluded);
        },
        _ => {},
    }
}

/// What the last entry before point `i` of a run left in the CPU, or the CPU held as the run began,
/// `start`, is what the run's record there has, with what the CPU held after the VP's runs, `after`
/// (`follows::spec::point`), but for XCR0 and IA32_XSS, which hv may have set since, in the CPU and
/// in the record alike (`mirrored`).
spec fn lasts<B: ControlBlock>(
    run: Steps<B>,
    after: spec_fn(nat) -> Record<B>,
    start: Switched,
    i: nat,
) -> bool {
    mirrored(last(start, run.upto(i as int).entries()).held, point(run, after, i).rec)
}

/// Record `b`, whose XSAVE area, of the same components, and whose MSRs but IA32_XSS are record
/// `a`'s, has what `a` does (`has_all`).
proof fn lemma_has_all<B: ControlBlock>(held: Held, a: Record<B>, b: Record<B>)
    requires
        has_all(held, a),
        b.limits == a.limits && b.xsave_perm == a.xsave_perm,
        forall|k: int| 0 <= k < 6 ==> b.msrs[k] == #[trigger] a.msrs[k],
    ensures
        has_all(held, b),
        syscalls(b) == syscalls(a),
{
    lemma_switched_msrs();
    assert forall|r: HwReg|
        software_switched::<B>(r) && recorded(b, r) && !(r is Xcr0) && r != HwReg::Msr(
            IA32_XSS,
        ) implies #[trigger] held.at(r) == due(b, r) by {
        if r is Xstate {
            assert(loaded(b, r) =~= loaded(a, r));
        }
        assert(due(b, r) == due(a, r));
    }
}

/// `lasts` goes on with the run's step `i`: an entry leaves in the CPU what the record has then
/// (`mirrors`), and any other step changes nothing of it.
proof fn lemma_lasts_on<B: ControlBlock>(
    run: Steps<B>,
    after: spec_fn(nat) -> Record<B>,
    start: Switched,
    i: nat,
)
    requires
        i < run.steps.len(),
        run.steps[i as int].1 == run.at((i + 1) as int),
        frames(run.steps[i as int].0, run.at(i as int), run.at((i + 1) as int)),
        mirrors(run, after),
        lasts(run, after, start, i),
    ensures
        lasts(run, after, start, i + 1),
{
    let (a, b) = (point(run, after, i).rec, point(run, after, i + 1).rec);
    run.lemma_upto(i as int);
    if !(run.steps[i as int].0 is Ran) {
        lemma_has_all(last(start, run.upto(i as int).entries()).held, a, b);
    }
}

/// `lasts` goes along the run's first `i` steps, none of which ends it.
proof fn lemma_lasts<B: ControlBlock>(
    run: Steps<B>,
    after: spec_fn(nat) -> Record<B>,
    start: Switched,
    i: nat,
)
    requires
        i <= run.steps.len(),
        forall|k: int|
            0 <= k < i ==> (#[trigger] run.steps[k]).0.ok(run.at(k), run.at(k + 1))
                && run.steps[k].0.stop() is None && run.steps[k].1 == run.at(k + 1),
        mirrors(run, after),
        lasts(run, after, start, 0),
    ensures
        lasts(run, after, start, i),
    decreases i,
{
    if i > 0 {
        let k = (i - 1) as nat;
        lemma_lasts(run, after, start, k);
        lemma_frames(run.steps[k as int].0, run.at(k as int), run.at(i as int));
        lemma_lasts_on(run, after, start, k);
    }
}

/// Where hv makes an entry, and where one ends, the CPU holds, `now`, what record `rec` has in each
/// register that hv switches itself (`stands`): it held that but for XCR0 and IA32_XSS after the
/// last entry, `before` (`mirrored`), since then hv set at most these two (`Switched::reloads`),
/// and the CPU holds the record's of both (`Switched::current`).
proof fn lemma_stands<B: ControlBlock>(before: Switched, now: Switched, rec: Record<B>)
    requires
        mirrored(before.held, rec),
        before.reloads::<B>(now),
        now.current(),
        now.xcr0 == rec.xcr0 && now.xss == rec.msrs[6],
    ensures
        stands(rec, now.held),
{
    lemma_switched_msrs();
    assert forall|r: HwReg|
        software_switched::<B>(r) && recorded(rec, r) implies #[trigger] now.held.at(r) == due(
        rec,
        r,
    ) by {
        lemma_disjoint::<B>(r, true);
    }
}

/// The CPU holds what's due to a VP (`lasts`) as a dispatch's run of it begins, and still where the
/// run's step `i` does.
proof fn lemma_at_step<B: ControlBlock>(
    rec: Record<B>,
    ran: Ran<B>,
    stop: Stop,
    after: spec_fn(nat) -> Record<B>,
    i: nat,
)
    requires
        ran.ok(rec, stop),
        mirrors(ran.steps, after),
        i < ran.steps.steps.len(),
    ensures
        lasts(ran.steps, after, Switched::of(ran.had, ran.steps.first().rec), i),
        Switched::of(ran.had, ran.steps.first().rec).current(),
        ({
            let (step, to) = ran.steps.steps[i as int];
            &&& step.ok(ran.steps.at(i as int), to)
            &&& to == ran.steps.at((i + 1) as int)
        }),
{
    reveal(Ran::ok);
    let (run, first) = (ran.steps, ran.steps.first().rec);
    let start = Switched::of(ran.had, first);
    run.lemma_steps(ran.end, ran.pic, Phase::Out, Some(ran.stop));
    assert(lasts(run, after, start, 0) && start.current()) by {
        reveal(loaded_in);
        lemma_current(rec, first, ran.had);
        run.lemma_upto(0);
        lemma_live_own(first);
        assert(has_all(ran.had, rec));
        lemma_has_all(ran.had, rec, first);
    }
    lemma_lasts(run, after, start, i);
}

/// Registers that are the ones that record `rec` holds but for the vLAPIC's are the record's
/// (`same_regs`).
proof fn lemma_outside<B: ControlBlock>(regs: Regs, rec: Record<B>)
    requires
        regs.remove_keys(vlapic_names()) == held(rec, rec.limits.features).remove_keys(
            vlapic_names(),
        ),
    ensures
        same_regs(regs, rec),
{
    let now = held(rec, rec.limits.features);
    let (x, y) = (regs.remove_keys(vlapic_names()), now.remove_keys(vlapic_names()));
    assert forall|n: nat| !vlapic_names().contains(n) implies #[trigger] reg_value(regs, n)
        == reg_value(now, n) by {
        assert(regs.contains_key(n) == x.contains_key(n) && now.contains_key(n) == y.contains_key(
            n,
        ));
        assert(x.contains_key(n) ==> x[n] == regs[n] && y[n] == now[n]);
    }
}

/// Record `a` is record `b`, but for the VP's delivery to redo, its PIC mark, and its activity.
spec fn alike<B: ControlBlock>(a: Record<B>, b: Record<B>) -> bool {
    &&& a == Record { block: a.block, redo: a.redo, redo_pic: a.redo_pic, ..b }
    &&& a.block.guest() == Guest { activity: a.block.guest().activity, ..b.block.guest() }
}

/// A record's delivery to redo, its PIC mark, and its activity are in no register of the CPU
/// (`same_regs`).
proof fn lemma_redo<B: ControlBlock>(regs: Regs, rec: Record<B>, b: Record<B>)
    requires
        same_regs(regs, rec),
        alike(rec, b),
    ensures
        same_regs(regs, b),
{
    let (now, then) = (held(rec, rec.limits.features), held(b, b.limits.features));
    assert forall|n: nat|
        !vlapic_names().contains(n) && n != name::PENDING_INTERRUPTION.0 && n
            != name::PENDING_INTERRUPTION_ORIGIN.0 implies #[trigger] reg_value(regs, n)
        == reg_value(then, n) by {
        assert(reg_value(now, n) == reg_value(then, n)) by {
            if names().contains(n) && n != XSAVE_REST {
                assert(at_place(rec, loc(n)) == at_place(b, loc(n)));
            }
        }
    }
}

/// **T6: a child runs on its own registers.** In a dispatch's run `ran`, from record `rec`, for
/// which a CPU `on` that had made `start` has made `runs` (`dispatch::ran::on_own`), step `i` is an
/// entry that ran the VP. Its runs of the guest come right after the ones of the entries before it
/// (`made`):
/// - the first found the VP's registers as hv-spec's model has them where hv enters it, at the
///   run's point `i` (`finds`, `follows::spec::point`, `lemma_state`);
/// - each later one went on from the one before it (`goes_on`);
/// - at the exit, point `i + 1`, hv-spec's VP has what the last one left (`leaves`,
///   `lemma_run_to`). If hv may have made the exit itself (`Exit::may_be_made`), it has that, or
///   what hv made of it (`ends`);
/// - and if the entry made no run, which only such an exit can have, the VP has the registers that
///   it had (`stays`).
///
/// `after` says what the CPU held of the VP at each exit of the run (`mirrors`), as in T7
/// (`follows::lemma_run`). It says nothing of a run that a machine check ended, which stops hv.
pub proof fn lemma_finds<P: Processor>(
    on: P::On,
    start: Seq<P::Run>,
    runs: Seq<P::Run>,
    rec: Record<P::Block>,
    ran: Ran<P::Block>,
    stop: Stop,
    after: spec_fn(nat) -> Record<P::Block>,
    i: nat,
)
    requires
        ran.ok(rec, stop),
        !(ran.stop is MachineCheck),
        on_own::<P>(on, start, runs, Some(ran)),
        mirrors(ran.steps, after),
        i < ran.steps.steps.len(),
        ran.steps.steps[i as int].0 is Ran,
    ensures
        ({
            let run = ran.steps;
            let (a, b) = (point(run, after, i).rec, point(run, after, i + 1).rec);
            let first = (start.len() + made(run, i)) as int;
            let next = (start.len() + made(run, i + 1)) as int;
            &&& first <= next <= runs.len()
            &&& first < next ==> finds::<P>(on, runs[first], a)
            &&& first == next ==> stays::<P>(on, a, b)
            &&& forall|k: int|
                first < k < next ==> goes_on::<P>(on, runs[k - 1], #[trigger] runs[k])
            &&& run.steps[i as int].1.phase matches Phase::Exited { info, .. } && {
                &&& first < next ==> ends::<P>(on, runs[next - 1], b, info.exit)
                &&& !info.exit.may_be_made() ==> first < next && leaves::<P>(on, runs[next - 1], b)
            }
        }),
{
    let run = ran.steps;
    let from = Switched::of(ran.had, run.first().rec);
    lemma_at_step(rec, ran, stop, after, i);
    reveal(on_own);
    run.lemma_upto(i as int);
    run.lemma_upto((i + 1) as int);
    let (all, before) = (run.entries(), run.upto(i as int).entries());
    let (k, to) = (before.len() as int, run.upto((i + 1) as int).entries());
    let e = to.last();
    assert(all[k] == e && all.take(k) =~= before);
    lemma_entry::<P>(on, (start, from), runs, all, k);
    let n = (start.len() + count(before)) as int;
    let mine = runs.take(n + e.made.runs);
    let (a, b) = (point(run, after, i).rec, point(run, after, i + 1).rec);
    lemma_stands(last(from, before), found(e), a);
    lemma_stands(left(e), left(e), b);
    lemma_runs::<P>(on, n, mine, (e.made.had, e.made.has), a, b, e.exit);
    assert(to.drop_last() =~= before);
    assert forall|k: int| n < k < n + e.made.runs implies goes_on::<P>(
        on,
        runs[k - 1],
        #[trigger] runs[k],
    ) by {
        assert(mine[k] == runs[k] && mine[k - 1] == runs[k - 1]);
    }
}

/// Each run of a guest that the CPU made for a dispatch is one of an entry of its run, as
/// `lemma_finds` has them: the ones of the steps that ran the VP, one entry's after the other's,
/// are all of them.
pub proof fn lemma_all<P: Processor>(
    on: P::On,
    start: Seq<P::Run>,
    runs: Seq<P::Run>,
    rec: Record<P::Block>,
    ran: Ran<P::Block>,
    stop: Stop,
)
    requires
        ran.ok(rec, stop),
        !(ran.stop is MachineCheck),
        on_own::<P>(on, start, runs, Some(ran)),
    ensures
        ({
            let run = ran.steps;
            &&& start.is_prefix_of(runs)
            &&& made(run, 0) == 0
            &&& runs.len() == start.len() + made(run, run.steps.len())
            &&& forall|i: nat|
                i < run.steps.len() && !((#[trigger] run.steps[i as int]).0 is Ran) ==> made(
                    run,
                    i + 1,
                ) == made(run, i)
        }),
{
    let run = ran.steps;
    reveal(on_own);
    lemma_count::<P>(on, (start, Switched::of(ran.had, run.first().rec)), runs, run.entries());
    run.lemma_upto(0);
    assert(run.steps.take(run.steps.len() as int) =~= run.steps);
    assert forall|i: nat|
        i < run.steps.len() && !((#[trigger] run.steps[i as int]).0 is Ran) implies made(run, i + 1)
        == made(run, i) by {
        run.lemma_upto(i as int);
    }
}

/// Where hv is about to enter the VP, at point `p` of the run, hv-spec's state that T7 has there
/// (`follows::spec::at`) has the registers of the run's record (`same_regs`). So the entry's first
/// run finds its VP's (`finds`).
pub proof fn lemma_state<B: ControlBlock>(s: State, cpu: CpuId, v: VpRef, p: Point<B>)
    requires
        at(s, cpu, v, p),
        p.phase is Planned,
    ensures
        same_regs(s.vp(v).regs, p.rec),
{
    reveal(at);
    let regs = s.vp(v).regs;
    if let Phase::Planned { plan, carried, .. } = p.phase {
        let rec = requeued(p.rec, plan.inject, carried is Some);
        lemma_outside(regs, rec);
        lemma_redo(regs, rec, p.rec);
    }
}

/// The record to whose registers hv-spec's `Run` takes the VP in T7's steps for step `step` of a
/// run (`Leg::takes`), from point `from` to point `to`, if there's a `Run` among them.
pub open spec fn run_to<B: ControlBlock>(step: Step<B>, from: Point<B>, to: Point<B>) -> Option<
    Record<B>,
> {
    match step {
        Step::Accessed(a) => if a.outcome is Unclaimed {
            None
        } else {
            Some(kept(from))
        },
        Step::Halted(..) => Some(kept(from)),
        Step::Passed(e) | Step::Shut(e) => Some(e.rec),
        Step::Forwarded(e, _) => Some(e.at()),
        Step::Reflected(e) => Some(e.ran),
        Step::Served(x) => if x.exited.info.exit is Exception {
            Some(x.exited.ran)
        } else {
            Some(x.exited.at())
        },
        Step::Finished(_) => if from.phase matches Phase::Exited { did, .. } && did.own is Claimed {
            Some(to.rec)
        } else {
            None
        },
        _ => None,
    }
}

/// Step `k` of a run leaves hv at the exit where it was, with hv-spec's `Run` still to come.
pub open spec fn waits<B: ControlBlock>(run: Steps<B>, k: int) -> bool {
    let (step, to) = run.steps[k];
    &&& step.ok(run.at(k), to) && to == run.at(k + 1)
    &&& step.stop() is None
    &&& to.phase is Exited
    &&& run_to(step, run.at(k), to) is None
}

/// Where hv waits with hv-spec's `Run` for the exit at point `i` of a run, up to point `j`, it
/// leaves the VP's record as it was.
proof fn lemma_waits<B: ControlBlock>(
    run: Steps<B>,
    after: spec_fn(nat) -> Record<B>,
    i: nat,
    j: nat,
)
    requires
        i <= j <= run.steps.len(),
        run.at(i as int).phase is Exited,
        forall|k: int| i <= k < j ==> #[trigger] waits(run, k),
    ensures
        run.at(j as int).phase is Exited,
        alike(point(run, after, j).rec, point(run, after, i).rec),
    decreases j,
{
    if i < j {
        let k = (j - 1) as nat;
        lemma_waits(run, after, i, k);
        assert(waits(run, k as int));
        let (a, b) = (run.at(k as int).rec, run.at(j as int).rec);
        assert(alike(b, a)) by {
            reveal(vlapic_access);
        }
        assert(alike(point(run, after, j).rec, point(run, after, k).rec));
    }
}

/// T7's steps for step `l` of a run have hv-spec's `Run` to the record that `run_to` says.
proof fn lemma_takes<B: ControlBlock>(l: Leg<B>, t: State)
    requires
        l.takes(t),
    ensures
        run_to(l.step, l.from, l.to) matches Some(rec) ==> l.runs(rec),
{
    reveal(Leg::takes);
}

/// That record is the one at the step's start, but for the delivery to redo, its mark, and the
/// VP's activity.
proof fn lemma_at_exit<B: ControlBlock>(l: Leg<B>)
    requires
        l.step.ok(l.from, l.to),
        l.from.phase is Exited,
    ensures
        run_to(l.step, l.from, l.to) matches Some(rec) ==> alike(rec, l.from.rec),
{
    match l.step {
        Step::Passed(_) => {
            reveal(Exited::ok);
        },
        Step::Shut(_) => {
            reveal(Exited::shut);
        },
        Step::Finished(_) => {
            reveal(concluded);
        },
        _ => {},
    }
}

/// And at the exit, point `i` of the run, hv-spec's `Run` takes the VP to registers of the run's
/// record there (`same_regs`), so to what the entry's last run left (`leaves`): in the step `j`
/// that has the `Run` (`run_to`), the first one that does, T7's steps (`l`, `Leg::takes`) have it
/// run to a record with at most another delivery to redo, or another activity (`alike`).
///
/// It says nothing of an exit that no such step follows: one at which hv stops the machine, or
/// finds no APIC side for a stage B VP, which T7's premises rule out (`Leg::given`).
pub proof fn lemma_run_to<B: ControlBlock>(
    run: Steps<B>,
    after: spec_fn(nat) -> Record<B>,
    i: nat,
    j: nat,
    l: Leg<B>,
    t: State,
)
    requires
        i <= j < run.steps.len(),
        run.at(i as int).phase is Exited,
        forall|k: int| i <= k < j ==> #[trigger] waits(run, k),
        l == leg(run, after, j, l.s, l.cpu, l.v, l.side),
        l.step.ok(l.from, l.to),
        l.takes(t),
    ensures
        run_to(l.step, l.from, l.to) matches Some(rec) ==> {
            &&& l.runs(rec)
            &&& same_regs(l.regs(rec), point(run, after, i).rec)
        },
{
    lemma_waits(run, after, i, j);
    lemma_takes(l, t);
    lemma_at_exit(l);
    if let Some(rec) = run_to(l.step, l.from, l.to) {
        if let Some(side) = l.side {
            lemma_held_over(rec, side);
        }
        lemma_outside(l.regs(rec), rec);
        lemma_redo(l.regs(rec), rec, point(run, after, i).rec);
    }
}

} // verus!
