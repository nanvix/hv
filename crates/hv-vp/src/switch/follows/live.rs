// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the CPU holds of a running VP, while the run's record has it from before the run (`super`).
//!
//! hv switches a VP's XSAVE area and some of its MSRs (`switch::SWITCHED_MSRS`) in software: the host
//! loads them before the run (`Host::enter`), and saves them after it (`Host::leave`). In between, the VP
//! changes them without an exit, so the CPU has them, and the run's record has the old ones. hv-spec's VP
//! has registers all the time. So the lemma compares it with the run's record with the CPU's in place of
//! the old ones (`live`). `on_cpu` is what the CPU holds at each point of the run.
//!
//! hv's handling of an exit neither reads the old ones nor writes them: it answers a call from the XMMs
//! that it reads from the CPU, and an access to IA32_XSS or XCR0, which exits, from the record, which
//! keeps those two current. A stage B VP's accesses to CR8 go to its APIC side. So each step's fact holds for
//! the records with the CPU's part, too (`lemma_live`), and hv-spec follows the run with it.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::reg;
use hv_spec::exit::{can_take, delivers, first, outranks};
use hv_spec::state::{Event, IrqSource};
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::exit::ExitInfo;
use hv_virt::exit::spec::apic_access;
use hv_virt::guest::Reg;

use super::spec::kept;
use crate::child::own::spec::effect as own_effect;
use crate::child::steps::{Phase, Point, Step, Steps, none_lost, planned};
use crate::child::{
    Accessed, Exited, HaltHeld, Halting, Handled, Late, Planned, PlannedB, Served, Windows,
    answers, concluded, pic_from, reflected_off, reflected_on, serves,
};
use crate::directory::events::spec::vector_of;
use crate::dispatch::ran::saved;
use crate::exits::cpuid::child_cpuid;
use crate::record::Record;
use crate::switch::cpuid::dynamic_agree;
use crate::switch::inject::lemma_record_agrees;
use crate::switch::stage_b::lemma_record_agrees_b;
use crate::switch::view::lemma_held;
use crate::vps::regs::proofs::lemma_loc;
use crate::vps::regs::spec::held;

verus! {

/// Record `rec` of a running VP, with what the CPU holds of the VP, as record `c` has it, in place of
/// what `rec` has from before the run: the XSAVE area, and the switched MSRs but IA32_XSS. Under SVM, the
/// VP's control block has the SYSCALL MSRs and IA32_KERNEL_GS_BASE during the run (`Guest::syscall`), but
/// hv-spec's registers are read from the record's (`vps::regs::spec::held`), so `c` stands for them, too.
/// And it does for a stage B VP's CR8: that's the class of the TPR in the VP's APIC side, which the record gets
/// only after the run (`dispatch::ran::saved`).
pub open spec fn live<B>(rec: Record<B>, c: Record<B>) -> Record<B> {
    let (m, x) = (c.msrs, rec.msrs);
    let cr8 = if rec.apic {
        c.cr8
    } else {
        rec.cr8
    };
    Record {
        xsave_perm: c.xsave_perm,
        msrs: [m[0], m[1], m[2], m[3], m[4], m[5], x[6]],
        cr8,
        ..rec
    }
}

/// Point `p` of a run, where the CPU holds `c` of the VP.
pub open spec fn live_point<B>(p: Point<B>, c: Record<B>) -> Point<B> {
    Point { rec: live(p.rec, c), ..p }
}

/// Exit `e`, at which the CPU held `c` of the VP.
pub open spec fn live_exit<B>(e: Exited<B>, c: Record<B>) -> Exited<B> {
    Exited { ran: live(e.ran, c), rec: live(e.rec, c), ..e }
}

/// Plan `l` of an entry, where the CPU holds `c` of the VP.
pub open spec fn live_plan<B>(l: Late<B>, c: Record<B>) -> Late<B> {
    Late {
        planned: PlannedB { rec: live(l.planned.rec, c), ..l.planned },
        planned_a: Planned { rec: live(l.planned_a.rec, c), ..l.planned_a },
        rec: live(l.rec, c),
        ..l
    }
}

/// Step `step` of a run, where the CPU holds `c` of the VP: with that in each record that it has.
pub open spec fn live_step<B>(step: Step<B>, c: Record<B>) -> Step<B> {
    match step {
        Step::Planned(l, w) => Step::Planned(live_plan(l, c), w),
        Step::Accessed(a) => Step::Accessed(Accessed { rec: live(a.rec, c), ..a }),
        Step::Halted(h, d) => Step::Halted(
            Halting { ran: live(h.ran, c), rec: live(h.rec, c), ..h },
            d,
        ),
        Step::Passed(e) => Step::Passed(live_exit(e, c)),
        Step::Forwarded(e, stop) => Step::Forwarded(live_exit(e, c), stop),
        Step::Shut(e) => Step::Shut(live_exit(e, c)),
        Step::Reflected(e) => Step::Reflected(live_exit(e, c)),
        Step::Served(x) => Step::Served(Served { exited: live_exit(x.exited, c), ..x }),
        _ => step,
    }
}

/// What the CPU holds of the VP at point `i` of its run, as a record of which only that counts (`live`):
/// at the start, what the run's first record has, since the host loaded it; after each of the VP's runs
/// to an exit, any, `after(i)`; and else what it held before, since nothing of hv's changes it.
pub open spec fn on_cpu<B: ControlBlock>(
    run: Steps<B>,
    after: spec_fn(nat) -> Record<B>,
    i: nat,
) -> Record<B>
    decreases i,
{
    if i == 0 {
        run.first().rec
    } else if run.steps[i - 1].0 is Ran {
        after(i)
    } else {
        on_cpu(run, after, (i - 1) as nat)
    }
}

/// A record has what it holds itself.
pub(in crate::switch) proof fn lemma_live_own<B>(rec: Record<B>)
    ensures
        live(rec, rec) == rec,
{
    assert(live(rec, rec).msrs@ =~= rec.msrs@);
    assert(live(rec, rec).msrs =~= rec.msrs);
}

/// What the CPU holds of the VP replaces what it held before.
pub(super) proof fn lemma_live_over<B>(rec: Record<B>, a: Record<B>, to: Record<B>, b: Record<B>)
    requires
        rec.apic == to.apic,
    ensures
        live(live(rec, a), live(to, b)) == live(rec, b),
{
    let (x, y) = (live(live(rec, a), live(to, b)), live(rec, b));
    assert(x.msrs@ =~= y.msrs@);
    assert(x.msrs =~= y.msrs);
}

/// Where the host saves what the CPU holds at the run's end (`Host::leave`, `dispatch::ran::saved`), and
/// IA32_XSS is still the record's, the run's last record with it is the one that the host saved.
pub proof fn lemma_live_shown<B: ControlBlock>(
    end: Record<B>,
    shown: Record<B>,
    left: Record<B>,
    lost: bool,
)
    requires
        saved(end, shown, left, lost),
        shown.msrs[6] == end.msrs[6],
    ensures
        live(end, shown) == shown,
{
    reveal(saved);
    assert(live(end, shown).msrs@ =~= shown.msrs@);
    assert(live(end, shown).msrs =~= shown.msrs);
}

/// The record that hv leaves at an exit (`spec::kept`) keeps what the CPU holds of the VP.
pub(super) proof fn lemma_live_kept<B: ControlBlock>(p: Point<B>, c: Record<B>)
    ensures
        kept(live_point(p, c)) == live(kept(p), c),
{
}

/// CPUID's results don't depend on what the CPU holds of the VP: they read CR4, XCR0, and IA32_XSS, which
/// the record has.
proof fn lemma_live_cpuid<B: ControlBlock>(rec: Record<B>, c: Record<B>, leaf: nat, subleaf: nat)
    ensures
        child_cpuid(live(rec, c), leaf, subleaf) == child_cpuid(rec, leaf, subleaf),
{
    let (a, b) = (live(rec, c), rec);
    lemma_loc(reg(name::CR4));
    lemma_loc(reg(name::XFEM));
    lemma_loc(reg(name::XSS));
    let e = Set::<Event>::empty();
    assert(a.view(e).regs == held(a, a.limits.features));
    assert(b.view(e).regs == held(b, b.limits.features));
    assert(dynamic_agree(a.view(e).regs, b.view(e).regs));
    assert(a.view(e).cpuid == b.view(e).cpuid);
}

/// What goes first at a VP in stage A holds where the CPU holds `c` of the VP: what blocks the VP's events is
/// in the record's control block.
proof fn lemma_live_first<B: ControlBlock>(
    rec: Record<B>,
    c: Record<B>,
    events: Set<Event>,
    e: Event,
)
    requires
        first(false, rec.view(events), e),
    ensures
        first(false, live(rec, c).view(events), e),
{
    let (a, b) = (live(rec, c).view(events), rec.view(events));
    lemma_loc(reg(name::INTERRUPT_STATE));
    lemma_loc(reg(name::RFLAGS));
    lemma_held(live(rec, c), events, reg(name::INTERRUPT_STATE));
    lemma_held(rec, events, reg(name::INTERRUPT_STATE));
    lemma_held(live(rec, c), events, reg(name::RFLAGS));
    lemma_held(rec, events, reg(name::RFLAGS));
    assert forall|f: Event| #[trigger]
        a.events.contains(f) && can_take(a.regs, a.activity, f) && delivers(
            false,
            a,
            f,
        ) implies !outranks(f, e) by {
        reveal(can_take);
        assert(b.events.contains(f) && can_take(b.regs, b.activity, f) && delivers(false, b, f));
    }
}

/// A plan's facts hold where the CPU holds `c` of the VP: what blocks the VP's events is in the
/// record's control block.
proof fn lemma_live_plan<B: ControlBlock>(
    l: Late<B>,
    rec: Record<B>,
    inject: Option<Injection>,
    pic: bool,
    c: Record<B>,
)
    requires
        l.of(rec, inject, pic),
    ensures
        live_plan(l, c).of(live(rec, c), inject, pic),
        rec.apic ==> live_plan(l, c).ok(),
{
    reveal(Late::of);
    reveal(Late::ok);
    reveal(Late::ok_a);
    if rec.apic {
        let p = l.planned;
        lemma_record_agrees_b(live(p.rec, c), p.before, p.pic);
        reveal(PlannedB::moved);
    } else {
        let a = l.planned_a;
        lemma_record_agrees(live(a.rec, c), a.words.events);
        if let Some((found, _)) = a.taken {
            if a.redo is None && a.inject is Some {
                let e = Event { source: IrqSource::Vmm, vector: vector_of(a.inject->Some_0) };
                lemma_live_first(a.rec, c, found.value().events, e);
            }
        }
    }
}

/// `lemma_live` for a plan. Its windows read only the record's delivery to redo and a stage A VP's CR8.
proof fn lemma_live_planned<B: ControlBlock>(
    l: Late<B>,
    w: Windows,
    from: Point<B>,
    to: Point<B>,
    c: Record<B>,
)
    requires
        planned(l, w, from, to),
    ensures
        planned(live_plan(l, c), w, live_point(from, c), live_point(to, c)),
{
    if let Phase::Planned { plan, carried, .. } = to.phase {
        lemma_live_plan(l, from.rec, plan.inject, carried is Some, c);
        reveal(pic_from);
    }
}

/// An exit that hv answers is answered so where the CPU holds `c` of the VP.
proof fn lemma_live_answered<B: ControlBlock>(x: Served<B>, c: Record<B>)
    requires
        x.exited.answered(x.calls, x.read),
    ensures
        live_exit(x.exited, c).answered(x.calls, x.read),
{
    reveal(Exited::answered);
    let e = x.exited;
    assert(live_exit(e, c).at() == live(e.at(), c));
    if e.info.exit is Cpuid {
        let g = e.ran.block.guest();
        lemma_live_cpuid(
            e.ran,
            c,
            g.reg(Reg::Gpr(0)) as u32 as nat,
            g.reg(Reg::Gpr(1)) as u32 as nat,
        );
    }
}

/// An exit that `child::own` handles is handled so where the CPU holds `c` of the VP: of what hv switches in
/// software, that reads and writes only IA32_XSS and XCR0, which the record has.
proof fn lemma_live_own_effect<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    info: ExitInfo,
    h: Handled,
    c: Record<B>,
)
    requires
        own_effect(before, after, info, h),
    ensures
        own_effect(live(before, c), live(after, c), info, h),
{
    reveal(own_effect);
    let (a, b) = (live(before, c), live(after, c));
    assert(after.msrs@ == before.msrs@.update(6, 0) ==> b.msrs@ =~= a.msrs@.update(6, 0));
}

/// An exit that hv handles as its handler does (`child::serves`) is handled so where the CPU holds `c` of
/// the VP.
proof fn lemma_live_handled<B: ControlBlock>(
    x: Served<B>,
    before: Record<B>,
    after: Record<B>,
    h: Handled,
    c: Record<B>,
)
    requires
        serves(before, after, x.exited.info, x.calls, x.read, x.syscfg, h),
        before.apic ==> apic_access(x.exited.info.exit) is None,
    ensures
        serves(live(before, c), live(after, c), x.exited.info, x.calls, x.read, x.syscfg, h),
{
    reveal(serves);
    let info = x.exited.info;
    if info.exit is Cpuid {
        let g = before.block.guest();
        lemma_live_cpuid(
            before,
            c,
            g.reg(Reg::Gpr(0)) as u32 as nat,
            g.reg(Reg::Gpr(1)) as u32 as nat,
        );
    }
    if own_effect(before, after, info, h) {
        lemma_live_own_effect(before, after, info, h, c);
    }
}

/// An exit that hv handled itself is handled so where the CPU holds `c` of the VP.
proof fn lemma_live_effected<B: ControlBlock>(x: Served<B>, c: Record<B>)
    requires
        x.exited.effected(x.calls, x.read, x.syscfg),
        x.exited.ran.apic ==> apic_access(x.exited.info.exit) is None,
    ensures
        live_exit(x.exited, c).effected(x.calls, x.read, x.syscfg),
{
    reveal(Exited::effected);
    let e = x.exited;
    let (mid, h) = choose|mid: Record<B>, h: Handled| #[trigger]
        serves(e.ran, mid, e.info, x.calls, x.read, x.syscfg, h) && !(h is Vmm) && concluded(
            mid,
            Record { redo_pic: mid.redo_pic, ..e.rec },
            e.info,
            e.held,
            h,
        );
    let m = live(mid, c);
    lemma_live_handled(x, e.ran, mid, h, c);
    assert(concluded(m, Record { redo_pic: m.redo_pic, ..live(e.rec, c) }, e.info, e.held, h)) by {
        reveal(concluded);
    }
}

/// An exit that hv serves itself is served so where the CPU holds `c` of the VP.
proof fn lemma_live_served<B: ControlBlock>(x: Served<B>, c: Record<B>)
    requires
        x.ok(),
        x.exited.ran.apic ==> apic_access(x.exited.info.exit) is None,
    ensures
        (Served { exited: live_exit(x.exited, c), ..x }).ok(),
{
    let e = x.exited;
    if answers(e.info.exit) {
        lemma_live_answered(x, c);
    }
    if e.info.exit is Exception {
        reveal(reflected_on);
        reveal(Exited::injected);
    } else {
        lemma_live_effected(x, c);
    }
    reveal(Exited::served);
}

/// `lemma_live` for an exit that hv serves itself.
proof fn lemma_live_serves<B: ControlBlock>(
    x: Served<B>,
    from: Point<B>,
    to: Point<B>,
    c: Record<B>,
)
    requires
        (Step::Served(x)).ok(from, to),
    ensures
        live_step(Step::Served(x), c).ok(live_point(from, c), live_point(to, c)),
{
    lemma_live_served(x, c);
    assert(none_lost(live_point(from, c), live(x.exited.rec, c)));
}

/// `lemma_live` for the other steps that end an exit's handling.
proof fn lemma_live_exit<B: ControlBlock>(step: Step<B>, from: Point<B>, to: Point<B>, c: Record<B>)
    requires
        step.ok(from, to),
        step is Passed || step is Forwarded || step is Shut || step is Reflected,
    ensures
        live_step(step, c).ok(live_point(from, c), live_point(to, c)),
{
    reveal(Exited::ok);
    reveal(Exited::halted);
    reveal(Exited::shut);
    reveal(Exited::reflected);
    reveal(reflected_off);
}

/// A step's fact holds where the CPU holds `c` of the VP, before the step and after it: neither hv's
/// plans nor its handling of an exit read or write what the record has old.
pub(super) proof fn lemma_live<B: ControlBlock>(
    step: Step<B>,
    from: Point<B>,
    to: Point<B>,
    c: Record<B>,
)
    requires
        step.ok(from, to),
    ensures
        live_step(step, c).ok(live_point(from, c), live_point(to, c)),
{
    match step {
        Step::Planned(l, w) => lemma_live_planned(l, w, from, to, c),
        Step::Served(x) => lemma_live_serves(x, from, to, c),
        Step::Passed(_) | Step::Forwarded(..) | Step::Shut(_) | Step::Reflected(_) => {
            lemma_live_exit(step, from, to, c);
        },
        Step::Halted(_, d) => {
            reveal(HaltHeld::ok);
        },
        Step::Finished(_) => {
            reveal(concluded);
        },
        _ => {},
    }
}

} // verus!
