// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-spec's steps for the exits that hv forwards, passes over, or shuts the VP down at (`super`).

use vstd::prelude::*;

use hv_spec::exit::{ApicResult, Exit, ExitInfo as Report, handled, to_root};
use hv_spec::prim::{CpuId, ROOT, VpRef};
use hv_spec::state::{State, Vp};
use hv_spec::system::{Step as SpecStep, next};
use hv_virt::block::ControlBlock;
use hv_virt::exit::spec::model_exit;
use hv_virt::exit::{Disposition, Exit as HvExit};

use super::planned::lemma_sound;
use super::spec::{Leg, at, holds, runs_child, sound};
use super::told::lemma_forwarded_grounds;
use crate::child::steps::{Point, Step, exited};
use crate::child::{Exited, Stop, forwarded};
use crate::record::Record;
use crate::switch::exited::{lemma_exited_a, lemma_hlt_a};
use crate::switch::forwarded::{self, grounds, is_exit};
use crate::switch::reflected::{lemma_reflected_a, uncut};
use crate::switch::shut::lemma_shut_a;
use crate::switch::unplanned::lemma_unplanned_a;
use crate::vps::regs::spec::held;

verus! {

/// Point `to`, out of an entry, holds the VP that CPU `cpu` runs in `t` as its record does.
pub(super) proof fn lemma_out<B: ControlBlock>(t: State, cpu: CpuId, v: VpRef, to: Point<B>)
    requires
        runs_child(t, cpu, v, to.rec.apic),
        holds(t, v, to.rec),
        to.phase is Out,
    ensures
        at(t, cpu, v, to),
{
    reveal(at);
}

/// At exit `e`'s point, hv-spec holds a stage A VP as the record that the exit left (`ran`) does, but
/// for its registers, and the VP can run to the registers that any record `rec` holds (`Leg::ran`).
pub(super) proof fn lemma_at_exit<B: ControlBlock>(leg: Leg<B>, e: Exited<B>, rec: Record<B>)
    requires
        leg.starts(),
        leg.given(),
        !leg.from.rec.apic,
        exited(e, leg.from, leg.to),
    ensures
        leg.runs(rec),
        ({
            let b = leg.ran(rec);
            let vp = b.vp(leg.v);
            &&& runs_child(b, leg.cpu, leg.v, false)
            &&& vp == Vp {
                run: vp.run,
                window: vp.window,
                regs: held(rec, rec.limits.features),
                ..e.ran.view(vp.events)
            }
            &&& vp.events == leg.s.vp(leg.v).events
            &&& b.platform == leg.s.platform
        }),
        !e.ran.apic,
        leg.side is None,
{
    reveal(at);
    reveal(Leg::given);
    reveal(Leg::runs);
    let step = SpecStep::Run { cpu: leg.cpu, regs: held(rec, rec.limits.features) };
    assert(next(leg.s, leg.ran(rec), step));
    lemma_sound(leg.s, leg.ran(rec), step);
}

/// hv-spec's triple fault leads to the root (`exit::to_root`), and its `Exit::Local`, which an
/// exception that hv reflects is, to `exit::handled`.
pub(super) proof fn lemma_exits<B: ControlBlock>(
    leg: Leg<B>,
    b: State,
    t: State,
    x: Exit,
    m: Report,
)
    requires
        b.cpus.contains_key(leg.cpu),
        b.running(leg.cpu) == leg.v,
        leg.v.partition != ROOT,
        x is TripleFault || x is Local,
    ensures
        leg.exits(b, t, x, m) == (t == if x is Local {
            handled(b, leg.v, x, m)
        } else {
            to_root(b, leg.cpu, x, m)
        }),
{
    reveal(Leg::exits);
}

/// An exit after which the VP just runs on: the VP ran to the registers that the record holds then.
pub(super) proof fn lemma_passed<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        !leg.from.rec.apic,
        leg.step is Passed,
    ensures
        leg.goes(),
{
    reveal(Leg::takes);
    reveal(Exited::ok);
    let e = leg.step->Passed_0;
    lemma_at_exit(leg, e, e.rec);
    lemma_out(leg.ran(e.rec), leg.cpu, leg.v, leg.to);
    assert(leg.takes(leg.ran(e.rec)));
}

/// hv-spec's exit of hv's, where hv forwards it as it is, is none that hv-spec's `exit::to_root`
/// completes or shuts the VP down for.
pub(super) proof fn lemma_forwards(e: HvExit, apic: bool, x: Exit)
    requires
        is_exit(apic, e, x),
        forwarded(Disposition::ToRoot, e),
    ensures
        !(x is Hlt || x is TripleFault),
{
}

/// hv-spec's exit of a stage A VP's HLT is `Exit::Hlt`: `Exit::StageBHlt` is a stage B VP's.
proof fn lemma_hlt_exit<B: ControlBlock>(
    leg: Leg<B>,
    b: State,
    t: State,
    e: HvExit,
    x: Exit,
    m: Report,
)
    requires
        runs_child(b, leg.cpu, leg.v, false),
        e is Hlt,
        is_exit(false, e, x),
        leg.exits(b, t, x, m),
    ensures
        x == Exit::Hlt,
{
    reveal(Leg::exits);
}

/// hv-spec's `Exit::Hlt` is one of its exits of a stage A VP's HLT.
proof fn lemma_is_hlt(e: HvExit)
    requires
        e is Hlt,
    ensures
        is_exit(false, e, Exit::Hlt),
{
    assert(model_exit(
        e,
        arbitrary(),
        false,
        true,
        false,
        false,
        Seq::empty(),
        false,
        None,
        ApicResult::Fault,
        0,
        arbitrary(),
    ) == Some(Exit::Hlt));
}

/// A stage A VP's HLT leads hv-spec from the state where the VP ran to it to the root, which leaves the
/// VP as the record that the run returns (`exited::lemma_hlt_a`).
proof fn lemma_hlt_end<B: ControlBlock>(leg: Leg<B>, e: Exited<B>, stop: Stop)
    requires
        leg.starts(),
        leg.given(),
        !leg.from.rec.apic,
        leg.step == Step::Forwarded(e, stop),
        e.info.exit is Hlt,
    ensures
        ({
            let (b, m) = (leg.ran(e.at()), e.report());
            let end = to_root(b, leg.cpu, Exit::Hlt, m);
            &&& leg.runs(e.at())
            &&& runs_child(b, leg.cpu, leg.v, false)
            &&& leg.exits(b, end, Exit::Hlt, m)
            &&& leg.leads(end)
        }),
{
    let (b, m, cpu) = (leg.ran(e.at()), e.report(), leg.cpu);
    let vp = b.vp(leg.v);
    lemma_at_exit(leg, e, e.at());
    assert(vp == Vp { run: vp.run, window: vp.window, ..e.at().view(vp.events) });
    lemma_hlt_a(b, cpu, e);
    assert(leg.exits(b, to_root(b, cpu, Exit::Hlt, m), Exit::Hlt, m)) by {
        reveal(Leg::exits);
    }
}

/// A stage A VP's HLT, which hv completes before it forwards it: the VP's `Run`, and hv-spec's
/// `Exit::Hlt` to the root (`lemma_hlt_end`), and no other exit.
proof fn lemma_hlt<B: ControlBlock>(leg: Leg<B>, e: Exited<B>, stop: Stop)
    requires
        leg.starts(),
        leg.given(),
        !leg.from.rec.apic,
        leg.step == Step::Forwarded(e, stop),
        e.info.exit is Hlt,
    ensures
        leg.goes(),
{
    let (b, m, cpu) = (leg.ran(e.at()), e.report(), leg.cpu);
    let end = to_root(b, cpu, Exit::Hlt, m);
    lemma_hlt_end(leg, e, stop);
    lemma_is_hlt(e.info.exit);
    assert(leg.takes(end)) by {
        reveal(Leg::takes);
    }
    assert forall|t: State| #[trigger] leg.takes(t) implies t == end by {
        reveal(Leg::takes);
        let x = choose|x: Exit| #[trigger]
            leg.exits(b, t, x, m) && is_exit(false, e.info.exit, x) && t == to_root(b, cpu, x, m);
        lemma_hlt_exit(leg, b, t, e.info.exit, x, m);
    }
}

/// hv-spec has a step for an exit that hv forwards, in both stages, once the VP ran to it, if its state
/// has the grounds for it (`switch::forwarded::lemma_forwarded`).
pub(super) proof fn lemma_sends<B: ControlBlock>(leg: Leg<B>, e: Exited<B>, stop: Stop)
    requires
        leg.step == Step::Forwarded(e, stop),
        leg.step.ok(leg.from, leg.to),
        !(e.info.exit is Hlt),
        leg.runs(e.at()),
        runs_child(leg.ran(e.at()), leg.cpu, leg.v, leg.from.rec.apic),
        grounds(leg.ran(e.at()), leg.cpu, e.info.exit),
    ensures
        exists|t: State| #[trigger] leg.takes(t),
{
    let (b, m) = (leg.ran(e.at()), e.report());
    assert(!b.partitions[ROOT].apic) by {
        reveal(sound);
    }
    let x = forwarded::lemma_forwarded(b, leg.cpu, e.info.exit, m);
    let t = to_root(b, leg.cpu, x, m);
    assert(leg.exits(b, t, x, m)) by {
        reveal(Leg::exits);
    }
    assert(is_exit(leg.from.rec.apic, e.info.exit, x));
    assert(leg.takes(t)) by {
        reveal(Leg::takes);
    }
}

/// Any other exit that hv forwards: the VP's `Run`, and hv-spec's exit of hv's to the root
/// (`exited::lemma_exited_a`), or hv's own return for an entry that the backend held back.
proof fn lemma_onward<B: ControlBlock>(leg: Leg<B>, e: Exited<B>, stop: Stop)
    requires
        leg.starts(),
        leg.given(),
        !leg.from.rec.apic,
        leg.step == Step::Forwarded(e, stop),
        !(e.info.exit is Hlt),
    ensures
        leg.goes(),
{
    let (b, m, cpu) = (leg.ran(e.rec), e.report(), leg.cpu);
    lemma_at_exit(leg, e, e.rec);
    assert(e.at() == e.rec) by {
        reveal(Exited::ok);
    }
    lemma_forwarded_grounds(leg, e, stop);
    lemma_sends(leg, e, stop);
    assert forall|t: State| #[trigger] leg.takes(t) implies leg.leads(t) by {
        reveal(Leg::takes);
        let x = choose|x: Exit| #[trigger]
            leg.exits(b, t, x, m) && is_exit(false, e.info.exit, x) && t == to_root(b, cpu, x, m);
        lemma_forwards(e.info.exit, false, x);
        let vp = b.vp(leg.v);
        assert(vp == Vp { run: vp.run, window: vp.window, ..e.rec.view(vp.events) }) by {
            reveal(Exited::ok);
        }
        if x is Yield {
            lemma_unplanned_a(b, cpu, e.rec, m);
        } else {
            lemma_exited_a(b, cpu, e, x);
        }
    }
}

/// An exit that hv forwards (`lemma_hlt`, `lemma_onward`).
pub(super) proof fn lemma_forwarded<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        !leg.from.rec.apic,
        leg.step is Forwarded,
    ensures
        leg.goes(),
{
    let (e, stop) = (leg.step->Forwarded_0, leg.step->Forwarded_1);
    if e.info.exit is Hlt {
        lemma_hlt(leg, e, stop);
    } else {
        lemma_onward(leg, e, stop);
    }
}

/// An exit that shuts the VP down: the VP's `Run`, and hv-spec's triple fault
/// (`shut::lemma_shut_a`).
pub(super) proof fn lemma_shut<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        !leg.from.rec.apic,
        leg.step is Shut,
    ensures
        leg.goes(),
{
    let e = leg.step->Shut_0;
    let (b, x, m) = (leg.ran(e.rec), Exit::TripleFault, e.report());
    let vp = b.vp(leg.v);
    lemma_at_exit(leg, e, e.rec);
    assert(vp == Vp {
        run: vp.run,
        window: vp.window,
        activity: vp.activity,
        ..e.rec.view(vp.events)
    }) by {
        reveal(Exited::shut);
    }
    lemma_shut_a(b, leg.cpu, e);
    assert forall|t: State| #[trigger] leg.takes(t) == (t == to_root(b, leg.cpu, x, m)) by {
        reveal(Leg::takes);
        lemma_exits(leg, b, t, x, m);
    }
    assert(leg.takes(to_root(b, leg.cpu, x, m)));
}

/// An exception that hv reflects and that shuts the VP down: the VP's `Run`, the exception's
/// `exit::handled`, and hv-spec's triple fault (`reflected::lemma_reflected_a`).
pub(super) proof fn lemma_reflected<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        !leg.from.rec.apic,
        leg.step is Reflected,
    ensures
        leg.goes(),
{
    let e = leg.step->Reflected_0;
    let (b, m) = (leg.ran(e.ran), e.report());
    let u = handled(b, leg.v, Exit::Local, m);
    let end = to_root(u, leg.cpu, Exit::TripleFault, uncut(m));
    lemma_at_exit(leg, e, e.ran);
    lemma_reflected_a(b, leg.cpu, e, m);
    assert forall|t: State| #[trigger] leg.takes(t) == (t == end) by {
        reveal(Leg::takes);
        lemma_exits(leg, b, u, Exit::Local, m);
        lemma_exits(leg, u, t, Exit::TripleFault, uncut(m));
    }
    assert(leg.takes(end));
}

} // verus!
