// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's run that returns the CPU to the root after an exit that hv forwards
//! (`child::forwarded`) is hv-spec's `exit::to_root` (T7). hv-spec saves the delivery that the
//! exit cut short as the VP's pending interruption (`exit::saved`), and hv's record holds it as its
//! delivery to redo (`child::keep`), where the backend reports the exit as hv-spec's report of it
//! (`reports`, which `Processor::enter` ensures). The run changes no other register
//! (`child::Exited`), and hv-spec lets a running VP's registers be any (`env::run`), so the VP may
//! run to the exit with the record's registers, which `exit::saved` then keeps
//! (`lemma_held_saved`). So the record holds the VP as the model's `to_root` leaves it: its view in
//! stage A (`lemma_exited_a`), and in stage B its model with the APIC side and the run page's PIC
//! vector that the run leaves (`lemma_exited_b`), after the `Untake` steps of the deliveries that
//! the exit's handling displaced (`stage_b::untake`), which write the vLAPIC's ISR and the VP's
//! events, and no other register. The one exception is a stage B VP's access to its xAPIC page that
//! hv takes back (`child::page`): hv completes the MOV, or has the VP make it again. If the run then
//! returns, for a receiver that the access woke, an EOI that the vLAPIC broadcast, or the limit of
//! handled exits, it states no `Exited`.
//!
//! A stage A VP's HLT goes to the root too, once hv completed it, which `exit::saved` does as well
//! (`lemma_hlt_a`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::apic::vlapic_names;
use hv_spec::abi::{past_vmcall, reg};
use hv_spec::exit::{Exit, ExitInfo as Report, cut_short, exit, saved, to_root};
use hv_spec::prim::{CpuId, ROOT, Regs};
use hv_spec::state::{RunState, State, Vp};
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::exit::ExitInfo;

use crate::apic::history::LocalView;
use crate::child::{Exited, spec_keep};
use crate::record::Record;
use crate::record::spec::child_guest;
use crate::switch::handled::lemma_redo;
use crate::switch::stage_b::hlt::lemma_completed_held;
use crate::switch::stage_b::side::models;
use crate::vps::regs::proofs::{lemma_loc, lemma_origin_pic};
use crate::vps::regs::spec::{held, interruption, names};

verus! {

/// The backend reports exit `info` of a child's VP as hv-spec's report `m` of it: the delivery
/// that the exit cut short, as hv-spec decodes it from the IDT-vectoring information
/// (`exit::cut_short`), is the one that hv delivers again (`vps::regs::spec::interruption`), and
/// the instruction's length is the one that hv completes. It's hv-virt's `ExitInfo::reports`,
/// which `Processor::enter` ensures of the report that the backend leaves in the control block
/// (`ControlBlock::exit_report`), and the run states it of that report (`child::Exited::report`).
pub open spec fn reports(info: ExitInfo, m: Report) -> bool {
    &&& cut_short(m) == interruption(info.interrupted) as int
    &&& m.instruction_length == info.insn_len as nat
}

/// Registers `regs` hold the delivery that exit `m` cut short as their pending interruption, if it
/// cut one short, and a PIC origin of 0 or 1.
pub open spec fn cut_held(regs: Regs, m: Report) -> bool {
    let (pending, origin) = (
        reg(name::PENDING_INTERRUPTION),
        reg(name::PENDING_INTERRUPTION_ORIGIN),
    );
    &&& regs.contains_key(pending)
    &&& regs.contains_key(origin)
    &&& cut_short(m) != 0 ==> regs[pending] == cut_short(m)
    &&& regs[origin] == 0 || regs[origin] == 1
}

/// hv-spec's `exit::saved` keeps registers `regs` that hold the delivery that exit `m` cut short
/// (`cut_held`), but past the instruction for a HLT, which hv completes (`abi::past_vmcall`).
pub proof fn lemma_saved_same(x: Exit, regs: Regs, m: Report)
    requires
        cut_held(regs, m),
    ensures
        saved(x, regs, m) == if x is Hlt {
            past_vmcall(regs, m.instruction_length)
        } else {
            regs
        },
{
    reveal(saved);
    lemma_redo(regs, m);
}

/// The registers that record `rec` holds (`vps::regs::spec::held`), whose delivery to redo is the
/// one that exit `info` cut short, or else the held one, `kept` (`child::spec_keep`), hold the
/// delivery that the exit cut short (`cut_held`), where the backend reports the exit as `m`.
pub proof fn lemma_held_saved<B: ControlBlock>(
    rec: Record<B>,
    info: ExitInfo,
    kept: Option<Injection>,
    m: Report,
)
    requires
        rec.redo == spec_keep(info.interrupted, kept),
        reports(info, m),
    ensures
        cut_held(held(rec, rec.limits.features), m),
{
    broadcast use vstd::set_lib::range_set_properties;

    let pending = name::PENDING_INTERRUPTION.0 as nat;
    lemma_loc(pending);
    lemma_origin_pic(rec);
    assert(names().contains(pending));
    if cut_short(m) != 0 {
        assert(info.interrupted is Some);
        assert(rec.redo == info.interrupted);
    }
}

/// A stage A VP's run that returns the CPU to the root after an exit that hv forwards, as `exited`
/// says (`child::Exited::ok`), from a state `s` whose VP on CPU `cpu` the model holds as the
/// record's view, whatever its run state and window request, is hv-spec's `exit::to_root` for any
/// exit `x` but a HLT, a yield and a triple fault, which the backend reports as `exited.report()`:
/// it leaves the VP as the record's view.
pub proof fn lemma_exited_a<B: ControlBlock>(s: State, cpu: CpuId, exited: Exited<B>, x: Exit)
    requires
        exited.ok(),
        reports(exited.info, exited.report()),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        ({
            let vp = s.vp(s.running(cpu));
            vp == Vp { run: vp.run, window: vp.window, ..exited.rec.view(vp.events) }
        }),
        !(x is Hlt || x is Yield || x is TripleFault),
    ensures
        ({
            let v = s.running(cpu);
            to_root(s, cpu, x, exited.report()).vp(v) == exited.rec.view(s.vp(v).events)
        }),
{
    let (v, m) = (s.running(cpu), exited.report());
    reveal(Exited::ok);
    lemma_held_saved(exited.rec, exited.info, exited.held, m);
    lemma_saved_same(x, s.vp(v).regs, m);
    let u = to_root(s, cpu, x, m);
    assert(u.vp(v) == Vp { run: RunState::Idle, window: false, ..s.vp(v) });
}

/// A stage A VP's run that returns the CPU to the root after the VP's HLT, as `exited` says
/// (`child::Exited::halted`), from a state `s` whose VP on CPU `cpu` the model holds as the view of
/// the record that hv completed the HLT from (`child::Exited::at`), whatever its run state and window
/// request, is hv-spec's `Exit::Hlt`, which the backend reports as `exited.report()`: it leaves the
/// VP as the view of the record that the run returns. hv completes the HLT as `exit::saved` does
/// (`stage_b::hlt::lemma_completed_held`), from a guest whose IA32_DEBUGCTL is 0, as a child's always
/// is (`record::spec::child_guest`).
pub proof fn lemma_hlt_a<B: ControlBlock>(s: State, cpu: CpuId, exited: Exited<B>)
    requires
        exited.info.exit is Hlt,
        exited.halted(),
        child_guest(exited.ran),
        reports(exited.info, exited.report()),
        exited.info.exit.described(exited.report()),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        !s.partitions[s.running(cpu).partition].apic,
        ({
            let vp = s.vp(s.running(cpu));
            vp == Vp { run: vp.run, window: vp.window, ..exited.at().view(vp.events) }
        }),
    ensures
        ({
            let (v, m) = (s.running(cpu), exited.report());
            let t = to_root(s, cpu, Exit::Hlt, m);
            &&& exit(s, t, cpu, Exit::Hlt, m)
            &&& t.vp(v) == exited.rec.view(s.vp(v).events)
        }),
{
    let (v, m, at) = (s.running(cpu), exited.report(), exited.at());
    reveal(Exited::halted);
    lemma_held_saved(at, exited.info, exited.held, m);
    lemma_saved_same(Exit::Hlt, s.vp(v).regs, m);
    lemma_completed_held(at, exited.rec, exited.info.insn_len);
    let t = to_root(s, cpu, Exit::Hlt, m);
    assert(t.vp(v) == Vp {
        run: RunState::Idle,
        window: false,
        regs: saved(Exit::Hlt, s.vp(v).regs, m),
        ..s.vp(v)
    });
}

/// A stage B VP's run that returns the CPU to the root after an exit that hv forwards, as `exited`
/// says (`child::Exited::ok`), from a state `s` whose VP on CPU `cpu` the model holds with APIC
/// side `l` and the PIC's vector `pic` in its run page (`stage_b::side::models`), is hv-spec's
/// `exit::to_root` for any exit `x` but a HLT, a yield and a triple fault, which the backend
/// reports as `exited.report()`: it leaves the VP as the record's model with that side and vector
/// (`Record::view_b`). The pending interruption and its PIC origin, which `exit::saved` writes,
/// are none of the vLAPIC's names, so they're the record's.
pub proof fn lemma_exited_b<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    exited: Exited<B>,
    l: LocalView,
    pic: Option<u8>,
    x: Exit,
)
    requires
        exited.ok(),
        reports(exited.info, exited.report()),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        models(s.vp(s.running(cpu)), exited.rec, l, pic),
        !(x is Hlt || x is Yield || x is TripleFault),
    ensures
        to_root(s, cpu, x, exited.report()).vp(s.running(cpu)) == exited.rec.view_b(l, pic),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (v, m) = (s.running(cpu), exited.report());
    let (pending, origin) = (
        reg(name::PENDING_INTERRUPTION),
        reg(name::PENDING_INTERRUPTION_ORIGIN),
    );
    reveal(Exited::ok);
    lemma_held_saved(exited.rec, exited.info, exited.held, m);
    assert(!vlapic_names().contains(pending));
    assert(!vlapic_names().contains(origin));
    let regs = s.vp(v).regs;
    assert(regs.contains_key(pending) && regs.contains_key(origin));
    lemma_saved_same(x, regs, m);
    let u = to_root(s, cpu, x, m);
    assert(u.vp(v) == Vp { run: RunState::Idle, window: false, ..s.vp(v) });
}

} // verus!
