// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's model (`Record::view_b`) holds the VP's APIC side as hv-spec reads it: its APIC
//! is the side's vLAPIC (`abi::apic::apic_of`), and its IA32_APIC_BASE, its IA32_TSC_DEADLINE, and
//! its timer's count and clock are the side's (`lemma_apic_of_b`), for a side whose vLAPIC is well
//! formed, as the plan's contract states it (`lemma_vlapic_regs_wf`). The steps of a stage B VP's
//! holds start from a VP that the model holds, whatever its run state and window request
//! (`models`), and a step that writes the side leaves one that the model holds as far as the vLAPIC
//! goes (`models_apic`).

use vstd::prelude::*;

use hv_spec::abi::apic::{apic_of, base, clock_rate, count, deadline, vlapic_events, vlapic_names};
use hv_spec::state::Vp;
use hv_virt::block::ControlBlock;

use crate::apic::history::LocalView;
use crate::apic::plan::spec::{tied_view, vlapic_regs_wf};
use crate::apic::regs::fold::lemma_side_regs;
use crate::apic::state::model::{lemma_apic_of, lemma_holds_reads, vlapic_wf};
use crate::record::Record;

verus! {

/// VP `x` is the stage B VP of record `rec`, with APIC side `l` and the PIC's vector `pic` in its
/// run page, as hv-spec's model has it (`Record::view_b`), whatever its run state and its request
/// for the interrupt window. `view_b` is the VP as it's parked (`Record::view`): idle, with no
/// window request, which every return to the root clears. From DispatchVp on, the model's VP runs
/// on the CPU (hv-spec's `hypercall::vp::enter`), with the request that its run page made
/// (`take_inputs`), so `models` leaves both out: the steps of the VP's holds start from the VP
/// idle, at a dispatch's expiry, or running, before an entry and at an exit.
pub open spec fn models<B: ControlBlock>(
    x: Vp,
    rec: Record<B>,
    l: LocalView,
    pic: Option<u8>,
) -> bool {
    x == (Vp { run: x.run, window: x.window, ..rec.view_b(l, pic) })
}

/// VP `y` is the stage B VP of record `rec`, with APIC side `l` and the PIC's vector `pic` in its
/// run page, as hv-spec's model has it (`Record::view_b`), as far as its vLAPIC goes: its registers
/// of the vLAPIC's names (`abi::apic::vlapic_names`), its pending events and its activity are the
/// model's. A step that writes the side, such as an injection's take or a vLAPIC access, leaves the
/// VP's other registers as the step has them (hv-spec's `exit::injected`, or an access's
/// completion), which the run's refinement relates to the record (T7, #2231; for a run that ends
/// before its entry, `super::early::lemma_late_b`).
pub open spec fn models_apic<B: ControlBlock>(
    y: Vp,
    rec: Record<B>,
    l: LocalView,
    pic: Option<u8>,
) -> bool {
    let m = rec.view_b(l, pic);
    &&& y.regs.restrict(vlapic_names()) == m.regs.restrict(vlapic_names())
    &&& y.events == m.events
    &&& y.activity == m.activity
}

/// The plan's contract states that a side's vLAPIC is well formed with
/// `apic::plan::spec::vlapic_regs_wf`, a copy of `vlapic_wf`'s body whose doc says why. The two
/// say the same of every side, so a change to one that the other doesn't follow fails here.
pub proof fn lemma_vlapic_regs_wf(l: LocalView)
    ensures
        vlapic_regs_wf(l) == vlapic_wf(l.apic),
{
}

/// The model of a stage B VP whose APIC side `l` is tied, with a vLAPIC as hv-vlapic's always is
/// (`vlapic_wf`), has `l`'s vLAPIC as its APIC, whatever the PIC's vector `pic`: hv-spec reads it
/// from the side's registers and from its events, which give the IRR (`lemma_apic_of`). Its
/// IA32_APIC_BASE, IA32_TSC_DEADLINE, timer's count and its clock's rate are `l`'s too
/// (`abi::apic::base`, `deadline`, `count`, `clock_rate`).
pub proof fn lemma_apic_of_b<B: ControlBlock>(rec: Record<B>, l: LocalView, pic: Option<u8>)
    requires
        tied_view(l),
        vlapic_wf(l.apic),
    ensures
        apic_of(rec.view_b(l, pic)) == l.apic,
        base(rec.view_b(l, pic).regs) == l.base,
        deadline(rec.view_b(l, pic).regs) == l.deadline,
        count(rec.view_b(l, pic).regs) == l.count,
        clock_rate(rec.view_b(l, pic).regs) == l.rate as nat,
{
    let v = rec.view_b(l, pic);
    lemma_side_regs(rec.view(v.events).regs, l);
    lemma_holds_reads(v.regs, l);
    assert(vlapic_events(v.events) =~= vlapic_events(l.events));
    lemma_apic_of(v, l);
}

} // verus!
