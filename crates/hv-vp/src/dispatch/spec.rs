// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What DispatchVp's checks of a VP's state decide (`super::invalid`).

use vstd::prelude::*;

use hv_abi_verus::hypercall::{Status, status as codes};
use hv_abi_verus::register::register_name as name;
use hv_spec::abi::registers::Table;
use hv_spec::prim::Regs;
use hv_spec::state::Vp;
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::guest::Reg;
use hv_virt::processor::Processor;
use vstd::tokens::InstanceId;

use super::latch::spec::latched_as;
use super::{Refusal, Seen, spec_pae_paging};
use crate::child::{both_pending, exception_of, spec_delivery_ok};
use crate::directory::events::spec::{gave, vector_of};
use crate::directory::slot::Observed;
use crate::exits::{MsrRules, msr_values_ok};
use crate::inputs::{Inputs, dirty_of, spec_event_ok, took};
use crate::record::Record;
use crate::vps::policy::value_valid;
use crate::vps::regs::spec::kept;

verus! {

/// The switched MSRs of record `rec` hold values that the CPUs with rules `rules` take
/// (`exits::msrs_loadable`), which hv then loads with WRMSR (`child::Host::enter`).
pub open spec fn msrs_take<B>(rec: Record<B>, rules: MsrRules) -> bool {
    msr_values_ok(
        rec.msrs[0],
        rec.msrs[1],
        rec.msrs[2],
        rec.msrs[3],
        rec.msrs[4],
        rec.msrs[5],
        rec.msrs[6],
        rules,
    )
}

/// DispatchVp refuses the VP of record `rec` on `cpu` for its state, with MSR rules `rules`
/// (`super::invalid`): its guest is in 32-bit PAE paging mode (`super::spec_pae_paging`), its
/// control block fails `cpu`'s entry checks, its first delivery is one that VM entry can't make
/// (`child::spec_delivery_ok`), or its switched MSRs hold values that the CPUs wouldn't load
/// (`msrs_take`). It's the check that `record::proofs::lemma_refused` relates to hv-spec's
/// `state_valid`, but for the pending events, which the dispatch checks on their own.
pub open spec fn checks_fail<P: Processor>(
    cpu: &P,
    rec: Record<P::Block>,
    rules: MsrRules,
) -> bool {
    ||| spec_pae_paging(rec.block.guest())
    ||| !cpu.valid(&rec.block)
    ||| !spec_delivery_ok(rec.block.guest().reg(Reg::Cr0), rec.redo, rec.event0)
    ||| !msrs_take(rec, rules)
}

/// The VMM's inputs `inputs` for a dispatch are valid: there are some, they ask for an event that a
/// run page's injection may (`inputs::spec_event_ok`), and they're the register page's fields
/// (`inputs::Inputs::wf`).
pub open spec fn inputs_ok(inputs: Option<Inputs>) -> bool {
    inputs matches Some(i) && spec_event_ok(i.event) && i.wf()
}

/// The fields of the VMM's inputs `i` hold values that a VP with CPUID table `t` can hold, as
/// SetVpRegisters takes them (`vps::policy::value_valid`), which `vps::policy::check` decides
/// (`super::values_ok`).
pub open spec fn fields_valid(t: Table, i: Inputs) -> bool {
    forall|k: int|
        0 <= k < i.len ==> value_valid(t, #[trigger] i.fields@[k].0 as nat, i.fields@[k].1 as int)
}

/// Why a dispatch on `cpu`, with MSR rules `rules`, refuses the VP that it saw as `s`, if it does
/// (`super::dispatch`), in the order that it checks: the VP shut down; it has both a pending
/// exception event and a delivery to redo (`child::both_pending`); the VMM's inputs are invalid
/// (`inputs_ok`); their fields hold values that the VP, with the CPUID table of the record that the
/// dispatch found, can't hold (`fields_valid`); the record with them taken fails the checks
/// (`checks_fail`), or has both events; or a stage B VP's record with its latches applied fails
/// the checks (`super::latch::latch_hold`).
pub open spec fn refusal<P: Processor>(cpu: &P, s: Seen<P::Block>, rules: MsrRules) -> Option<
    Refusal,
> {
    if s.found.block.guest().activity is Shutdown {
        Some(Refusal::Shutdown)
    } else if both_pending(s.found) {
        Some(Refusal::Events)
    } else if !inputs_ok(s.inputs) {
        Some(Refusal::Inputs)
    } else if !fields_valid(s.found.table(), s.inputs->Some_0) {
        Some(Refusal::Invalid)
    } else if checks_fail(cpu, s.taken, rules) {
        Some(Refusal::Invalid)
    } else if both_pending(s.taken) {
        Some(Refusal::Events)
    } else if s.taken.apic && checks_fail(cpu, s.latched, rules) {
        Some(Refusal::Invalid)
    } else {
        None
    }
}

/// The status that DispatchVp returns for refusal `f` (`super::status`), with `bad` the one that the
/// glue has for the VMM's invalid inputs (`child::Host::inputs`).
pub open spec fn status(f: Refusal, bad: Status) -> Status {
    match f {
        Refusal::Cpu => codes::FEATURE_UNAVAILABLE,
        Refusal::Slot(Observed::Empty) => codes::INVALID_VP_INDEX,
        Refusal::Slot(Observed::Setup) => codes::INVALID_PARTITION_STATE,
        Refusal::Slot(_) | Refusal::Shutdown => codes::INVALID_VP_STATE,
        Refusal::Inputs => bad,
        Refusal::Invalid | Refusal::Events => codes::INVALID_REGISTER_VALUE,
    }
}

/// A dispatch that saw its VP as `s` reads the VMM's inputs (`child::Host::inputs`): past its
/// checks of the record that it found, for a VP that shut down and for both a delivery to redo and
/// a pending exception event (`refusal`).
pub open spec fn reads<B: ControlBlock>(s: Seen<B>) -> bool {
    !(s.found.block.guest().activity is Shutdown) && !both_pending(s.found)
}

/// What a dispatch made of the record of the VP that it saw as `s`: it has inputs only if it read
/// them (`reads`); the record with the VMM's inputs taken is the one that it found with their
/// fields taken (`inputs::took`), and only them, with its mark of the PIC's delivery, if they're
/// valid, and otherwise the one that it found; a stage A VP has no latches; and a stage B VP's
/// latches, if the dispatch applied them to the APIC side that it saw (`side`), applied as hv-spec
/// applies them, with the run page's NMI pended and the PIC's vector seen
/// (`latch::spec::latched_as`).
pub open spec fn made<B: ControlBlock>(s: Seen<B>) -> bool {
    &&& s.inputs is Some ==> reads(s)
    &&& if inputs_ok(s.inputs) {
        &&& took(s.found, s.taken, s.inputs->Some_0)
        &&& kept(s.found, s.taken)
        &&& s.taken.redo_pic == s.found.redo_pic
    } else {
        s.taken == s.found
    }
    &&& !s.taken.apic ==> s.latched == s.taken
    &&& s.side matches Some(l) ==> (s.inputs matches Some(i) && latched_as(
        s.taken,
        l,
        nmi_of(i.event),
        pic_of(i.event),
        s.latched,
    ))
}

/// The dispatch that saw its VP as `s`, on `cpu` with MSR rules `rules`, applies a stage B VP's
/// latches (`super::latch::latch_hold`): it read valid inputs, with values that the VP can hold,
/// and the record with them taken passes the checks and has no two events.
pub open spec fn latches<P: Processor>(cpu: &P, s: Seen<P::Block>, rules: MsrRules) -> bool {
    &&& reads(s)
    &&& inputs_ok(s.inputs)
    &&& fields_valid(s.found.table(), s.inputs->Some_0)
    &&& !checks_fail(cpu, s.taken, rules)
    &&& !both_pending(s.taken)
    &&& s.taken.apic
}

/// Whether a run page's injection that asks for `e` pends an NMI from the VMM to a stage B VP's
/// APIC side (`super::latch::latch_hold`).
pub open spec fn nmi_of(e: Option<Injection>) -> bool {
    e matches Some(Injection::Nmi)
}

/// The PIC's vector that a run page's injection that asks for `e` gives a stage B VP
/// (`super::take_injection`): an external interrupt's.
pub open spec fn pic_of(e: Option<Injection>) -> Option<u8> {
    match e {
        Some(Injection::Interrupt { vector }) => Some(vector),
        _ => None,
    }
}

/// The record that the run of the VP that a dispatch saw as `s` starts from is the record with its
/// latches applied, but for the CPU whose translations are current for the VP, which a latched
/// INIT drops (`Record::last_cpu`); and, unless the VP sleeps, with its pending exception event
/// taken into the delivery that its entry makes first (`child::take_event`): no event pends any
/// more, and the delivery to redo is the event that pended (`child::exception_of`).
pub open spec fn started<B: ControlBlock>(s: Seen<B>) -> bool {
    let l = Record { last_cpu: s.start.last_cpu, ..s.latched };
    if s.sleeps {
        s.start == l
    } else {
        &&& s.start.keeps_areas(l)
        &&& s.start.block.placement() == l.block.placement()
        &&& s.start.block.guest().intercepts == l.block.guest().intercepts
        &&& s.start.block.guest().activity == l.block.guest().activity
        &&& !both_pending(l) ==> s.start.event0 & 1 == 0
        &&& !both_pending(l) && l.event0 & 1 == 1 ==> s.start.redo == Some(exception_of(l))
            && !s.start.redo_pic
        &&& s.start == Record {
            block: s.start.block,
            redo: s.start.redo,
            redo_pic: s.start.redo_pic,
            event0: s.start.event0,
            ..l
        }
    }
}

/// The dispatch that saw its VP as `s`, and runs it, gave a stage A VP the event that its run page
/// asks for, as AssertInterrupt would (`super::take_injection`): in one write of the words of the
/// VP's slot, of whose history `inst` is the instance, by which the VMM's event with the event's
/// vector joined the slot's events (`directory::events::spec::gave`). It gives a stage B VP
/// nothing, and none where the run page asks for nothing.
pub open spec fn injected<B>(s: Seen<B>, inst: InstanceId) -> bool {
    &&& s.given is Some <==> !s.taken.apic && (s.inputs matches Some(i) && i.event is Some)
    &&& s.given matches Some(g) ==> {
        &&& g.0.instance_id() == inst
        &&& gave(g.0, g.1, vector_of(s.inputs->Some_0.event->Some_0))
    }
}

/// The event that hv-spec's DispatchVp takes from a run page's injection that asks for `e`
/// (`hypercall::vp::input_events`): an NMI's vector, 2, or an external interrupt's.
pub open spec fn event_of(e: Option<Injection>) -> Option<nat> {
    match e {
        Some(Injection::Nmi) => Some(2),
        Some(Injection::Interrupt { vector }) => Some(vector as nat),
        _ => None,
    }
}

/// Registers `dirty` hold none of those that DispatchVp's check of a VP's deliveries reads
/// (`record::spec::deliverable`): the pending interruption, pending event 0, and CR0. hv-spec's
/// decode of a run page's dirty fields holds none (`model::lemma_page_spares`).
pub open spec fn spares_deliveries(dirty: Regs) -> bool {
    &&& !dirty.contains_key(name::PENDING_INTERRUPTION.0 as nat)
    &&& !dirty.contains_key(name::PENDING_EVENT0.0 as nat)
    &&& !dirty.contains_key(name::CR0.0 as nat)
}

/// The host read the VMM's inputs `inputs` for a dispatch of a VP that hv-spec's model has as `vp`
/// from its run page, as hv-spec's decode of DispatchVp reads the registers `dirty`, the event
/// `event`, and whether they're well formed, `inputs_wf` (`abi::decode::vp::dispatch`): the inputs
/// are valid (`inputs_ok`) exactly where they're well formed and their event is one that DispatchVp
/// takes, as the host's checks of the run page decide (`child::Host::inputs`); and valid inputs are
/// `dirty` and `event` (`inputs::dirty_of`, `event_of`). The glue vouches for it where the dispatch
/// reads the inputs (`reads`). Whether the VP can hold their values is the dispatch's own check
/// (`fields_valid`).
pub open spec fn read_as(
    inputs: Option<Inputs>,
    vp: Vp,
    dirty: Regs,
    event: Option<nat>,
    inputs_wf: bool,
) -> bool {
    &&& inputs_ok(inputs) == (inputs_wf && match event {
        Some(vector) => vector == 2 || 16 <= vector <= 255,
        None => true,
    })
    &&& inputs_ok(inputs) ==> dirty == dirty_of(inputs->Some_0, vp.regs) && event == event_of(
        inputs->Some_0.event,
    )
}

/// The PIC's vector in the run page of a VP that a dispatch saw as `s`, where its run starts: the one
/// that the VMM asks to inject into a stage B VP, since a stage A VP's slot gets it at once
/// (`super::take_injection`).
pub open spec fn page_pic<B: ControlBlock>(s: Seen<B>) -> Option<u8> {
    match s.inputs {
        Some(i) if s.start.apic => pic_of(i.event),
        _ => None,
    }
}

/// What a dispatch made of a VP that it saw as `s`, why it refuses it, and what its run starts from,
/// don't depend on what the run did (`Seen::ran`), which comes later.
pub(crate) proof fn lemma_ran<P: Processor>(cpu: &P, s: Seen<P::Block>, rules: MsrRules)
    ensures
        ({
            let before = Seen { ran: None, ..s };
            &&& made(s) == made(before)
            &&& refusal(cpu, s, rules) == refusal(cpu, before, rules)
            &&& started(s) == started(before)
            &&& page_pic(s) == page_pic(before)
        }),
{
}

} // verus!
