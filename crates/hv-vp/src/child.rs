// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's VP's run on a CPU, from DispatchVp's first entry until hv returns the CPU to the root
//! (docs/architecture/partitions-and-world-switch.md, "Ending a dispatch").
//!
//! hv plans each entry's events, checks the control block against the entry checks, enters the
//! child, and handles the exits that it handles itself, reflecting the exceptions that it
//! intercepts, until an exit needs the VMM or hv returns the CPU to the root on its own: at a
//! physical interrupt, when a kick came for something that the run can't serve (below), when its
//! entry gate held the entry back, after it reflects an exception whose exit interrupted another
//! delivery, after `HANDLED_LIMIT` exits in a row that it handled itself, a kick's NMI among them,
//! and at a second kick's NMI in a row (`second_kick`). So a run ends within `HANDLED_LIMIT`
//! entries, whatever the child does and whoever kicks its CPU, and one of the root's interrupts
//! usually waits through two kicks' exits at most (`at_bound`). A machine check stops hv instead
//! (`Stop::MachineCheck`).
//!
//! A first kick doesn't end a run by itself. hv's NMI handler does the work of a shootdown's kick and of
//! the watchdog's (`Host::nmi`). Anything else that a kick comes for, such as an interrupt for the
//! VP, waits for the run, and its sender closes the CPU's entry gate before it kicks. So before
//! each plan, the run opens the gate if it's closed, and only then looks for what ends it: an NMI,
//! an INIT or a SIPI that hv owes the root's vCPU (`Host::reopen`), and the mark of another VP's
//! TLB flush (`HeldBus::is_stale`). The plan finds the rest. Whatever comes later closes the gate
//! again, which the entry checks last. `signal::window` proves this order for what hv owes the
//! root, and the run's log shows that the run follows it: each planned entry asks for a look of its
//! own, before its check and its plan (`steps::looked`). The first plan's opening matters too: a
//! dispatch names its CPU in the VP's slot well before it plans, and without it, a kick that comes
//! meanwhile would hold back an entry that has what it came for.
//!
//! Every event that hv was about to deliver stays pending across the return: a delivery to redo in
//! the record, or an asserted event in the host's set. The VMM gets the windows that it asked
//! for, once hv's own events are in, and never sees a nested fault that the partition's tables no
//! longer cause. An asserted interrupt that the VP's CR8 holds back (`hv_virt::event::above_cr8`)
//! doesn't keep the VMM's window from it: hv opens none for it, and plans it again once the VP has
//! lowered CR8, whose writes all exit.
//!
//! A stage B VP (`Record::apic`) keeps its events in its APIC side instead, behind its slot's lock
//! (`crate::apic`): the run plans each entry from it and from the PIC's vector in the run page,
//! and takes what the entry injects in one hold (`apic::plan::plan_take`), and an event that an
//! exit's handling displaces goes back there (`apic::untake`), but the PIC's vector, which goes
//! back to the run page (`Pic::handled`). Its VMM's interrupt window is for its PIC alone. The
//! hold expires the vLAPIC's timer first if it's due (`timer_now`), and the run ends before
//! the entry, as hv's own return, if the timer's deadline is below the one that hvdrv armed, or
//! hvdrv armed none (`apic::timer::rearms`), so that hvdrv re-arms it. Its accesses to its
//! vLAPIC, the APIC's MSRs, CR8 and its xAPIC page's MOVs (`page`), are served from that side as
//! well (`apic::access::apply`), whatever its partition's MSR policy holds, and an EOI that the
//! vLAPIC broadcasts ends the run, for the VMM's IOAPIC. Its HLT is hv's too: hv completes it, and
//! decides in one hold whether the VP wakes (`halt_exit`), as a halted VP's dispatch does
//! (`dispatch::latch`). A VP that wakes runs on, and the next entry injects what woke it; one that
//! doesn't ends the run with its VMM's interrupt window's exit, or with `Stop::Halted`.

use vstd::prelude::*;

use hv_abi_verus::policy::hypercall_msr::ENABLE;
use hv_abi_verus::policy::{
    MSR_GUEST_OS_ID, MSR_HYPERCALL, MSR_REFERENCE_TSC, MSR_TIME_REF_COUNT, MSR_TSC_FREQUENCY,
    MSR_VP_INDEX,
};
use hv_abi_verus::vp::{DispatchOutcome, WakeSet, dispatch_outcome};
use hv_guest::regs::Features;
use hv_hwspec::cr::CrState;
#[cfg(verus_keep_ghost)]
use hv_hwspec::regs::Reg as HwReg;
use hv_partition::ports::NestedRoot;
use hv_shootdown::partition::Kick;
#[cfg(verus_keep_ghost)]
use hv_spec::exit::ExitInfo as Report;
#[cfg(verus_keep_ghost)]
use hv_spec::prim::VpRef;
#[cfg(verus_keep_ghost)]
use hv_spec::state::Backend;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Caps;
#[cfg(verus_keep_ghost)]
use hv_virt::event::spec::{
    above_cr8 as above_cr8_spec, agrees, chosen, debug_pending as debug_pending_spec, len_fits,
};
use hv_virt::event::{Injection, Interruptibility, Plan, above_cr8, debug_pending, plan};
use hv_virt::exit::{CrOp, Disposition, Exit, ExitInfo, GivenUp, HANDLED_LIMIT, route};
use hv_virt::flush::{CheckSlot, Flush, Refreshed};
#[cfg(verus_keep_ghost)]
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Activity, Owned, Reg, Segment};
#[cfg(verus_keep_ghost)]
use hv_virt::guest::{CHILD_CR0, CHILD_CR4};
use hv_virt::held::Held;
#[cfg(verus_keep_ghost)]
use hv_virt::held::{keeps, same, software};
use hv_virt::nested::Rights;
use hv_virt::processor::Processor;
#[cfg(verus_keep_ghost)]
use hv_virt::processor::returned;
use hv_virt::reflect::{DEBUG_CONDITIONS, RFLAGS_RF, Recorded, Reflection, reflect, reflection};
use hv_vlapic::registers::Effect;
use vstd::rwlock::RwLock;

#[cfg(verus_keep_ghost)]
use crate::apic::access::spec::{access_view, applies};
use crate::apic::access::{Access, Outcome, apic_msr};
#[cfg(verus_keep_ghost)]
use crate::apic::halt::spec::{asleep, holds, pended};
use crate::apic::halt::{Halt, Waiting};
use crate::apic::history::{LocalHistory, LocalView};
#[cfg(verus_keep_ghost)]
use crate::apic::plan::spec::{accepts_pic, plans, tied_view, vlapic_regs_wf};
#[cfg(verus_keep_ghost)]
use crate::apic::shut::spec::unhalted;
#[cfg(verus_keep_ghost)]
use crate::apic::timer::spec::floor_of;
use crate::apic::timer::{Now, floor, rearms};
#[cfg(verus_keep_ghost)]
use crate::apic::untake::spec::{takes_back, untakes};
use crate::apic::{LocalCell, LocalPred};
use crate::directory::events::Entry;
use crate::directory::events::protocol::Words;
#[cfg(verus_keep_ghost)]
use crate::directory::events::spec::{gave, shows, standing, took, vector_of, vectors};
use crate::directory::ipi::Trace;
#[cfg(verus_only)]
use crate::directory::ipi::spec::bits;
#[cfg(verus_keep_ghost)]
use crate::directory::proofs::lemma_vp_of;
use crate::directory::slot::Slot;
#[cfg(verus_keep_ghost)]
use crate::directory::spec::vp_of;
use crate::directory::{Directory, Records, VP_WORDS};
#[cfg(verus_keep_ghost)]
use crate::dispatch::latch::spec::expiry;
#[cfg(verus_keep_ghost)]
use crate::dispatch::spec::msrs_take;
use crate::dispatch::{Refusal, pae_paging};
#[cfg(verus_keep_ghost)]
use crate::exits::debugctl_ok;
use crate::exits::{self, Cr0Write, Cr4Write, IA32_DEBUGCTL, MsrRules, OWNED_CR0, OWNED_CR4};
use crate::inputs::Inputs;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::proofs::lemma_child_guest;
#[cfg(verus_keep_ghost)]
use crate::record::spec::{
    admitted, checkable, child_exits, child_guest, determined, ready, settled,
};
#[cfg(verus_keep_ghost)]
use crate::root::spec::{completed, cr_state as cr_state_of, edx_eax as edx_eax_of, with_edx_eax};
use crate::root::{complete, edx_eax};
#[cfg(verus_keep_ghost)]
use crate::switch::CHILD_XSTATE;
use crate::switch::IA32_SPEC_CTRL;
#[cfg(verus_keep_ghost)]
use crate::switch::IA32_XSS;
#[cfg(verus_keep_ghost)]
use crate::switch::exited::reports;
#[cfg(verus_keep_ghost)]
use crate::switch::halt::{lemma_decided, model_halt, waiting};
use crate::switch::held::{RootHeld, Switched};
#[cfg(verus_keep_ghost)]
use crate::switch::held::{given_back, stands, switched_in};
#[cfg(verus_keep_ghost)]
use crate::switch::inject::{lemma_first_taken, lemma_record_agrees};
#[cfg(verus_keep_ghost)]
use crate::switch::proofs::lemma_xss_exits;
#[cfg(verus_keep_ghost)]
use crate::switch::spec::{apic_msr as spec_apic_msr, spec_ctrl_apart};
#[cfg(verus_keep_ghost)]
use crate::switch::stage_b::early::lemma_late_carries;
#[cfg(verus_keep_ghost)]
use crate::switch::stage_b::hlt::completes;
#[cfg(verus_keep_ghost)]
use crate::switch::stage_b::lemma_record_agrees_b;
use crate::time;
use crate::vps::Blocks;
#[cfg(verus_keep_ghost)]
use crate::vps::policy::spec::limits_ok;
#[cfg(verus_only)]
use crate::vps::regs::Loc;
#[cfg(verus_keep_ghost)]
use crate::vps::regs::proofs::lemma_cr4_written;
#[cfg(verus_only)]
use crate::vps::regs::spec::{at, kept, placed};
#[cfg(verus_keep_ghost)]
use crate::vps::xsave::spec::{features_hosted, xcr0_ok, xstate_ok};

pub mod call;
pub mod calls;
mod fast;
pub mod fetch;
mod held;
pub mod mtrr;
pub mod own;
mod page;
#[cfg(verus_keep_ghost)]
pub(crate) mod proofs;
#[cfg(verus_keep_ghost)]
pub mod runs;
#[cfg(verus_keep_ghost)]
pub mod spec;
pub mod steps;
#[cfg(verus_keep_ghost)]
mod vmm;

#[cfg(verus_keep_ghost)]
pub use held::given_writes;
pub use held::{HeldBus, Last, Write, Writes};

use call::CallRegs;
#[cfg(verus_keep_ghost)]
use calls::Call;
use calls::Calls;
#[cfg(verus_keep_ghost)]
use runs::{on_own, ran_own};
use steps::Steps;
#[cfg(verus_keep_ghost)]
use steps::{
    Asked, Did, Entered, Made, Own, Phase, Point, Reach, Step, among, displaced, looked,
    may_be_page, of_window, opening, passes, returns, theirs,
};

verus! {

/// Why hv stopped running a child's VP and returns the CPU to the root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    /// An exit that needs the VMM (DispatchVp's exit outcome), which its message describes.
    Exit(ExitInfo),
    /// hv returns on its own, with nothing for the VMM (DispatchVp's interrupted outcome).
    Interrupted,
    /// The VP shut down, as on a triple fault.
    Shutdown,
    /// The VP's control block fails the entry checks, or its guest is in 32-bit PAE paging mode,
    /// which v0 doesn't run (`dispatch::pae_paging`).
    Invalid,
    /// The child's nested tables are malformed, which hv's proofs rule out: hv resets the
    /// platform.
    Reset,
    /// A machine check, at an exit or during an entry (`Exit::MachineCheck`), which every child
    /// intercepts: hv stops, through its fatal path (docs/architecture/crash-diagnostics.md,
    /// "Machine checks").
    MachineCheck,
    /// A stage B VP's EOI of the level-triggered `vector`, which its vLAPIC broadcasts, and which
    /// hv completed: the VMM's IOAPIC takes it (DispatchVp's exit outcome, with the `X64_APIC_EOI`
    /// message).
    ApicEoi { vector: u8 },
    /// A stage B VP that halted, or waits for a SIPI, has nothing that it can take (DispatchVp's
    /// halted outcome, `apic::halt`): `hvdrv` waits for the VP's deadline, a wake, or a signal
    /// before it dispatches the VP again.
    Halted,
}

impl Stop {
    /// `outcome`'s value.
    pub open spec fn spec_outcome(self) -> Option<DispatchOutcome> {
        match self {
            Stop::Interrupted => Some(dispatch_outcome::INTERRUPTED),
            Stop::Halted => Some(dispatch_outcome::HALTED),
            Stop::Exit(_) | Stop::Shutdown | Stop::Invalid | Stop::ApicEoi { .. } => Some(
                dispatch_outcome::EXIT,
            ),
            Stop::Reset | Stop::MachineCheck => None,
        }
    }

    /// The outcome that DispatchVp gives the root in RDX for a run that ended for this stop
    /// (docs/abi.md), or none where hv stops the machine: hv's own return, a stage B VP that sleeps, or
    /// an exit for the VMM, whose message is in the run page. hv-spec's return gives the root the same
    /// (`switch::returned`).
    #[verifier::when_used_as_spec(spec_outcome)]
    pub fn outcome(self) -> (r: Option<DispatchOutcome>)
        ensures
            r == self.outcome(),
    {
        match self {
            Stop::Interrupted => Some(dispatch_outcome::INTERRUPTED),
            Stop::Halted => Some(dispatch_outcome::HALTED),
            Stop::Exit(_) | Stop::Shutdown | Stop::Invalid | Stop::ApicEoi { .. } => Some(
                dispatch_outcome::EXIT,
            ),
            Stop::Reset | Stop::MachineCheck => None,
        }
    }
}

/// The events asserted for a VP that wait for it: an NMI, and the highest pending external
/// interrupt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Events {
    pub nmi: bool,
    pub interrupt: Option<u8>,
}

/// The windows that the VP's VMM asked for in its run page (stage A): an interrupt window once the
/// VP can take an external interrupt of priority class `class` (its vector's high 4 bits: CR8 must
/// be below it, and 0 skips that check), and an NMI window.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Windows {
    pub interrupt: bool,
    pub class: u8,
    pub nmi: bool,
}

/// What a child's run planned an entry from (T5), for the proofs: the slot's event words at the
/// time that the snapshot of the VP's asserted events stands for (`HeldBus::snapshot`); what the
/// snapshot reported (`nmi`, `interrupt`); the blocking that `plan` read (`state`), the record's;
/// whether the entry delivers a debug exception first (`debug`), from the record's pending debug
/// exceptions and DR7; the VP's record as the run planned the entry; the delivery to redo
/// (`redo`), the record's, and the injection that `plan` chose (`inject`); the entries of the
/// slot's history that the take of a fresh injection found and left (`taken`, `HeldBus::take`); and
/// the interrupts that the run took before and gave back, as a second look found an event that goes
/// first (`back`, `plan_a`), each with the entries that its take and its give found and left.
pub struct Planned<B> {
    pub words: Words,
    pub taken: Option<(Entry, Entry)>,
    pub back: Seq<Back>,
    pub nmi: bool,
    pub interrupt: Option<u8>,
    pub state: Interruptibility,
    pub debug: bool,
    pub rec: Record<B>,
    pub redo: Option<Injection>,
    pub inject: Option<Injection>,
}

impl<B: ControlBlock> Planned<B> {
    /// The plan's facts that hv-virt's `lemma_plan_injects_first` takes, at the VP's level (T5):
    /// the words stand for the slot's ghost events, and the snapshot shows them as `plan` takes
    /// them, the NMI and the vectors standing for those events and `interrupt` the highest vector
    /// (`shows`); the blocking, the pending debug exception, and the delivery to redo are the
    /// record's, and the blocking agrees with hv-spec's of the record's view with those events as
    /// its pending ones; and the injection is `plan`'s choice from them, but for an interrupt that
    /// the record's CR8 holds back (`above_cr8`). A fresh injection, with no delivery to redo, left
    /// the slot's events in one write that took only its own, from events that still held all of
    /// the snapshot's (`took`), and none of which the VP could take that goes first (`first`): hv
    /// looked again after the write (`plan_a`). With the glue's link (the slot's ghost events the
    /// model VP's), the injection is the model's injection, at that write, of the VP's first pending
    /// event that it can take, or none while a debug exception goes first. Since `shows` fixes `nmi`
    /// and `interrupt` from the ghost events, and the record fixes the blocking, CR8, the pending
    /// debug exception, and the delivery to redo, the plan is a function of the record and its view,
    /// which T6's planning argument takes (#1014). Each interrupt that the run took before and gave
    /// back went in a take and a give of its own vector (`took_back`).
    pub open spec fn ok(self) -> bool {
        let vp = self.rec.view(self.words.events);
        let g = self.rec.block.guest();
        &&& forall|i: int| 0 <= i < self.back.len() ==> #[trigger] took_back(self.back[i])
        &&& standing(self.words)
        &&& shows(self.words, self.nmi, self.interrupt)
        &&& if self.redo is None && self.inject is Some {
            let e = hv_spec::state::Event {
                source: hv_spec::state::IrqSource::Vmm,
                vector: vector_of(self.inject->Some_0),
            };
            &&& self.taken matches Some(t)
            &&& took(t.0, t.1, e.vector)
            &&& self.words.events.subset_of(t.0.value().events)
            &&& hv_spec::exit::first(false, self.rec.view(t.0.value().events), e)
        } else {
            self.taken is None
        }
        &&& self.state == g.interruptibility()
        &&& self.debug == debug_pending_spec(g.reg(Reg::PendingDebug), g.reg(Reg::Dr7))
        &&& self.redo == self.rec.redo
        &&& agrees(self.state, vp.regs, vp.activity)
        &&& self.inject == chosen(
            self.redo,
            self.nmi,
            above_cr8_spec(self.interrupt, self.rec.cr8),
            self.state,
            self.debug,
        )
    }

    /// The writes of the slot's event words that the plan made (#3292): the take and the give of
    /// each interrupt that it gave back, and then the take of its fresh injection, if any.
    pub open spec fn writes(self) -> Seq<Write> {
        match self.taken {
            Some(t) => back_writes(self.back).push(Write::Take(self.inject->Some_0, t.0, t.1)),
            None => back_writes(self.back),
        }
    }

    /// The plan that hv-virt's `plan` makes of these, with the injection `inject`: the window of the
    /// delivery to redo while it holds it back, and otherwise those of the events that it leaves
    /// waiting, the NMI and the interrupt that the record's CR8 lets through (`above_cr8`).
    pub open spec fn plan(self) -> Plan {
        let interrupt = above_cr8_spec(self.interrupt, self.rec.cr8);
        let fresh = self.redo is None;
        if self.redo is Some && self.inject is None {
            Plan {
                inject: self.inject,
                interrupt_window: self.redo matches Some(Injection::Interrupt { .. }),
                nmi_window: self.redo == Some(Injection::Nmi),
            }
        } else {
            Plan {
                inject: self.inject,
                interrupt_window: interrupt is Some && !(fresh && self.inject matches Some(
                    Injection::Interrupt { .. },
                )),
                nmi_window: self.nmi && !(fresh && self.inject == Some(Injection::Nmi)),
            }
        }
    }
}

/// An interrupt that a stage A VP's run took and then gave back (`Planned::back`), with the entries
/// of the slot's history that its take and its give found and left.
pub type Back = (Injection, (Entry, Entry), (Entry, Entry));

/// The interrupt `b.0`, which a stage A VP's run took and then gave back (`Planned::back`), went in
/// one take of its vector, with entries `b.1`, from words that had it, and one give of it, with
/// entries `b.2`.
pub open spec fn took_back(b: Back) -> bool {
    &&& b.1.0.value().events.contains(
        hv_spec::state::Event { source: hv_spec::state::IrqSource::Vmm, vector: vector_of(b.0) },
    )
    &&& took(b.1.0, b.1.1, vector_of(b.0))
    &&& gave(b.2.0, b.2.1, vector_of(b.0))
}

/// The writes of the takes and the gives of the interrupts `back`, which a stage A VP's run took
/// and then gave back, in their order (`Planned::writes`).
pub open spec fn back_writes(back: Seq<Back>) -> Seq<Write>
    decreases back.len(),
{
    if back.len() == 0 {
        Seq::empty()
    } else {
        let b = back.last();
        back_writes(back.drop_last()).push(Write::Take(b.0, b.1.0, b.1.1)).push(
            Write::Give(b.0, b.2.0, b.2.1),
        )
    }
}

/// What a stage B VP's run planned an entry from (T5), for the proofs: the entries of the VP's APIC
/// history that the plan's hold found, read and wrote (`start`, `before`, `after`), and whether the
/// read one is the found one (`same`), which it isn't once the timer expired at the time that the
/// hold took (`now`); the history's entries themselves for the found and the written ones (`found`,
/// `left`), which the run's writes take (`held::Write::Side`, #3292); the VP that the plan names
/// (`vp`); the blocking, the pending debug exception, the record, and the delivery to redo, as in
/// `Planned`; the PIC's vector in the run page (`pic`), which the dispatch decoded, from 16 to 255;
/// and the plan, with whether it injects the PIC's vector fresh (`from`).
pub struct PlannedB<B> {
    pub start: LocalView,
    pub before: LocalView,
    pub after: LocalView,
    pub same: bool,
    pub found: LocalHistory::history,
    pub left: LocalHistory::history,
    pub vp: hv_spec::prim::VpRef,
    pub state: Interruptibility,
    pub debug: bool,
    pub rec: Record<B>,
    pub redo: Option<Injection>,
    pub pic: Option<u8>,
    pub now: Option<Now>,
    pub plan: Plan,
    pub from: bool,
}

impl<B: ControlBlock> PlannedB<B> {
    /// The plan's facts that hv-virt's `lemma_plan_injects_first_b` takes, through `switch::stage_b`,
    /// at the VP's level (T5): the hold planned and took as `apic::plan::spec::plans` says, from the
    /// APIC side that it read, an active VP's, and the PIC's vector, which isn't an NMI's, with the
    /// record's blocking, pending debug exception and delivery to redo; and the blocking agrees with
    /// hv-spec's of the VP's model (`Record::view_b`). The vLAPICs of the side that the hold found
    /// and of the one that it read are as hv-vlapic's always are
    /// (`apic::plan::spec::vlapic_regs_wf`), so that the VP's model reads them, before and after the
    /// timer's expiry (`switch::stage_b::expire`). The plan is a function of the record, that side
    /// and the PIC's vector, which T6's `switch::stage_b::lemma_same_plan_b` takes. The found and
    /// the written entries are those of the found and the written sides.
    pub open spec fn ok(self) -> bool {
        let vp = self.rec.view_b(self.before, self.pic);
        let g = self.rec.block.guest();
        &&& plans(
            self.start,
            self.before,
            self.after,
            self.same,
            self.vp,
            self.redo,
            self.state,
            self.debug,
            self.pic,
            self.now,
            self.plan,
            self.from,
        )
        &&& vlapic_regs_wf(self.start)
        &&& vlapic_regs_wf(self.before)
        &&& self.pic matches Some(v) ==> 16 <= v
        &&& self.state == g.interruptibility()
        &&& self.debug == debug_pending_spec(g.reg(Reg::PendingDebug), g.reg(Reg::Dr7))
        &&& self.redo == self.rec.redo
        &&& agrees(self.state, vp.regs, vp.activity)
        &&& self.found.value() == Some(self.start)
        &&& self.left.value() == Some(self.after)
    }

    /// The run page's vector and the PIC's vector of the VP's delivery (`Pic`), `left` and
    /// `carried` before the plan, once it took them: the run page's vector becomes the delivery's
    /// if the plan injects it fresh (`from`), and they stay otherwise. It's opaque, so that what
    /// only passes it on (`plan_b`'s callers) doesn't unfold it.
    #[verifier::opaque]
    pub open spec fn moved(self, left: Option<u8>, carried: Option<u8>) -> (
        Option<u8>,
        Option<u8>,
    ) {
        if self.from {
            (None, left)
        } else {
            (left, carried)
        }
    }
}

/// What hv decided for a stage B VP that halted, or waits for a SIPI, from what (T5), for the
/// proofs: the VP's record, the APIC side that the decision read (`apic::halt::spec::holds`), the
/// activity in which hv decided, the PIC's vector in the run page, the VMM's request for the
/// interrupt window, and the decision.
pub struct Decided<B> {
    pub rec: Record<B>,
    pub apic: LocalView,
    pub activity: hv_spec::state::Activity,
    pub pic: Option<u8>,
    pub window: bool,
    pub decision: Halt,
}

impl<B: ControlBlock> Decided<B> {
    /// The decision is hv-spec's `exit::halt_decision` of the VP's model (`Record::view_b`), in
    /// that activity and with that request (`switch::halt::lemma_decided`). It's opaque, so that
    /// the holds that decide pass it on without unfolding the VP's model.
    #[verifier::opaque]
    pub open spec fn ok(self) -> bool {
        model_halt(self.decision) == hv_spec::exit::halt_decision(
            hv_spec::state::Vp {
                activity: self.activity,
                window: self.window,
                ..self.rec.view_b(self.apic, self.pic)
            },
        )
    }
}

/// What hv's hold of a stage B VP's lock did where the VP halts at its HLT (`halt`), for the proofs
/// (T5): the entries of the VP's history that the hold found (`found`), that it read once a due
/// timer expired (`read`), and that it left (`left`), with the instance of the history of the lock
/// that it held (`inst`), and the VP whose lock it is (`vp`); the time (`now`), the VMM's request for
/// the interrupt window (`window`), and what hv decided (`decision`), or none for a slot that holds
/// no APIC side.
pub struct HaltHeld {
    pub found: LocalHistory::history,
    pub read: LocalHistory::history,
    pub left: LocalHistory::history,
    pub inst: vstd::tokens::InstanceId,
    pub vp: hv_spec::prim::VpRef,
    pub now: Now,
    pub window: bool,
    pub decision: Option<Halt>,
}

impl HaltHeld {
    /// The stop that the decision calls for (`stop_of`), if the VP doesn't wake, or hv's own return for
    /// a slot that holds no APIC side.
    pub open spec fn stop(self) -> Option<Stop> {
        match self.decision {
            Some(d) => spec_stop_of(d),
            None => Some(Stop::Interrupted),
        }
    }

    /// The hold decided for the VP of record `rec`, with the PIC's vector `pic` in its run page
    /// (`apic::halt::spec::holds`): a due timer's expiry is hv-spec's `Step::Expire`
    /// (`switch::stage_b::expire::lemma_expire_b`), and the decision is `Exit::StageBHlt`'s
    /// (`switch::stage_b::halted::lemma_halted_b`). Opaque, so that the exit only passes it on.
    #[verifier::opaque]
    pub open spec fn ok<B: ControlBlock>(self, rec: Record<B>, pic: Option<u8>) -> bool {
        let (found, read, left) = (self.found.value(), self.read.value(), self.left.value());
        &&& self.found.instance_id() == self.inst
        &&& self.read.instance_id() == self.inst
        &&& self.left.instance_id() == self.inst
        &&& self.read.key() == self.found.key() || self.read.key() == self.found.key() + 1
        &&& self.left.key() == self.read.key() + 1
        &&& match self.decision {
            None => found is None,
            Some(_) => found is Some && read is Some && left is Some && holds(
                found->Some_0,
                read->Some_0,
                left->Some_0,
                self.read.key() == self.found.key(),
                self.vp,
                false,
                true,
                waiting(rec, self.window),
                pic,
                self.now,
                self.decision,
            ),
        }
    }
}

/// What a stage B VP's dispatch applied of the VP's latched INIT and SIPI, from what (T5), for the
/// proofs: the VP's record once the dispatch took the VMM's inputs (`rec`), the APIC side that the
/// dispatch's hold read, with the run page's NMI pending (`apic`), the PIC's vector in the run page
/// (`pic`), and the record and the APIC side once the latches applied (`latched`, `applied`).
pub struct Latched<B> {
    pub rec: Record<B>,
    pub apic: LocalView,
    pub pic: Option<u8>,
    pub latched: Record<B>,
    pub applied: LocalView,
}

impl<B: ControlBlock> Latched<B> {
    /// The latches applied as hv-spec's DispatchVp applies them (`hypercall::vp::apply_latches`,
    /// `switch::latch::lemma_latched_ok`): in every state in which a child's VP `v` has the
    /// record's model with that side and that PIC vector (`Record::view_b`), with any request for
    /// the interrupt window, the VP that its INIT and then its SIPI leave (`init_applied`,
    /// `sipi_applied`) has the latched record's model with the applied side, with that request.
    /// It's opaque, as `Decided::ok` is.
    #[verifier::opaque]
    pub open spec fn ok(self) -> bool {
        forall|s: hv_spec::state::State, v: hv_spec::prim::VpRef|
            #![trigger hv_spec::hypercall::vp::init_applied(s, v)]
            v.partition != hv_spec::prim::ROOT && s.vp(v) == (hv_spec::state::Vp {
                window: s.vp(v).window,
                ..self.rec.view_b(self.apic, self.pic)
            }) ==> hv_spec::hypercall::vp::sipi_applied(hv_spec::hypercall::vp::init_applied(s, v))
                == (hv_spec::state::Vp {
                window: s.vp(v).window,
                ..self.latched.view_b(self.applied, self.pic)
            })
    }
}

/// What a dispatch that refused the VP that it held left of the VP, from what (T5), for the
/// proofs: the VP's record as the dispatch found it (`found`) and as it parks it again (`left`),
/// the refusal, whether the host took the VMM's inputs (`took`, `Host::took`), and, if a stage B
/// VP's latch hold refused the state that the latches give, what that hold found and wrote
/// (`latched`).
pub struct Refused<B> {
    pub found: Record<B>,
    pub left: Record<B>,
    pub refusal: Refusal,
    pub took: bool,
    pub latched: Option<LatchRefused>,
}

/// A stage B VP's latch hold that refused the state that the latches give, from what (T5): the
/// entries of the VP's history that it found, that it wrote at the timer's expiry, or found if the
/// timer didn't expire, and that it found last; the instance of the history of the lock that it
/// held, and the VP whose lock it is (`apic::LocalPred`); and the time (`now`), at which the timer
/// expired if it was due (`dispatch::latch::latch_hold`).
pub struct LatchRefused {
    pub found: LocalHistory::history,
    pub expiry: LocalHistory::history,
    pub last: LocalHistory::history,
    pub inst: vstd::tokens::InstanceId,
    pub vp: hv_spec::prim::VpRef,
    pub now: Now,
}

impl<B: ControlBlock> Refused<B> {
    /// The dispatch changed nothing of the VP, as hv-spec's DispatchVp changes nothing when it
    /// fails: every place of the record holds what it held as the dispatch found it, with its
    /// areas (`kept`) and `redo_pic`; the VMM's inputs stay untaken, with their dirty bits; and a
    /// latch hold's refusal is `Refusal::Invalid`, which the glue reports as INVALID_REGISTER_VALUE
    /// (#1911), with its entries all of its lock's history, its write at the timer's expiry, if the
    /// timer was due, as hv-spec's `Step::Expire` (`dispatch::latch::spec::expiry`), and no write
    /// of the VP's history after it, so that its latches stay latched and its run page's NMI doesn't
    /// pend.
    pub open spec fn ok(self) -> bool {
        &&& kept(self.found, self.left)
        &&& forall|m: Loc|
            #![trigger at(self.left, m)]
            placed(m) ==> at(self.left, m) == at(self.found, m)
        &&& self.left.redo_pic == self.found.redo_pic
        &&& !self.took
        &&& self.latched matches Some(h) ==> {
            &&& self.refusal is Invalid
            &&& h.found.instance_id() == h.inst
            &&& h.expiry.instance_id() == h.inst
            &&& h.last.instance_id() == h.inst
            &&& h.found.value() is Some
            &&& h.expiry.value() is Some
            &&& h.expiry.key() == h.found.key() || h.expiry.key() == h.found.key() + 1
            &&& expiry(
                h.found.value()->Some_0,
                h.expiry.value()->Some_0,
                h.expiry.key() == h.found.key(),
                h.vp,
                h.now,
            )
            &&& h.last.key() == h.expiry.key()
            &&& h.last.value() == h.expiry.value()
        }
    }
}

/// What a stage B VP's register page and exit message show as its CR8 as its dispatch returns,
/// from what (T5), for the proofs: the VP's record as the host's `leave` or `publish` takes it
/// (`rec`); the entry of the VP's history that the dispatch's read of the TPR's class found after
/// the run (`seen`, `apic::regs::cr8`), with the instance of the history of the lock that it held
/// (`inst`); and the last entry of that history that the dispatch's holds of the side found or
/// wrote before the read (`last`): its latch hold's (`dispatch::latch::latch_hold`), which its
/// run's holds then replace (`run`), if it holds the side at all.
pub struct Shown<B> {
    pub rec: Record<B>,
    pub seen: LocalHistory::history,
    pub inst: vstd::tokens::InstanceId,
    pub last: Option<LocalHistory::history>,
}

impl<B: ControlBlock> Shown<B> {
    /// A stage B VP's record holds, as its CR8, the VP's CR8 as hv-spec derives it with the APIC
    /// side that the read found (`Record::derived_cr8`): its TPR's class, as GetVpRegisters reads
    /// it. The read comes at or after the last entry of the dispatch's holds of the side before it:
    /// its entry's key is that entry's, or a later one. It says nothing of the record's CR8 for a
    /// slot that holds no side, where the dispatch keeps the record's.
    pub open spec fn ok(self) -> bool {
        self.rec.apic ==> {
            &&& self.seen.instance_id() == self.inst
            &&& self.seen.value() matches Some(l) ==> self.rec.cr8 as int == self.rec.derived_cr8(l)
            &&& self.last matches Some(e) ==> e.instance_id() == self.inst && e.key()
                <= self.seen.key()
        }
    }
}

/// What a dispatch left of its VP's APIC side once the VP's run ended (T5), for the proofs: the
/// VP's record once hv checked the XSAVE area that the run wrote (`rec`), and the entries of the
/// VP's history that the dispatch's hold of the side found and wrote (`wrote`,
/// `apic::shut::unhalt`), if it held the side then, with the instance of the history of the lock
/// that it held (`inst`).
pub struct Unhalted<B> {
    pub rec: Record<B>,
    pub wrote: Option<(LocalHistory::history, LocalHistory::history)>,
    pub inst: vstd::tokens::InstanceId,
}

impl<B: ControlBlock> Unhalted<B> {
    /// The dispatch writes a stage B VP's APIC side once its run ended exactly when the VP shut
    /// down, which only its record holds, so that it isn't halted: the write leaves the side as it
    /// found it but for its activity, which a halted side's becomes active
    /// (`apic::shut::spec::unhalted`). A VP that halted, and didn't shut down, stays halted.
    /// hv-spec's model of a VP whose record shut down is shut down whatever its side's activity
    /// (`vps::regs::spec::refreshed_b`), so the write changes nothing that the model sees.
    pub open spec fn ok(self) -> bool {
        &&& self.wrote is Some <==> (self.rec.apic && self.rec.block.guest().activity@ is Shutdown)
        &&& self.wrote matches Some((found, left)) ==> {
            &&& found.instance_id() == self.inst
            &&& left.instance_id() == self.inst
            &&& left.key() == found.key() + 1
            &&& found.value() is None <==> left.value() is None
            &&& found.value() matches Some(b) ==> left.value() == Some(unhalted(b))
        }
    }
}

/// What a stage B VP's run served of an access to its vLAPIC (T5), for the proofs: the VP's record
/// as the access found it (`rec`); the access, with the MOV's general register (`gpr`), the
/// instruction's length (`len`), and hv-spec's access that it is (`op`), whose MOV, for the xAPIC
/// page, hv decoded; the value that a write writes (`operand`), the VP's physical-address width
/// (`width`), and the root's TSC (`tsc`), as the vLAPIC took them; what the vLAPIC made of it
/// (`outcome`); and the entries of the VP's history that the access's hold found and left
/// (`apic::access::apply`), with the instance of the history of the lock that it held (`inst`), and
/// the VP whose lock it is (`vp`); and the exit that the access is (`info`); and, for the xAPIC
/// page, the CPU on which hv fetched the MOV, and how many runs of guests it had made by then
/// (`at`), which the run's steps say is right after the exit (`steps::dated`). The run then
/// completes the instruction from these: the record's guest becomes `spec::vlapic_access` of
/// `rec`'s guest, the access, the outcome, `gpr` and `len`, and nothing else of the record changes
/// (`vlapic_access`).
pub struct Accessed<B> {
    pub rec: Record<B>,
    pub info: ExitInfo,
    pub access: Access,
    pub op: hv_spec::exit::ApicAccess,
    pub at: (hv_spec::prim::CpuId, nat),
    pub gpr: u8,
    pub len: u8,
    pub operand: u64,
    pub width: u64,
    pub tsc: u64,
    pub outcome: Outcome,
    pub found: LocalHistory::history,
    pub left: LocalHistory::history,
    pub inst: vstd::tokens::InstanceId,
    pub vp: hv_spec::prim::VpRef,
}

impl<B: ControlBlock> Accessed<B> {
    /// The access is hv-spec's `Exit::Apic` on the VP's model (`Record::view_b`), through
    /// `switch::stage_b::access::lemma_access_b`: an access to an APIC MSR, to CR8, or to the
    /// xAPIC page with the MOV that `spec::page_op` says, which hv fetched as `at` says; its
    /// entries are its lock's history's, one write for a write and none otherwise, and the vLAPIC
    /// took the access as `apic::access::spec::applies` says, from the side that the hold found,
    /// with EDX:EAX as a WRMSR's value, the MOV's register as a MOV to CR8's (`spec::source`), or
    /// the store's register or immediate, and with the width of the record's CPUID limits, capped
    /// at 63; a slot that holds no APIC side gives `Outcome::Gone`.
    pub open spec fn ok(self) -> bool {
        let g = self.rec.block.guest();
        &&& self.found.instance_id() == self.inst
        &&& self.left.instance_id() == self.inst
        &&& self.access matches Access::Read(msr) ==> spec_apic_msr(msr)
        &&& self.access matches Access::Write(msr) ==> spec_apic_msr(msr)
        &&& if self.access is PageRead || self.access is PageWrite {
            spec::page_op(g, self.access, self.op, self.gpr, self.len, self.operand, self.at)
        } else {
            &&& self.op == access_view(self.access)
            &&& self.operand == if self.access is Cr8Write {
                spec::source(g, self.gpr)
            } else {
                edx_eax_of(g)
            }
        }
        &&& self.width == if self.rec.limits.physical > 63 {
            63
        } else {
            self.rec.limits.physical as u64
        }
        &&& self.outcome is Gone <==> self.found.value() is None
        &&& self.found.value() is None <==> self.left.value() is None
        &&& self.outcome is Written ==> self.left.key() == self.found.key() + 1
        &&& !(self.outcome is Written) ==> self.left == self.found
        &&& self.found.value() matches Some(f) ==> applies(
            f,
            self.left.value()->Some_0,
            self.vp,
            self.access,
            self.operand,
            self.width,
            self.tsc,
            self.outcome,
        )
    }
}

/// Access `access` to a stage B VP's vLAPIC, which is hv-spec's `op`, with the MOV's general
/// register `gpr`, is the one that exit `e` is: a nested fault at the address of an access to the
/// xAPIC page, in the fault's direction, of a read or a write rather than an instruction fetch,
/// and otherwise the access to an APIC MSR or to CR8 that hv-virt's `apic_access` reads from `e`,
/// with a MOV's register.
pub open spec fn names(e: Exit, access: Access, op: hv_spec::exit::ApicAccess, gpr: u8) -> bool {
    if access is PageRead || access is PageWrite {
        e matches Exit::NestedFault { gpa, access: a, .. } && !a.execute && access == if a.write {
            Access::PageWrite(gpa)
        } else {
            Access::PageRead(gpa)
        }
    } else {
        &&& hv_virt::exit::spec::apic_access(e) == Some(op)
        &&& e matches Exit::CrAccess { op: CrOp::Read { gpr: g }, .. } ==> g == gpr
        &&& e matches Exit::CrAccess { op: CrOp::Write { gpr: g }, .. } ==> g == gpr
    }
}

/// The stop that an access to the vLAPIC with outcome `o` calls for: an EOI that the vLAPIC broadcasts
/// goes to the VMM's IOAPIC, and hv returns on its own from a slot that holds no APIC side.
pub open spec fn after_access(o: Outcome) -> Option<Stop> {
    match o {
        Outcome::Written(Effect::EoiBroadcast(vector)) => Some(Stop::ApicEoi { vector }),
        Outcome::Gone => Some(Stop::Interrupted),
        _ => None,
    }
}

/// Whether the vLAPIC of a stage B VP claims the page at `gpa`, at which the VP faulted, as a hold of its
/// lock that only reads found it (`page::page_exit`), for the proofs: as the outcome of a read there,
/// with the entry of the VP's history that the hold found, the instance of the history of the lock that
/// it held, and the VP whose lock it is.
pub struct Probed {
    pub gpa: u64,
    pub outcome: Outcome,
    pub found: LocalHistory::history,
    pub inst: vstd::tokens::InstanceId,
    pub vp: hv_spec::prim::VpRef,
}

impl Probed {
    /// The slot held no APIC side, or the outcome is the vLAPIC's (`apic::access::spec::applies`).
    pub open spec fn ok(self) -> bool {
        &&& self.found.instance_id() == self.inst
        &&& self.outcome is Gone <==> self.found.value() is None
        &&& self.found.value() matches Some(f) ==> applies(
            f,
            f,
            self.vp,
            Access::PageRead(self.gpa),
            0,
            0,
            0,
            self.outcome,
        )
    }

    /// What it makes of the exit: the vLAPIC claims the page only if the outcome is a value.
    pub open spec fn own(self) -> Own {
        match self.outcome {
            Outcome::Read(_) => Own::Claimed,
            Outcome::Gone => Own::Ends(Stop::Interrupted),
            _ => Own::Not,
        }
    }
}

impl<B: ControlBlock> Accessed<B> {
    /// The access is the one that the exit is (`names`), which the block that ran to it reports
    /// (`ControlBlock::exit_report`, `Exit::described`) as `Processor::enter` ensures.
    pub open spec fn named(self) -> bool {
        &&& reports(self.info, self.rec.block.exit_report())
        &&& self.info.exit.described(self.rec.block.exit_report())
        &&& names(self.info.exit, self.access, self.op, self.gpr)
    }
}

/// Right after a stage B VP's access to its vLAPIC, once the run completed the instruction, for the
/// proofs (T5): the hold served the access as `accessed` says (`Accessed::ok`), and it's the access
/// that the VP's exit is, with its report (`Accessed::named`), which is hv-spec's
/// `Exit::Apic` on the VP's model (`switch::stage_b::access::lemma_access_b`), from a record whose
/// limits are those of its CPUID table (`vps::policy::spec::limits_ok`), as the parked record's
/// that the dispatch ran were (`record::Record::parkable`), and which the run keeps. Like `Host`'s
/// hooks, it only requires, and it does nothing. It isn't one of them, though: Verus emits a `Host`
/// method's requires early, ahead of the VP port's specs, and this one reaches hv-spec's
/// `exit::apic_allows`, whose callees would then move up in the SMT queries of the VP port's
/// modules (`vps`), which are seed-sensitive (#2487).
pub proof fn accessed<B: ControlBlock>(accessed: Accessed<B>)
    requires
        accessed.ok(),
        accessed.named(),
        limits_ok(accessed.rec.table(), accessed.rec.limits),
{
}

/// What a stage B VP's run took back into its APIC side (T5), for the proofs: the NMI or the
/// vLAPIC's vector that an exit's handling displaced (`injection`), the VMM's event that it pends
/// again (`event`), the PIC's vector that the entry carried (`carried`, `Pic::carried`), and the
/// entries of the VP's history that the take-back's hold found and wrote (`apic::untake`), with the
/// instance of the history of the lock that it held (`inst`), and the VP whose lock it is (`vp`).
pub struct Untaken {
    pub injection: Injection,
    pub event: hv_spec::state::Event,
    pub carried: Option<u8>,
    pub found: LocalHistory::history,
    pub left: LocalHistory::history,
    pub inst: vstd::tokens::InstanceId,
    pub vp: hv_spec::prim::VpRef,
}

impl Untaken {
    /// The take-back is hv-spec's `Step::Untake` on the VP's model (`Record::view_b`), through
    /// `switch::stage_b::untake::lemma_untake_b`: its entries are one write of its lock's history,
    /// from a tied side, with a vLAPIC as hv-vlapic's always is, to the side that
    /// `apic::untake::spec::untakes` gives; the event is the VMM's, with the injection's vector
    /// (`apic::untake::spec::takes_back`); and the injection isn't the PIC's vector that the entry
    /// carried, which goes back to the run page instead (`PicBack`).
    pub open spec fn ok(self) -> bool {
        &&& self.found.instance_id() == self.inst
        &&& self.left.instance_id() == self.inst
        &&& self.left.key() == self.found.key() + 1
        &&& self.found.value() is None <==> self.left.value() is None
        &&& self.found.value() matches Some(f) ==> {
            &&& tied_view(f)
            &&& vlapic_regs_wf(f)
            &&& self.left.value() == Some(untakes(f, self.event))
        }
        &&& takes_back(self.injection, self.event)
        &&& self.event.source is Vmm
        &&& !spec_is_pic(Some(self.injection), self.carried)
    }
}

/// Right after a stage B VP's take-back of a displaced NMI or vLAPIC vector (`give_back`), for the
/// proofs (T5): the hold took it back as `untaken` says (`Untaken::ok`), which is hv-spec's
/// `Step::Untake` on the VP's model (`switch::stage_b::untake::lemma_untake_b`). Like `accessed`,
/// it only requires, and it does nothing, and it isn't one of `Host`'s hooks, for `accessed`'s
/// reason.
pub proof fn untaken(untaken: Untaken)
    requires
        untaken.ok(),
{
}

/// What a stage A VP's run gave back to its slot's event words (T5), for the proofs: the NMI or the
/// external interrupt that an exit's handling displaced (`injection`), the PIC's vector that the
/// entry carried (`carried`, `Pic::carried`), and the entries of the words' history that the write
/// found and left (`HeldBus::give`), with the instance of the slot's event words (`inst`).
pub struct Given {
    pub injection: Injection,
    pub carried: Option<u8>,
    pub found: Entry,
    pub left: Entry,
    pub inst: vstd::tokens::InstanceId,
}

impl Given {
    /// The give-back is hv-spec's `Step::Untake` on the VP's model, given the DispatchVp glue's
    /// TRUSTED row, which ties the slot's events to the model VP's: its entries are one write of the
    /// words, by which the VMM's event with the injection's vector joined the slot's events
    /// (`events::spec::gave`); and the injection is an NMI or an external interrupt, but not the PIC's
    /// vector that the entry carried, which goes back to the run page instead (`PicBack`).
    pub open spec fn ok(self) -> bool {
        &&& self.found.instance_id() == self.inst
        &&& gave(self.found, self.left, vector_of(self.injection))
        &&& self.injection is Nmi || self.injection is Interrupt
        &&& !spec_is_pic(Some(self.injection), self.carried)
    }
}

/// What a stage B VP's run did with the PIC's vector that an entry carried once an exit's handling
/// ended (`Pic::handled`), for the proofs (T5): the run page's vector before (`left`) and after
/// (`back`), the PIC's vector that the entry carried (`carried`), the delivery that the entry held
/// back (`held`), the one that the exit cut short (`interrupted`), and the one to redo that the
/// handling left (`redo`).
pub struct PicBack {
    pub left: Option<u8>,
    pub carried: Option<u8>,
    pub held: Option<Injection>,
    pub interrupted: Option<Injection>,
    pub redo: Option<Injection>,
    pub back: Option<u8>,
}

impl PicBack {
    /// The handling displaced the PIC's delivery that the entry carried: the entry held it back, or
    /// the exit cut it short, and it isn't the delivery to redo.
    pub open spec fn displaced(self) -> bool {
        &&& !spec_is_pic(self.redo, self.carried)
        &&& spec_is_pic(self.held, self.carried) || spec_is_pic(self.interrupted, self.carried)
    }

    /// Both vectors are from 16, and the run page's vector changes only to the one that the entry
    /// carried, where the handling displaced its delivery and the page held none, or the same
    /// one: hv-spec's `Step::Untake` of the PIC's event, which puts it back only as the VP's only
    /// one (`pic_lone`). A vector that the VMM left there makes the displaced one lost, which is no
    /// step at all (`switch::stage_b::untake::lemma_pic_back_b`).
    pub open spec fn ok(self) -> bool {
        &&& self.left matches Some(v) ==> 16 <= v
        &&& self.carried matches Some(v) ==> 16 <= v
        &&& self.back == if self.displaced() && (self.left is None || self.left == self.carried) {
            self.carried
        } else {
            self.left
        }
    }
}

/// Right after a stage B VP's run handled an exit, for the proofs (T5): the PIC's vector that the
/// entry carried went back to the run page as `back` says (`PicBack::ok`), with no write of the
/// VP's history. Like `untaken`, it only requires, and it does nothing.
pub proof fn pic_back(back: PicBack)
    requires
        back.ok(),
{
}

/// What a VP's run left of the VP when it ended before the entry that it planned ran anything, for
/// the proofs (T7): at an entry that the backend held back (`Exit::Gated`), or at one that the
/// entry checks refused, and for a stage B VP also so that hvdrv re-arms its timer
/// (`apic::timer::rearms`). What a stage B VP's run planned the entry from (`planned`), the VP's
/// record as the run leaves it (`rec`), the PIC's vector of the record's delivery to redo before
/// the plan (`carried`, `Pic::carried`), the run page's vector that the run returns (`left`), and
/// what a stage A VP's run planned the entry from (`planned_a`). It's also the entry that an exit's
/// handling then takes its carried PIC vector from (`handle_exit`): the record's delivery to redo
/// once the plan's injection is in (`Late::carries`).
pub struct Late<B> {
    pub planned: PlannedB<B>,
    pub rec: Record<B>,
    pub carried: Option<u8>,
    pub left: Option<u8>,
    pub planned_a: Planned<B>,
}

/// The record `rec` with the plan's injection `inject`, if any, as its delivery to redo, marked the
/// PIC's if `pic`: the record that a run leaves when it ends before the entry that it planned.
pub open spec fn requeued<B>(rec: Record<B>, inject: Option<Injection>, pic: bool) -> Record<B> {
    Record {
        redo: match inject {
            Some(i) => Some(i),
            None => rec.redo,
        },
        redo_pic: pic,
        ..rec
    }
}

impl<B: ControlBlock> Late<B> {
    /// The plan is as `PlannedB::ok` says, for a stage B VP whose delivery to redo is the PIC's
    /// vector `carried` as the record marks it (`spec_pic_of`); the run page's vector is the one
    /// that the plan left (`PlannedB::moved`), and the record is the planned one, requeued with the
    /// plan's injection, marked the PIC's if the plan left the PIC's vector of the VP's delivery
    /// set, and with a control block whose guest only took another plan and TSC offset
    /// (`replanned`), as an entry that ran nothing leaves it. So the record and the run page's
    /// vector hold the VP as hv-spec's `Exit::Yield` leaves it, right after the plan's injection
    /// (`switch::stage_b::early::lemma_late_b`). It's opaque, so that `before_entry` and `run`,
    /// which only pass it on from `plan_entry`, don't unfold it.
    #[verifier::opaque]
    pub open spec fn ok(self) -> bool {
        let p = self.planned;
        let moved = p.moved(p.pic, self.carried);
        &&& p.ok()
        &&& p.rec.apic
        &&& self.carried == spec_pic_of(p.rec.redo, p.rec.redo_pic)
        &&& self.left == moved.0
        &&& self.rec == Record {
            block: self.rec.block,
            ..requeued(p.rec, p.plan.inject, moved.1 is Some)
        }
        &&& replanned(p.rec.block.guest(), self.rec.block.guest())
    }

    /// The PIC's vector of the delivery that the entry carries: the record's delivery to redo once
    /// the plan's injection is in, as the record marks it the PIC's (`spec_pic_of`), which is the
    /// one that the plan left for the run (`switch::stage_b::early::lemma_late_carries`).
    pub open spec fn carries(self) -> Option<u8> {
        spec_pic_of(self.rec.redo, self.rec.redo_pic)
    }

    /// The plan is as `Planned::ok` says, for a stage A VP that's active or halted, as `plan_entry`
    /// finds it; and the record is the planned one, requeued with the plan's injection, whatever
    /// its PIC mark, which a stage A VP's view doesn't read (`vps::regs::spec::origin`), and with a
    /// control block whose guest only took another plan and TSC offset (`replanned`), as an entry
    /// that ran nothing leaves it. So the record holds the VP as hv-spec's `Exit::Yield` leaves it,
    /// right after the plan's injection (`switch::unplanned::lemma_late_a`). Opaque, as `ok` is.
    #[verifier::opaque]
    pub open spec fn ok_a(self) -> bool {
        let a = self.planned_a;
        let activity = a.rec.block.guest().activity;
        &&& a.ok()
        &&& !a.rec.apic
        &&& activity is Active || activity is Halted
        &&& self.rec == Record {
            block: self.rec.block,
            redo_pic: self.rec.redo_pic,
            ..requeued(a.rec, a.inject, false)
        }
        &&& replanned(a.rec.block.guest(), self.rec.block.guest())
    }

    /// The entry is the one that a VP's plan of record `rec` leaves, a stage B VP's (`Late::ok`)
    /// or a stage A VP's (`Late::ok_a`), with the plan's injection `inject` requeued, marked the
    /// PIC's if `pic` (`requeued`). It's opaque, so that it only goes on from `plan_entry` to
    /// `requeue`, in `before_entry`, or through `run` in `enter_run`.
    #[verifier::opaque]
    pub open spec fn of(self, rec: Record<B>, inject: Option<Injection>, pic: bool) -> bool {
        &&& rec.apic ==> self.ok()
        &&& !rec.apic ==> self.ok_a()
        &&& self.rec == requeued(rec, inject, pic)
    }
}

/// Guest `b` is `a` with another plan for the next entry, its injection and windows, and another
/// TSC offset (`ControlBlock::set_plan`, `ControlBlock::set_tsc_offset`), as `enter_planned` leaves
/// a block whose entry ran nothing: none of what the VP's model reads from the record
/// (`Record::view`).
#[verifier::opaque]
pub open spec fn replanned(a: Guest, b: Guest) -> bool {
    b == Guest {
        injection: b.injection,
        interrupt_window: b.interrupt_window,
        nmi_window: b.nmi_window,
        tsc_offset: b.tsc_offset,
        ..a
    }
}

/// A run's record that differs from the one that `late` leaves only in a control block that took
/// another plan and TSC offset (`replanned`) leaves the VP as `late` does.
proof fn lemma_replanned_late<B: ControlBlock>(late: Late<B>, rec: Record<B>)
    requires
        late.ok(),
        rec == (Record { block: rec.block, ..late.rec }),
        replanned(late.rec.block.guest(), rec.block.guest()),
    ensures
        (Late { rec, ..late }).ok(),
{
    reveal(Late::ok);
    reveal(replanned);
}

/// `lemma_replanned_late`, for a stage A VP's entry (`Late::ok_a`).
proof fn lemma_replanned_late_a<B: ControlBlock>(late: Late<B>, rec: Record<B>)
    requires
        late.ok_a(),
        rec == (Record { block: rec.block, ..late.rec }),
        replanned(late.rec.block.guest(), rec.block.guest()),
    ensures
        (Late { rec, ..late }).ok_a(),
{
    reveal(Late::ok_a);
    reveal(replanned);
}

/// The PIC's vectors that an exit's handling takes, the one that the entry carried (`carried`) and
/// the run page's (`left`), are those that the plan of the entry left a stage B VP of record `rec`
/// with, as `entry` witnesses it (`Late::ok`): the one that the record's delivery to redo carries
/// once the plan's injection is in (`Late::carries`), and the run page's, for an entry that ran
/// from `rec` but for its control block. So a take-back of the handling and `Pic::handled` name
/// the PIC's vector of the VP's delivery.
#[verifier::opaque]
pub open spec fn pic_from<B: ControlBlock>(
    entry: Late<B>,
    rec: Record<B>,
    carried: Option<u8>,
    left: Option<u8>,
) -> bool {
    rec.apic ==> {
        &&& entry.ok()
        &&& entry.planned.rec == Record { block: entry.planned.rec.block, ..rec }
        &&& carried == entry.carries()
        &&& left == entry.left
    }
}

/// An entry's PIC vectors stay those of its plan (`pic_from`) while only the record's control block
/// changes, as the entry runs.
proof fn lemma_pic_from_block<B: ControlBlock>(
    entry: Late<B>,
    a: Record<B>,
    b: Record<B>,
    carried: Option<u8>,
    left: Option<u8>,
)
    requires
        pic_from(entry, a, carried, left),
        b == (Record { block: b.block, ..a }),
    ensures
        pic_from(entry, b, carried, left),
{
    reveal(pic_from);
}

/// Right before a stage B VP's run ends before the entry that it planned ran anything, for the
/// proofs (T7): the run left the VP as `late` says (`Late::ok`), which is hv-spec's `Exit::Yield`
/// right after the plan's injection (`switch::stage_b::early::lemma_late_b`). Like `untaken`, it
/// only requires, and it does nothing.
pub proof fn yielded<B: ControlBlock>(late: Late<B>)
    requires
        late.ok(),
{
}

/// `yielded`, for a stage A VP: the run left the VP as `late` says (`Late::ok_a`), which is
/// hv-spec's `Exit::Yield` right after the plan's injection (`switch::unplanned::lemma_late_a`).
pub proof fn yielded_a<B: ControlBlock>(late: Late<B>)
    requires
        late.ok_a(),
{
}

/// Right before a VP's run returns the CPU to the root before it planned an entry, or at one of its
/// bounds (`at_bound`), for the proofs (T7): the record `rec` and the run page's PIC vector `pic`
/// are the ones that the run's iteration started with, or would have (`start`, `left`), as the
/// run's start or the last exit's handling left them, PIC mark included, which is hv-spec's
/// `Exit::Yield` from there (`switch::unplanned`). Like `yielded`, it only requires, and it does
/// nothing.
pub proof fn unplanned<B>(start: Record<B>, rec: Record<B>, left: Option<u8>, pic: Option<u8>)
    requires
        rec == start,
        pic == left,
{
}

/// Leaves `redo` as the delivery to redo of record `rec`, marked the PIC's if `pic`, as a run that
/// ends before the entry that it planned from record `planned` ran anything does: `redo` is the
/// plan's injection `inject`, if any, or else the delivery that waited, and the entry changed only
/// the guest's plan and TSC offset (`replanned`). The run then left the VP as `entry` says, a
/// stage B VP's (`yielded`) or a stage A VP's (`yielded_a`). Its own function, so that `run`'s
/// loop doesn't carry the proof.
fn requeue<B: ControlBlock>(
    rec: &mut Record<B>,
    redo: Option<Injection>,
    pic: bool,
    Ghost(entry): Ghost<Late<B>>,
    Ghost(planned): Ghost<Record<B>>,
    Ghost(inject): Ghost<Option<Injection>>,
)
    requires
        *old(rec) == (Record { block: old(rec).block, ..planned }),
        old(rec).block == planned.block || replanned(planned.block.guest(), old(rec).block.guest()),
        redo == match inject {
            Some(i) => Some(i),
            None => planned.redo,
        },
        entry.of(planned, inject, pic),
    ensures
        *final(rec) == (Record { redo, redo_pic: pic, ..*old(rec) }),
{
    rec.redo = redo;
    rec.redo_pic = pic;
    proof {
        reveal(Late::of);
        reveal(replanned);
        if planned.apic {
            lemma_replanned_late(entry, *rec);
            yielded(Late { rec: *rec, ..entry });
        } else {
            lemma_replanned_late_a(entry, *rec);
            yielded_a(Late { rec: *rec, ..entry });
        }
    }
}

/// hv forwards exit `e`, which disposition `d` routes, to the root without changing the VP's state
/// but its delivery to redo (`keep`): `d` returns the CPU to the root, and `e` is no HLT, which hv
/// completes, and no triple fault or unsupported exit, which shut the VP down. A stage B VP's
/// access to its xAPIC page is one too, since `d` returns it to the root, but hv may take it back
/// (`page::page_exit`): hv completes the MOV, or has the VP make it again. If the run then returns,
/// for a receiver that the access woke, or an EOI that the vLAPIC broadcast, `finish_exit` states
/// no `exited` there. Nor does it after a nested fault that the tables no longer cause, from which
/// the run goes on (`went_on`).
pub open spec fn forwarded(d: Disposition, e: Exit) -> bool {
    &&& d is ToRoot
    &&& !(e is Hlt || e is TripleFault || e is Unsupported)
}

/// hv handles an exit that disposition `d` routes without changing the VP's state but its delivery
/// to redo (`keep`), and the run goes on: hv serves an NMI (`Host::nmi`), plans its own events
/// again after one of its windows, or drops an INIT.
pub open spec fn passed(d: Disposition) -> bool {
    d is Nmi || d is Deliver || d is Drop
}

/// What a VP's run left of the VP when it returned the CPU to the root after an exit that it
/// forwards (`forwarded`), for the proofs (T7): the VP's record as the exit left it (`ran`) and as
/// the run returns it (`rec`), the exit's report (`info`), and the delivery that the entry held
/// back (`held`).
pub struct Exited<B> {
    pub ran: Record<B>,
    pub rec: Record<B>,
    pub info: ExitInfo,
    pub held: Option<Injection>,
}

impl<B> Exited<B> {
    /// The run changed only the record's delivery to redo, to the one that the exit cut short, or
    /// else the held one (`spec_keep`), and its PIC mark. So the record holds the VP as hv-spec's
    /// `exit::to_root` leaves it from the registers that the VP ran to the exit with
    /// (`switch::exited::lemma_exited_b`). Opaque, as `Late::ok` is, for the query that states it,
    /// `finish_exit`'s (#2602).
    #[verifier::opaque]
    pub open spec fn ok(self) -> bool {
        self.rec == Record {
            redo: spec_keep(self.info.interrupted, self.held),
            redo_pic: self.rec.redo_pic,
            ..self.ran
        }
    }
}

impl<B: ControlBlock> Exited<B> {
    /// hv-spec's report of the exit, as the backend left it in the control block that ran to the
    /// exit (`ControlBlock::exit_report`), which `Processor::enter` says the exit's report
    /// (`info`) reports (`switch::exited::reports`).
    pub open spec fn report(self) -> Report {
        self.ran.block.exit_report()
    }
}

/// Right before a VP's run returns the CPU to the root after an exit that it forwards, for the
/// proofs (T7): the run left the VP as `exited` says (`Exited::ok`), and the backend reported the
/// exit as hv-spec's report of it (`Exited::report`), which is hv-spec's `exit::to_root`
/// (`switch::exited::lemma_exited_b`), and it's the exit that the entry on `cpu` returned, as
/// `Processor::enter` ensures of it (`returned`). Like `untaken`, it only requires, and it does
/// nothing.
pub proof fn exited<P: Processor>(cpu: P, exited: Exited<P::Block>)
    requires
        exited.ok(),
        reports(exited.info, exited.report()),
        returned(cpu, exited.ran.block, exited.info),
{
}

/// Right before the run goes on after an exit that changed nothing of the VP's state but its
/// delivery to redo, for the proofs (T7): hv passed over the exit (`passed`), or it was a nested
/// fault that the tables no longer cause. The run left the VP as `exited` says (`Exited::ok`), so
/// the record holds the VP as the exit left it, and it's the exit that the backend reported
/// (`Exited::report`) and that the entry on `cpu` returned (`returned`). Like `exited`, it only
/// requires, and it does nothing.
pub proof fn went_on<P: Processor>(cpu: P, exited: Exited<P::Block>)
    requires
        exited.ok(),
        reports(exited.info, exited.report()),
        returned(cpu, exited.ran.block, exited.info),
{
}

/// `handle_exit` forwarded an exit (`forwarded`), or passed over it (`passed`): it changed only the
/// record's delivery to redo, from `ran` to `rec` (`spec_keep`). Opaque, so that `finish_exit`'s
/// query doesn't reason about records' fields (#2602).
#[verifier::opaque]
pub open spec fn redone<B>(
    ran: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
    held: Option<Injection>,
) -> bool {
    rec == Record { redo: spec_keep(info.interrupted, held), ..ran }
}

/// A record that `handle_exit` forwarded or passed over an exit with (`redone`), and that the run
/// then gave only a new PIC mark, is the one that `exited` and `went_on` require.
proof fn lemma_redone<B>(
    ran: Record<B>,
    handled_rec: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
    held: Option<Injection>,
)
    requires
        redone(ran, handled_rec, info, held),
        rec == (Record { redo_pic: rec.redo_pic, ..handled_rec }),
    ensures
        (Exited { ran, rec, info, held }).ok(),
{
    reveal(redone);
    reveal(Exited::ok);
}

/// hv shuts the VP down at exit `e`, which disposition `d` routes: `d` returns the CPU to the root,
/// and `e` is a triple fault, or an exit that hv doesn't support, which hv-virt's `model_exit` maps
/// to hv-spec's `Exit::TripleFault`.
pub open spec fn shuts(d: Disposition, e: Exit) -> bool {
    &&& d is ToRoot
    &&& (e is TripleFault || e is Unsupported)
}

/// Exit `e` of a child stops the machine, for `stop`: a machine check, or nested tables that no
/// processor walks, which are hv's own: a misconfigured entry, or a reserved bit (`Host::malformed`).
pub open spec fn fatal(e: Exit, stop: Stop) -> bool {
    match e {
        Exit::MachineCheck { .. } => stop is MachineCheck,
        Exit::NestedMisconfig { .. } => stop is Reset,
        Exit::NestedFault { reserved, .. } => reserved && stop is Reset,
        _ => false,
    }
}

/// The run may end for `stop` at exit `info`, which `route` returns to the root, and which doesn't
/// shut the VP down: as hv's own return at an external interrupt, which is the CPU's, and at every
/// other with the exit itself, for the VMM. A nested fault may also be `fatal`. A stage B VP's may
/// end the run as hv's own return as well, but only after hv's work for it (`steps::Own`).
pub open spec fn handed(info: ExitInfo, stop: Stop) -> bool {
    match info.exit {
        Exit::ExternalInterrupt => stop is Interrupted,
        Exit::NestedFault { .. } => stop == Stop::Exit(info) || fatal(info.exit, stop),
        _ => stop == Stop::Exit(info),
    }
}

/// Where the run goes after exit `info`, which disposition `d` routes and hv doesn't handle itself,
/// as `r` says (`unserved_exit`): it ends with a shutdown at an exit that shuts the VP down
/// (`shuts`), and for the exit's own reason at any other that `d` returns to the root (`handed`),
/// but perhaps a nested fault, which the partition's tables may no longer cause; it ends where `d`
/// resets the machine, for a machine check or not; and it goes on after an NMI, one of hv's own
/// windows, and an INIT.
pub open spec fn leads(d: Disposition, info: ExitInfo, r: Option<(Stop, bool)>) -> bool {
    match d {
        Disposition::ToRoot => if shuts(d, info.exit) {
            r == Some((Stop::Shutdown, false))
        } else {
            match r {
                Some((stop, _)) => handed(info, stop),
                None => info.exit is NestedFault,
            }
        },
        Disposition::Reset => r matches Some((stop, _)) && stop == if info.exit is MachineCheck {
            Stop::MachineCheck
        } else {
            Stop::Reset
        },
        Disposition::Nmi | Disposition::Deliver | Disposition::Drop => r is None,
        _ => true,
    }
}

impl<B: ControlBlock> Exited<B> {
    /// The run changed the record's delivery to redo, as `ok` says, and its PIC mark, and shut the
    /// VP down: the guest's activity is a shutdown, and nothing else of the record changed. So the
    /// record holds the VP as hv-spec's `exit::to_root` leaves it after a triple fault
    /// (`switch::shut`). Opaque, as `ok` is.
    #[verifier::opaque]
    pub open spec fn shut(self) -> bool {
        &&& self.rec == Record {
            block: self.rec.block,
            redo: spec_keep(self.info.interrupted, self.held),
            redo_pic: self.rec.redo_pic,
            ..self.ran
        }
        &&& self.rec.block.guest() == Guest {
            activity: Activity::Shutdown,
            ..self.ran.block.guest()
        }
    }
}

/// Right before a VP's run returns the CPU to the root after an exit that shuts the VP down, for
/// the proofs (T7): the run left the VP as `exited` says (`Exited::shut`), and the backend reported
/// the exit as `Exited::report`, which is hv-spec's `exit::to_root` after a triple fault
/// (`switch::shut`), and it's the exit that the entry on `cpu` returned (`returned`). Like
/// `exited`, it only requires, and it does nothing.
pub proof fn shut_down<P: Processor>(cpu: P, exited: Exited<P::Block>)
    requires
        exited.shut(),
        reports(exited.info, exited.report()),
        returned(cpu, exited.ran.block, exited.info),
{
}

/// `handle_exit` shut the VP down at an exit (`shuts`): it changed only the record's delivery to
/// redo, from `ran` to `rec` (`spec_keep`), and the guest's activity, to a shutdown. Opaque, as
/// `redone` is.
#[verifier::opaque]
pub open spec fn shut_off<B: ControlBlock>(
    ran: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
    held: Option<Injection>,
) -> bool {
    &&& rec == Record { block: rec.block, redo: spec_keep(info.interrupted, held), ..ran }
    &&& rec.block.guest() == Guest { activity: Activity::Shutdown, ..ran.block.guest() }
}

/// A record that `handle_exit` shut the VP down in (`shut_off`), and that the run then gave only a
/// new PIC mark, is the one that `shut_down` requires.
proof fn lemma_shut_off<B: ControlBlock>(
    ran: Record<B>,
    handled_rec: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
    held: Option<Injection>,
)
    requires
        shut_off(ran, handled_rec, info, held),
        rec == (Record { redo_pic: rec.redo_pic, ..handled_rec }),
    ensures
        (Exited { ran, rec, info, held }).shut(),
{
    reveal(shut_off);
    reveal(Exited::shut);
}

/// hv forwards exit `e`, which disposition `d` routes, once it completed the instruction: a stage A
/// VP's HLT, since `route` has hv handle a stage B VP's (`halt_exit`).
pub open spec fn halts_out(d: Disposition, e: Exit) -> bool {
    d is ToRoot && e is Hlt
}

impl<B: ControlBlock> Exited<B> {
    /// hv completed the VP's HLT (`switch::stage_b::hlt::completes`) from the record that the exit
    /// left, with the delivery to redo that `keep` gives and the run's PIC mark (`Exited::at`), and
    /// changed nothing else. So the record holds the VP as hv-spec's `exit::to_root` leaves it after a
    /// stage A VP's HLT (`switch::exited::lemma_hlt_a`). Opaque, as `ok` is.
    #[verifier::opaque]
    pub open spec fn halted(self) -> bool {
        completes(self.at(), self.rec, self.info.insn_len)
    }
}

/// Right before a stage A VP's run returns the CPU to the root after the VP's HLT, for the proofs
/// (T7): the run left the VP as `exited` says (`Exited::halted`), from a record with the guest that hv
/// keeps a ready block's, whose IA32_DEBUGCTL is 0 (`record::spec::child_guest`), and the backend
/// reported the exit as `Exited::report`, which is hv-spec's `exit::to_root` after a HLT
/// (`switch::exited::lemma_hlt_a`), and it's the exit that the entry on `cpu` returned
/// (`returned`). Like `exited`, it only requires, and it does nothing.
pub proof fn halted_out<P: Processor>(cpu: P, exited: Exited<P::Block>)
    requires
        exited.info.exit is Hlt,
        exited.halted(),
        child_guest(exited.ran),
        reports(exited.info, exited.report()),
        returned(cpu, exited.ran.block, exited.info),
{
}

/// `handle_exit` completed a stage A VP's HLT (`halts_out`), from `ran` to `rec`, as it completes a
/// stage B VP's (`Halting::ok`), and changed nothing else. Opaque, as `redone` is.
#[verifier::opaque]
pub open spec fn halted_off<B: ControlBlock>(
    ran: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
    held: Option<Injection>,
) -> bool {
    (Halting { ran, rec, info, held }).ok()
}

/// A record in which `handle_exit` completed the VP's HLT (`halted_off`), and that the run then gave
/// only a new PIC mark, is the one that `halted_out` requires.
proof fn lemma_halted_off<B: ControlBlock>(
    ran: Record<B>,
    handled_rec: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
    held: Option<Injection>,
)
    requires
        halted_off(ran, handled_rec, info, held),
        rec == (Record { redo_pic: rec.redo_pic, ..handled_rec }),
    ensures
        (Exited { ran, rec, info, held }).halted(),
{
    reveal(halted_off);
    reveal(Exited::halted);
}

/// What a record's view holds besides the VP's registers and pending events (`Record::view`) is the
/// same in records `a` and `b`, and so is the VP's stage: the guest's activity, the CPUID table's
/// entries that the VP sees, and the run page's frames.
pub open spec fn steady<B: ControlBlock>(a: Record<B>, b: Record<B>) -> bool {
    &&& b.apic == a.apic
    &&& b.block.guest().activity == a.block.guest().activity
    &&& b.cpuid_len == a.cpuid_len
    &&& b.cpuid_perm@.value() == a.cpuid_perm@.value()
    &&& b.run_page == a.run_page
}

/// hv serves exit `e`, which disposition `d` routes, of a VP whose record says whether it's a stage
/// B VP's (`apic`), as hv-spec's `exit::handled` has it: `d` handles it, and it's none of a stage B
/// VP's HLT (`halt_exit`) and accesses to its vLAPIC (`vlapic_op`), which take steps of their own.
pub open spec fn serves_itself(apic: bool, d: Disposition, e: Exit) -> bool {
    &&& d is Handle
    &&& !(apic && (e is Hlt || hv_virt::exit::spec::apic_access(e) is Some))
}

/// Exit `e`, which disposition `d` routes, of a child's VP with guest `g`, whose record says
/// whether it's a stage B VP's (`apic`), is one that its block lets it make (hv-virt's
/// `Guest::allows_exit`, `cr_exit_ok`), and one that `d` has hv handle only where hv handles it:
/// an access to an MSR that the vLAPIC takes or that a policy can hold (`spec::handleable`), a
/// stage B VP's HLT, a VMCALL, an exception, a control-register access, CPUID, or an exit that
/// `own::handle` handles (`spec::host_handles`). Opaque, so that `run`'s loop only passes it on
/// (`vmm::lemma_handles`).
#[verifier::opaque]
pub open spec fn handles(g: Guest, apic: bool, d: Disposition, e: Exit) -> bool {
    &&& g.allows_exit(e)
    &&& g.cr_exit_ok(e)
    &&& d is Handle ==> match e {
        Exit::Msr { msr, .. } => (apic && spec_apic_msr(msr)) || spec::handleable(msr),
        Exit::Hlt => apic,
        Exit::Hypercall | Exit::Exception { .. } | Exit::CrAccess { .. } | Exit::Cpuid => true,
        _ => spec::host_handles(e),
    }
}

/// `route` sends exit `e` of a child's VP, a stage B VP's if `apic`, to disposition `d`, whatever the
/// host says of the exit: whether the MSR policy covers it, but for a stage B VP's own MSRs, which its
/// vLAPIC takes (`covers`), whether it's a window that the VMM asked for, and whether hv refuses or
/// serves the call itself. Opaque, as `handles` is.
#[verifier::opaque]
pub open spec fn routed(apic: bool, d: Disposition, e: Exit) -> bool {
    exists|covered: bool, vmm_window: bool, refused: bool|
        {
            &&& d == #[trigger] route(e, false, covered, vmm_window, refused, apic)
            &&& apic && (e matches Exit::Msr { msr, .. } && spec_apic_msr(msr)) ==> covered
        }
}

/// Disposition `d` hands the VMM exit `e`, if it's a window's, exactly where that window is the VMM's,
/// as `vmms` says (`steps::theirs`). hv passes over any other window's exit, which the VMM never sees.
pub open spec fn hands_window(d: Disposition, e: Exit, vmms: bool) -> bool {
    of_window(e) ==> (d is ToRoot <==> vmms)
}

impl<B: ControlBlock> Exited<B> {
    /// The run's handling of the exit kept what the record's view holds besides the VP's registers
    /// (`steady`). So, given the registers that hv-spec's `exit::handled` leaves, the record holds
    /// the VP as that step leaves it, and as `exit::to_root` leaves it after the yield that ends
    /// the run (`switch::served`). Opaque, as `ok` is.
    #[verifier::opaque]
    pub open spec fn served(self) -> bool {
        steady(self.ran, self.rec)
    }
}

/// hv answers exit `e` itself with the registers of an hv-spec step of its own (#2774): CPUID, an
/// access to a synthetic MSR (`synthetic`), and a VMCALL.
pub open spec fn answers(e: Exit) -> bool {
    match e {
        Exit::Cpuid | Exit::Hypercall => true,
        Exit::Msr { msr, .. } => spec::synthetic_msr(msr),
        _ => false,
    }
}

/// hv refused an access, from record `ran` to `rec`, with #GP(0) (`Handled::Raise`): it set
/// RFLAGS.RF and made the fault, with its error code outside real mode, the delivery to redo, and
/// changed nothing else but the PIC mark.
pub open spec fn refused<B: ControlBlock>(ran: Record<B>, rec: Record<B>) -> bool {
    let g = ran.block.guest();
    let kept = if g.reg(Reg::Cr0) & 1 != 0 {
        Some(0u32)
    } else {
        None
    };
    &&& rec == Record {
        block: rec.block,
        redo: Some(Injection::Exception { vector: 13, error_code: kept }),
        redo_pic: rec.redo_pic,
        ..ran
    }
    &&& rec.block.guest() == g.with_reg(Reg::Rflags, g.reg(Reg::Rflags) | RFLAGS_RF)
}

impl<B: ControlBlock> Exited<B> {
    /// The record that the exit left, with the delivery to redo that `keep` gives and the run's
    /// PIC mark: the one whose registers the VP ran to the exit with
    /// (`switch::exited::lemma_held_saved`).
    pub open spec fn at(self) -> Record<B> {
        Record {
            redo: spec_keep(self.info.interrupted, self.held),
            redo_pic: self.rec.redo_pic,
            ..self.ran
        }
    }

    /// The run answered the exit, `len` bytes long, if hv answers it (`answers`), as its handler
    /// does, from `at`, which differs from the record only in its block: CPUID with the results
    /// that the VP's table and registers give (`cpuid_served`), an access to a synthetic MSR from
    /// what hv read of the host, `read` (`synthetic_exit`): an RDMSR with `read`'s value in
    /// EDX:EAX, a WRMSR completed where the partition took its value, and refused otherwise, and a
    /// call whose registers are `served`, the block's with the XMMs that the CPU holds
    /// (`call::spec::of_guest`), with the status and reps of hv-spec's `child_call` of them and of
    /// the input that hv read, `read`'s (`fast::flush_call`). Opaque, as `ok` is.
    #[verifier::opaque]
    pub open spec fn answered(self, served: Option<CallRegs>, read: HostRead) -> bool {
        let (ran, rec, len) = (self.ran, self.rec, self.info.insn_len);
        let g = ran.block.guest();
        let kept = rec == Record { block: rec.block, ..self.at() };
        match self.info.exit {
            Exit::Cpuid => kept && cpuid_served(ran, rec, len),
            Exit::Msr { msr, write } => spec::synthetic_msr(msr) ==> if !write {
                kept && exists|mid: B| #[trigger]
                    spec::msr_answered(ran.block, mid, rec.block, read.value_of(msr), len)
            } else if read.takes(msr) {
                kept && rec.block.guest() == completed(g, len)
            } else {
                refused(ran, rec)
            },
            Exit::Hypercall => served matches Some(r) ==> kept && r == call::spec::of_guest(
                g,
                r.xmm,
            ) && spec::call_returned(r, read.input, ran.block, rec.block, len),
            _ => true,
        }
    }
}

/// A record that `handle_exit` answered an exit in (`Exited::answered`), and that the run then
/// gave only a new PIC mark, still answers it.
proof fn lemma_answered_pic<B: ControlBlock>(
    ran: Record<B>,
    handled_rec: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
    held: Option<Injection>,
    served: Option<CallRegs>,
    read: HostRead,
)
    requires
        (Exited { ran, rec: handled_rec, info, held }).answered(served, read),
        rec == (Record { redo_pic: rec.redo_pic, ..handled_rec }),
    ensures
        (Exited { ran, rec, info, held }).answered(served, read),
{
    reveal(Exited::answered);
}

/// Right after a VP's run served an exit itself (`serves_itself`), and before the VP runs again or
/// the run yields the CPU to the root, for the proofs (T7): the run left the VP as `exited` says
/// (`Exited::served`), which is hv-spec's `exit::handled` (`switch::served`), and answered an exit
/// that hv answers as its handler does, with the call registers `calls` and what hv read of the
/// host for a synthetic MSR, `read` (`Exited::answered`), which is the exit's own step
/// (`switch::answered`), where the backend reported the exit as `Exited::report`, which describes
/// the exit as hv-spec reads it (hv-virt's `Exit::described`). The VP ran to
/// the exit with the guest that hv keeps a ready block's (`record::spec::child_guest`), which
/// `switch::answered` and `switch::msr_exit` read, and that `record::spec::determined` and
/// `child_exits` say. An exception that the run served it injected (`Exited::injected`), which
/// `switch::reflected` proves hv-spec's `reflect::reflected`, and any other exit it handled as its
/// handler does, on CPUs that have SYSCFG if `syscfg`, as the host's backend has it
/// (`Exited::effected`). The CPUs have the XSAVE components that the VP's limits enable
/// (`features_hosted`), and those limits are its CPUID table's (`vps::policy::spec::limits_ok`), as
/// the parked record's that the dispatch ran were (`record::Record::parkable`): the run keeps both,
/// which `switch::effected` reads. Like `exited`, it only requires, and it does nothing.
pub proof fn handled_itself<B: ControlBlock>(served: Served<B>)
    requires
        served.ok(),
{
}

/// An exit that a VP's run served itself, for the proofs (T7): the VP's record as the exit left it
/// and as the run left it (`exited`), the call registers of a VMCALL that hv served (`calls`), what
/// hv read of the host for a synthetic MSR (`read`), and whether the CPUs have SYSCFG (`syscfg`).
pub struct Served<B> {
    pub exited: Exited<B>,
    pub calls: Option<CallRegs>,
    pub read: HostRead,
    pub syscfg: bool,
}

impl<B: ControlBlock> Served<B> {
    /// What the run says of the exit, as `handled_itself` has it.
    pub open spec fn ok(self) -> bool {
        let e = self.exited;
        &&& e.served()
        &&& reports(e.info, e.report())
        &&& e.info.exit.described(e.report())
        &&& answers(e.info.exit) ==> e.answered(self.calls, self.read)
        &&& !(e.info.exit is Exception) ==> e.effected(self.calls, self.read, self.syscfg)
        &&& e.info.exit is Exception ==> e.injected()
        &&& child_guest(e.ran)
        &&& determined(e.ran.block.guest(), B::spec_fixed())
        &&& child_exits(e.ran.block.guest())
        &&& features_hosted(e.ran)
        &&& limits_ok(e.ran.table(), e.ran.limits)
    }
}

/// `handle_exit` shut the VP down, from record `ran` to `rec`, where the exception of exit `info`,
/// which it reflects, and the delivery that the exit cut short shut the VP down together
/// (`Reflection::Shutdown`, from hv-virt's `reflect::combine`). hv cleared the record's delivery
/// to redo and set the guest's activity to a shutdown, and changed nothing else but the delivery's
/// PIC mark, which the run sets afterwards (`finish_exit`). Opaque, as `redone` is.
#[verifier::opaque]
pub open spec fn reflected_off<B: ControlBlock>(
    ran: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
) -> bool {
    &&& info.exit matches Exit::Exception { vector, .. } && hv_virt::reflect::combine(
        info.interrupted,
        vector,
    ) is Shutdown
    &&& rec == Record { block: rec.block, redo: None, redo_pic: rec.redo_pic, ..ran }
    &&& rec.block.guest() == Guest { activity: Activity::Shutdown, ..ran.block.guest() }
}

impl<B: ControlBlock> Exited<B> {
    /// The run shut the VP down where an exception that it reflects shuts the VP down, as
    /// `reflected_off` says. So the record holds the VP as hv-spec's `exit::handled` leaves it,
    /// which `switch::reflect_exit` proves of its registers, and then as `exit::to_root` leaves it
    /// after a triple fault that cuts nothing short (`switch::reflected`). Opaque, as `ok` is.
    #[verifier::opaque]
    pub open spec fn reflected(self) -> bool {
        reflected_off(self.ran, self.rec, self.info)
    }
}

/// A record that `handle_exit` shut the VP down in where an exception that it reflects shuts the VP
/// down (`reflected_off`), and that the run then gave only a new PIC mark, is the one that
/// `reflected_shut` requires.
proof fn lemma_reflected_off<B: ControlBlock>(
    ran: Record<B>,
    handled_rec: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
    held: Option<Injection>,
)
    requires
        reflected_off(ran, handled_rec, info),
        rec == (Record { redo_pic: rec.redo_pic, ..handled_rec }),
    ensures
        (Exited { ran, rec, info, held }).reflected(),
{
    reveal(reflected_off);
    reveal(Exited::reflected);
}

/// Right before a VP's run returns the CPU to the root where an exception that hv reflects shuts
/// the VP down (`Reflection::Shutdown`), for the proofs (T7): the run left the VP as `exited` says
/// (`Exited::reflected`), and the backend reported the exit as `Exited::report`, which is hv-spec's
/// `exit::handled` and then `exit::to_root` after a triple fault (`switch::reflected`). Like
/// `exited`, it only requires, and it does nothing.
pub proof fn reflected_shut<B: ControlBlock>(exited: Exited<B>)
    requires
        exited.reflected(),
        reports(exited.info, exited.report()),
        exited.info.exit.described(exited.report()),
{
}

/// The state of guest `g` that delivering an exception records (`recorded_by`).
pub open spec fn recorded_of(g: Guest) -> Recorded {
    Recorded {
        rflags: g.reg(Reg::Rflags),
        dr6: g.reg(Reg::Dr6),
        dr7: g.reg(Reg::Dr7),
        cr2: g.reg(Reg::Cr2),
    }
}

/// Guest `g` with `r` recorded in it, as delivering an exception records it (`record`).
pub open spec fn with_recorded(g: Guest, r: Recorded) -> Guest {
    g.with_reg(Reg::Rflags, r.rflags).with_reg(Reg::Dr6, r.dr6).with_reg(Reg::Dr7, r.dr7).with_reg(
        Reg::Cr2,
        r.cr2,
    )
}

/// `handle_exit` injected the exception of exit `info`, which it reflects, from record `ran` to
/// `rec` (`Reflection::Inject`, from hv-virt's `reflect::reflection` of the state that `ran`'s
/// guest records): hv recorded the reflection's state in the guest, made its injection the
/// record's delivery to redo, and changed nothing else but the delivery's PIC mark, which the run
/// sets afterwards (`finish_exit`). Opaque, as `reflected_off` is.
#[verifier::opaque]
pub open spec fn reflected_on<B: ControlBlock>(
    ran: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
) -> bool {
    &&& info.exit is Exception
    &&& reflection(info, recorded_of(ran.block.guest()), false) matches Reflection::Inject {
        now,
        recorded,
        ..
    } && rec == Record { block: rec.block, redo: Some(now), redo_pic: rec.redo_pic, ..ran }
        && rec.block.guest() == with_recorded(ran.block.guest(), recorded)
}

impl<B: ControlBlock> Exited<B> {
    /// The run injected an exception that it reflects, as `reflected_on` says. So the record holds
    /// the registers that hv-spec's `exit::handled` leaves (`switch::reflect_exit`), as
    /// `switch::served` takes them. Opaque, as `ok` is.
    #[verifier::opaque]
    pub open spec fn injected(self) -> bool {
        reflected_on(self.ran, self.rec, self.info)
    }
}

/// A record that `handle_exit` injected an exception that it reflects in (`reflected_on`), and
/// that the run then gave only a new PIC mark, still has it injected.
proof fn lemma_reflected_on<B: ControlBlock>(
    ran: Record<B>,
    handled_rec: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
    held: Option<Injection>,
)
    requires
        reflected_on(ran, handled_rec, info),
        rec == (Record { redo_pic: rec.redo_pic, ..handled_rec }),
    ensures
        (Exited { ran, rec, info, held }).injected(),
{
    reveal(reflected_on);
    reveal(Exited::injected);
}

/// What a stage B VP's run left of the VP once hv completed its HLT, right before hv decides the
/// halt (`halt_exit`), for the proofs (T7): the VP's record as the exit left it (`ran`) and once hv
/// completed the HLT (`rec`), the exit's report (`info`), and the delivery that the entry held back
/// (`held`).
pub struct Halting<B> {
    pub ran: Record<B>,
    pub rec: Record<B>,
    pub info: ExitInfo,
    pub held: Option<Injection>,
}

impl<B: ControlBlock> Halting<B> {
    /// The record that the VP halts from: the one that the exit left, with the delivery to redo
    /// that the exit cut short, or else the held one (`spec_keep`).
    pub open spec fn kept(self) -> Record<B> {
        Record { redo: spec_keep(self.info.interrupted, self.held), ..self.ran }
    }

    /// hv completed the HLT from the kept record, and changed nothing else
    /// (`switch::stage_b::hlt::completes`). So the record holds the VP as hv-spec's `exit::hlt_vp`
    /// halts it, hv's decision, which reads it, is the model's, and the run leaves the VP as the
    /// model's `Exit::StageBHlt` does (`switch::stage_b::halted::lemma_halted_b`).
    pub open spec fn ok(self) -> bool {
        completes(self.kept(), self.rec, self.info.insn_len)
    }

    /// hv-spec's report of the HLT's exit, as `Exited::report` is.
    pub open spec fn report(self) -> Report {
        self.ran.block.exit_report()
    }
}

/// Right before hv decides a stage B VP's halt at its HLT, for the proofs (T7): the run left the VP
/// as `halting` says (`Halting::ok`), and the backend reported the exit as `Halting::report`, which
/// is hv-spec's `exit::hlt_vp` (`switch::stage_b::halted::lemma_halted_b`). The VP ran to the exit
/// with the guest that hv keeps a ready block's (`record::spec::child_guest`), whose IA32_DEBUGCTL
/// is 0. Like `untaken`, it only requires, and it does nothing.
pub proof fn halting<B: ControlBlock>(halting: Halting<B>)
    requires
        halting.ok(),
        reports(halting.info, halting.report()),
        halting.info.exit.described(halting.report()),
        child_guest(halting.ran),
{
}

/// What hv did with an exit that it handles itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Handled {
    /// hv completed the exit: the VP continues.
    Done,
    /// hv completed a write that turned paging on or off (`exits::mov_to_cr0`), or one of CR4
    /// (`exits::mov_to_cr4`): the run drops the VP's guest-linear translations before its next
    /// entry, as the processor does, and the VP continues.
    Paging,
    /// hv raises this fault at the instruction, as for a VMX instruction (#UD), with RFLAGS.RF set
    /// as delivering a fault sets it. Its error code is the one that it pushes in protected mode;
    /// in real mode, the run drops it.
    Raise { vector: u8, error_code: Option<u32> },
    /// The exit needs the VMM after all.
    Vmm,
}

/// The APIC bus of one dispatch: the directory that holds the sender, its location, the CPU that
/// runs the dispatch, and the notification for a receiver observed running on a different CPU. The
/// dispatch holds the slot that the bus names (`slot`), so the sender is the VP that it runs, and
/// the run serves that slot's APIC side. Its fields are private, and nothing outside this module
/// reads them: the dispatch and its run reach the side, and send the VP's ICRs, only through the
/// bus that the dispatch checked against its claim on the slot (`HeldBus`), so that verified code
/// can't name another slot's side, or another partition, for them.
pub struct ApicBus<'a, R, M: Records<R>, K: Kick> {
    directory: &'a Directory<R, M>,
    partition: u64,
    vp: u8,
    cpu: u64,
    kicks: &'a K,
}

impl<'a, R, M: Records<R>, K: Kick> ApicBus<'a, R, M, K> {
    /// The directory that holds the sender.
    pub closed spec fn directory(&self) -> Directory<R, M> {
        *self.directory
    }

    /// The sender's partition.
    pub closed spec fn partition(&self) -> u64 {
        self.partition
    }

    /// The sender's index in its partition.
    pub closed spec fn vp(&self) -> u8 {
        self.vp
    }

    /// The sender, the VP that the dispatch runs.
    pub open spec fn sender(&self) -> VpRef {
        VpRef { partition: self.partition() as nat, index: self.vp() as nat }
    }

    /// The CPU that runs the dispatch.
    pub closed spec fn cpu(&self) -> u64 {
        self.cpu
    }

    /// The bus of VP `vp` of partition `partition` in `directory`, for a dispatch on CPU `cpu`
    /// that notifies a receiver running on another CPU through `kicks`.
    pub fn new(
        directory: &'a Directory<R, M>,
        partition: u64,
        vp: u8,
        cpu: u64,
        kicks: &'a K,
    ) -> (b: Self)
        ensures
            b.directory() == *directory,
            b.partition() == partition,
            b.vp() == vp,
            b.cpu() == cpu,
    {
        ApicBus { directory, partition, vp, cpu, kicks }
    }

    /// The slot of the bus's VP, which its dispatch holds, with the slot's key.
    pub fn slot(&self) -> (r: (&'a Slot<R, M>, u64))
        requires
            self.wf(),
        ensures
            r.0.key() == r.1,
            r.1 == self.key(),
            vp_of(r.1 as nat) == self.sender(),
            r.0.cpus() == self.directory().cpus(),
            r.0.apic_id() == self.directory().history_id(self.partition() as nat, self.vp() as nat),
            r.0.instance_id() == self.directory().run_id(self.partition() as nat, self.vp() as nat),
            r.0.events_id() == self.directory().events_id(
                self.partition() as nat,
                self.vp() as nat,
            ),
            r.0.tag() == self.directory().tag(self.partition() as nat, self.vp() as nat),
    {
        proof {
            lemma_vp_of(self.partition as nat, self.vp as nat);
        }
        (
            self.directory.slot(self.partition, self.vp as u64),
            self.directory.key(self.partition, self.vp as u64),
        )
    }

    /// The sender's APIC side and its history, from the same directory used to resolve its ICR
    /// (`HeldBus::side`).
    fn local(&self) -> (r: (&'a RwLock<LocalCell, LocalPred>, Tracked<&'a LocalHistory::Instance>))
        requires
            self.wf(),
        ensures
            r.0.pred().inst == r.1@.id(),
            r.1@.id() == self.directory().history_id(self.partition() as nat, self.vp() as nat),
    {
        self.directory.slot(self.partition, self.vp as u64).local()
    }

    /// Sends `icr`, the sender's completed ICR, of its x2APIC interface if `x2apic` and of its
    /// xAPIC page otherwise, within its partition (`HeldBus::send_ipi`), with the last entry of the
    /// sender's side that the send's holds found or wrote, if any.
    fn send_ipi(&self, icr: u64, x2apic: bool) -> (r: (
        Option<WakeSet>,
        Ghost<Trace>,
        Tracked<Option<LocalHistory::history>>,
    ))
        requires
            self.wf(),
        ensures
            self.directory().sent(
                self.partition(),
                self.vp(),
                icr,
                x2apic,
                crate::directory::ipi::spec::reported(r.0),
                r.1@,
            ),
            r.0 is Some <==> crate::directory::ipi::spec::reported(r.0).contains(true),
            r.2@ matches Some(e) ==> e.instance_id() == self.directory().history_id(
                self.partition() as nat,
                self.vp() as nat,
            ),
    {
        self.directory.send_ipi(self.partition, self.vp, self.cpu, icr, x2apic, self.kicks)
    }

    /// Reads and clears the sender's stale mark (`HeldBus::take_stale`).
    fn take_stale(&self) -> bool
        requires
            self.wf(),
    {
        self.directory.take_stale(self.partition, self.vp as u64)
    }

    /// Whether the sender has a stale mark, which stays (`HeldBus::is_stale`).
    fn is_stale(&self) -> bool
        requires
            self.wf(),
    {
        self.directory.is_stale(self.partition, self.vp as u64)
    }

    /// Flushes the VPs of `targets` in the sender's partition, for the sender (`HeldBus::flush`).
    fn flush(&self, targets: &[u64; VP_WORDS])
        requires
            self.wf(),
    {
        self.directory.flush(self.partition, self.vp as u64, self.cpu, targets, self.kicks);
    }

    /// Ends the sender's flush (`HeldBus::finish_flush`).
    fn finish_flush(&self) -> bool
        requires
            self.wf(),
    {
        self.directory.finish_flush(self.partition, self.vp as u64)
    }

    /// The sender's index in its partition (`HeldBus::vp`).
    fn index(&self) -> (r: u8)
        ensures
            r == self.vp(),
    {
        self.vp
    }

    /// The sender's partition (`HeldBus::partition`).
    fn child(&self) -> (r: u64)
        ensures
            r == self.partition(),
    {
        self.partition
    }
}

/// What a child's run needs from hv besides the processor: the VMM's inputs for the dispatch, the
/// state that hv switches in software, the VP's asserted events and the windows that its VMM
/// asked for, the CPU's translations of its partition, hv's cross-CPU requests, the CPU state that
/// the exits that hv handles itself load (`own::handle`): XCR0, IA32_XSS, and IBPB, and where hv's
/// exit statistics and watchdog learn of each entry and exit.
///
/// As a `RawReader`, and a `fetch::Port`, it's the guest-physical memory of the dispatch's
/// partition, as hv reads it at the nested root that the VP's control block holds, from which the
/// run fetches the instruction of an exit that it decodes itself (`fetch::fetch_on`): only outside
/// the host's own walks of the partition's tables, such as `spurious`' and `read_input`'s.
pub trait Host<B: ControlBlock>: fetch::Port {
    /// Where hv keeps the VP directory's records, which the dispatch's APIC bus names, with hv's
    /// CPUs, whose CPUID results and XSAVE layout the run's CPUID answer reads (`cpuid_exit`).
    type Memory: Records<Record<B>> + Blocks<B>;

    /// The notification of the APIC bus of the dispatch, for a receiver that runs on another CPU.
    type Kicks: Kick;

    /// Reads the VMM's inputs for this dispatch of the VP of record `rec`, which the dispatch
    /// holds, from the VP's run page, once each: the register-page fields that the VMM changed, and
    /// the event that it asks hv to inject (`Inputs::event`). None if an input is invalid. Whether
    /// the VP can hold the fields' values is the dispatch's own check (`dispatch::values_ok`).
    fn inputs(&mut self, rec: &Record<B>) -> Option<Inputs>;

    /// The dispatch took the inputs that `inputs` returned into the VP's record, for a run: the
    /// host clears the register page's dirty bits. The run page's injection stays, which `ended`
    /// writes. The dispatch calls it only through `dispatch::took_inputs`, which records the call
    /// for the proofs of a refusal (`unchanged`); a direct call would escape them.
    fn took(&mut self);

    /// Switches the CPU to the state of the VP of record `rec` that hv switches in software,
    /// saving the root's, before the VP's first entry of the dispatch. The record's XSAVE state is
    /// one that the CPUs load (`vps::xsave::spec::xstate_ok`), for components that they support
    /// (`features_hosted`), as every parked record's is (`Record::parkable`), and its values of
    /// `switch::SWITCHED_MSRS`, which the host loads with WRMSR, are ones that the CPUs, with
    /// rules `rules`, take (`dispatch::spec::msrs_take`), as DispatchVp's checks found them
    /// (`dispatch::invalid`). Where the backend's world switch loads some of
    /// `switch::SWITCHED_MSRS` from the VP's control block (SVM's VMLOAD: the SYSCALL MSRs and
    /// KernelGsBase), it writes the record's values there. Of hv-virt's view of the block, that
    /// changes only those (`Guest::syscall`), and nothing else of the record changes.
    ///
    /// The CPU, which held `regs` in the registers that hv switches itself, then holds the VP's in each
    /// that hv has to switch for this backend (`switch::held::switched_in`), and the host keeps the root's
    /// for `leave`, in the one place that it has for it, as `root` says.
    fn enter(
        &mut self,
        rec: &mut Record<B>,
        rules: Ghost<MsrRules>,
        regs: &mut Tracked<Held>,
        root: &mut Tracked<RootHeld>,
    )
        requires
            old(root)@.root() is None,
            xstate_ok(*old(rec)),
            features_hosted(*old(rec)),
            msrs_take(*old(rec), rules@),
        ensures
            *final(rec) == (Record { block: final(rec).block, ..*old(rec) }),
            final(rec).block.guest() == (Guest {
                syscall: final(rec).block.guest().syscall,
                ..old(rec).block.guest()
            }),
            final(rec).block.placement() == old(rec).block.placement(),
            old(rec).block.canonical() ==> final(rec).block.canonical(),
            forall|c: Caps| #[trigger] final(rec).block.filter_ok(c) == old(rec).block.filter_ok(c),
            switched_in(*old(rec), *final(rec), final(regs)@),
            final(root)@.root() == Some(old(regs)@),
    ;

    /// Saves the state of the VP of record `rec` that hv switches in software, and switches the
    /// CPU back to the root's, after the VP's last exit of the dispatch. It changes only the
    /// record's values of `switch::SWITCHED_MSRS` and what its XSAVE area holds.
    ///
    /// The record then has what the CPU held, `regs`, in the registers that hv has to switch for
    /// this backend (`switch::held::stands`). It has the VP's XCR0 and IA32_XSS already, since the
    /// CPU holds the record's (`Switched::current`), so the host takes neither from it. And the CPU
    /// holds in these registers what the host kept in `enter`, as `root` said.
    fn leave(&mut self, rec: &mut Record<B>, regs: &mut Tracked<Held>, root: &mut Tracked<RootHeld>)
        requires
            old(root)@.root() is Some,
            Switched::of(old(regs)@, *old(rec)).current(),
        ensures
            *final(rec) == (Record {
                msrs: final(rec).msrs,
                xsave_perm: final(rec).xsave_perm,
                ..*old(rec)
            }),
            final(rec).keeps_areas(*old(rec)),
            stands(*final(rec), old(regs)@),
            given_back::<B>(old(root)@.root()->Some_0, final(regs)@),
            final(root)@.root() is None,
    ;

    /// Writes the register page and the exit message's registers from the record `rec` of a stage
    /// B VP whose dispatch doesn't wake it, as `leave` does once it switched back, but without the
    /// switch: hv never switched the VP's state in (`enter`), since the VP never enters, so its
    /// record still holds all of it, and the CPU still holds the root's.
    fn publish(&mut self, rec: &Record<B>);

    /// Ends a dispatch that hv refused once it held the VP, before it parks the VP again (one that
    /// shut down goes back to the caller instead): what the VMM learns of the refusal goes out
    /// while the dispatch holds the VP, since a partition call may delete a parked VP, and with it
    /// what the VP held, such as its VMM's page for the run. A refused dispatch took nothing from
    /// the run page, whose injection stays.
    fn refused(&mut self);

    /// Ends a dispatch whose run stopped for `stop`, as `refused` does: before hv parks the VP
    /// again, or hands it back shut down. The run page's injection becomes the PIC's vector `pic`,
    /// which a stage B VP's run left there untaken, or none: the dispatch took every other event
    /// that it asked for. Its deadline becomes `deadline`: a stage B VP's timer's, in the root's
    /// TSC (`apic::timer::deadline`), and 0 for a stage A VP. Its wake set becomes `wake`: the
    /// partition's VPs that the run gave an event while they were halted or waited for a SIPI,
    /// which `hvdrv` wakes on an interrupted return or a shutdown that superseded it.
    fn ended(&mut self, stop: Stop, pic: Option<u8>, deadline: u64, wake: WakeSet)
        requires
            stop is Interrupted || stop is Shutdown || forall|i: int|
                0 <= i < 32 ==> #[trigger] wake.0@[i] == 0,
    ;

    /// The windows that the VP's VMM asked for, which the dispatch reads for its own decisions
    /// (`dispatch::latch`).
    fn windows(&self) -> Windows;

    /// The windows that the VP's VMM asked for, as `windows` returns them, for an entry's plan, which
    /// opens them (`steps::opens`). The run's log takes the read, with them.
    fn asked(&self, calls: &mut Tracked<Calls>) -> (w: Windows)
        ensures
            final(calls)@.made() == old(calls)@.made().push(Call::Windows(w)),
    ;

    /// Before an entry of `block`, the VP's control block, whose nested root is `root`, on the CPU
    /// that the run is on, whose slot for its checks is `checks`: makes the CPU's cached translations of
    /// the VP's partition, `p`, current, as the shootdown protocol requires. The CPU takes `root` as
    /// the partition's, the root whose translations its flushes of the partition drop, and it is the
    /// root of `p`'s own tables, as `own` says (T1, T4). Returns the token of that check, which the
    /// entry uses up (`Processor::enter`), or none if the partition is closing. The token keeps the
    /// slot borrowed, so the CPU makes no other check before it's used or dropped. A check that gives a
    /// token adds itself to the run's log, `calls`.
    fn refresh<'a>(
        &mut self,
        p: u64,
        root: u64,
        block: Ghost<B>,
        own: Tracked<&NestedRoot>,
        checks: &'a mut CheckSlot,
        calls: &mut Tracked<Calls>,
    ) -> (check: Option<Tracked<Refreshed<'a>>>)
        requires
            root == block@.guest().nested_root,
            own@.partition() == p,
            own@.root() == root,
        ensures
            *final(checks) == *old(checks),
            check matches Some(c) ==> c@.root() == root && c@.cpu() == old(checks).cpu(),
            final(calls)@.made() == if check is Some {
                old(calls)@.made().push(Call::Refresh)
            } else {
                old(calls)@.made()
            },
    ;

    /// The partition's TSC offset now: what its VPs read as their TSC, less the host's. A call may
    /// set it while the VP runs, through any of the partition's VPs, so the run loads it before
    /// each entry.
    fn tsc_offset(&self) -> u64;

    /// The root's TSC now: a VP's TSC less its partition's offset (`tsc_offset`). A stage B VP's
    /// timer expires at a deadline in the VP's TSC, which the run page reports in the root's, or at
    /// the end of a count, by a clock that follows the root's (`apic::Local::clock`).
    fn tsc(&self) -> u64;

    /// The TSC's frequency in Hz, which hv calibrated at boot and its discovery leaf 4000_0005h
    /// reports (hv-spec's `Platform::tsc_frequency`), at which every VP's TSC counts too. It never
    /// changes once hv runs partitions.
    spec fn frequency(&self) -> u64;

    /// The TSC's frequency, `frequency`.
    fn tsc_frequency(&self) -> (hz: u64)
        ensures
            hz == self.frequency(),
    ;

    /// Whether another hypervisor runs hv, where each exit costs many times as much: hv then spaces
    /// out a periodic timer's interrupts more (`apic::timer::floor`).
    fn nested(&self) -> bool;

    /// For a stage B VP: the run page's `armed`, as `inputs` read it, once per dispatch: the root's
    /// TSC at which hvdrv's timer for the VP is armed, 0 for none, and `u64::MAX` for a deadline
    /// beyond the TSC's reach, which hvdrv takes as armed with no timer.
    fn armed(&self) -> u64;

    /// Right before each entry, as the CPU goes back to the partition: for hv's watchdog. It adds
    /// itself to the run's log, `calls`.
    fn entering(&mut self, calls: &mut Tracked<Calls>)
        ensures
            final(calls)@.made() == old(calls)@.made().push(Call::Entering),
    ;

    /// Right before each entry, for the proofs (T5): the run planned the entry from `planned`,
    /// which meets hv-virt's `lemma_plan_injects_first`'s premises at the VP's level
    /// (`Planned::ok`). It states what the run proves at each entry, and does nothing.
    proof fn planned(&self, planned: Planned<B>)
        requires
            planned.ok(),
    {
    }

    /// Right before each entry of a stage B VP, for the proofs (T5): the run planned the entry
    /// from `planned`, which meets hv-virt's `lemma_plan_injects_first_b`'s premises at the VP's
    /// level, through `switch::stage_b` (`PlannedB::ok`). It does nothing.
    proof fn planned_b(&self, planned: PlannedB<B>)
        requires
            planned.ok(),
    {
    }

    /// Right after each decision for a stage B VP that halted, or waits for a SIPI, for the proofs
    /// (T5): hv decided as `decided` says, which is hv-spec's decision for the VP's model
    /// (`Decided::ok`). It does nothing.
    proof fn decided(&self, decided: Decided<B>)
        requires
            decided.ok(),
    {
    }

    /// Right after a stage B VP's dispatch applied the VP's latched INIT and SIPI, in the hold of
    /// its lock in which it decides, for the proofs (T5): the dispatch applied them as `latched`
    /// says, which is hv-spec's application for the VP's model (`Latched::ok`), whether or not the
    /// state that they give passes the entry checks. It does nothing.
    proof fn latched(&self, latched: Latched<B>)
        requires
            latched.ok(),
    {
    }

    /// Right before a dispatch that refused the VP that it held ends (`refused`), for the proofs
    /// (T5): the refusal left the VP as `refused` says, unchanged (`Refused::ok`). It does nothing.
    proof fn unchanged(&self, refused: Refused<B>)
        requires
            refused.ok(),
    {
    }

    /// Right before `leave`, or `publish` for a VP that sleeps, in every dispatch that runs the VP
    /// or lets it sleep, for the proofs (T5): the VP's record, as `leave` or `publish` takes it to
    /// write the register page and the exit message, holds as its CR8 a stage B VP's TPR's class,
    /// as hv-spec derives the VP's CR8 from the APIC side that the dispatch read (`Shown::ok`). It
    /// does nothing. `Shown::ok` orders that read after the dispatch's holds of the side before it,
    /// its latch hold and its run's, by its entry's key: it's the key of the last entry that they
    /// found or wrote (`Shown::last`), or a later one. So a dispatch that read the TPR's class
    /// before its run wouldn't verify. That `last` is the run's own last entry rests on the code
    /// that threads it, the dispatch's and its run's, as the record that the dispatch hands the
    /// hook does.
    proof fn shown(&self, shown: Shown<B>)
        requires
            shown.ok(),
    {
    }

    /// Right after `leave` or `publish`, in every dispatch that runs the VP or lets it sleep, for
    /// the proofs (T5): the dispatch wrote a stage B VP's APIC side then exactly when the VP shut
    /// down, in the run or at the XSAVE area's check after it, so that the VP isn't halted
    /// (`Unhalted::ok`). It does nothing.
    proof fn unhalted(&self, unhalted: Unhalted<B>)
        requires
            unhalted.ok(),
    {
    }

    /// After each exit `info` that reached the processor, as the CPU comes back to hv for the
    /// partition: for hv's exit statistics, which count it at the index that the backend gives it,
    /// and for its watchdog. An entry that the gate held back (`Exit::Gated`) never left hv. It adds
    /// itself to the run's log, `calls`.
    fn exited(&mut self, info: &ExitInfo, calls: &mut Tracked<Calls>)
        ensures
            final(calls)@.made() == old(calls)@.made().push(Call::Exited),
    ;

    /// After an NMI's exit, whether the backend reported it as one or gave it up
    /// (`Processor::given_up`), serves hv's cross-CPU requests, and pends an NMI that no request
    /// explains for the root. It adds itself to the run's log, `calls`.
    fn nmi(&mut self, calls: &mut Tracked<Calls>)
        ensures
            final(calls)@.made() == old(calls)@.made().push(Call::Nmi),
    ;

    /// Before each plan, opens the CPU's entry gate if a kick closed it, and then looks whether hv
    /// owes the root anything on this CPU: an NMI, or an INIT or a SIPI for its vCPU
    /// (`signal::window`'s `Clear` and `Look`). True if it owes nothing, so that the VP may enter,
    /// and then it adds itself to the run's log, `calls`, which asks for that before each entry's
    /// check and plan (`steps::looked`). Otherwise the run ends, and the root's run loop takes what
    /// it's owed. A wrong answer would only make the root wait, so no theorem needs one.
    fn reopen(&mut self, calls: &mut Tracked<Calls>) -> (r: bool)
        ensures
            final(calls)@.made() == if r {
                old(calls)@.made().push(Call::Reopen)
            } else {
                old(calls)@.made()
            },
    ;

    /// The partition's MSR policy covers `msr`: hv handles its accesses, rather than the VMM. Only
    /// an MSR that a policy can hold is covered (`spec::handleable`). The run's log, `calls`, takes
    /// the answer.
    fn covered(&self, msr: u32, calls: &mut Tracked<Calls>) -> (r: bool)
        ensures
            r ==> spec::handleable(msr),
            final(calls)@.made() == old(calls)@.made().push(Call::Covered(msr, r)),
    ;

    /// Whether the CPUs that run children have AMD's SYSCFG (C001_0010h), as AMD's and Hygon's do,
    /// on which hv runs children under SVM: a child then reads it as 0 where hv answers it
    /// (`mtrr::access`): exactly where hv's processors run under SVM (`Blocks::backend`). It never
    /// changes once hv runs partitions.
    fn syscfg(&self) -> (r: bool)
        ensures
            r == (<Self::Memory as Blocks<B>>::backend() == Backend::Svm),
    ;

    /// The value of the synthetic MSR `msr` that places a page, `MSR_GUEST_OS_ID`,
    /// `MSR_HYPERCALL`, or `MSR_REFERENCE_TSC`, of the VP's partition, as the VP directory's mirror
    /// holds it, which the run reads without the partition table's lock. A write stores the mirror
    /// last of its locked steps (`page_msr`), after the page, and a read retries while a write
    /// stores the partition's words (hv-vp's `Directory`), so it sees the MSRs as one write left
    /// them: the old values, or the new ones with the page written. The run's log, `calls`, takes
    /// the value.
    fn page_read(&self, msr: u32, calls: &mut Tracked<Calls>) -> (v: u64)
        ensures
            final(calls)@.made() == old(calls)@.made().push(Call::Page(msr, v)),
    ;

    /// A WRMSR of `value` to the synthetic MSR `msr` that places a page, `MSR_GUEST_OS_ID`,
    /// `MSR_HYPERCALL`, or `MSR_REFERENCE_TSC`, by the VP, whose partition's MSR policy covers it:
    /// whether the partition takes `value`, as the partition table decides under its lock
    /// (hv-partition's `Partitions::write_page_msr`), which writes the page, then the partition's
    /// MSRs, and their mirror last, before it releases the lock. The run calls it only from its
    /// handling of that WRMSR's exit (`page_access`): outside `shootdown::withheld`, holding no
    /// other lock, with NMIs deliverable: under VMX after the exit, and, once SVM's wiring comes,
    /// under SVM after STGI. It changes nothing of the VP's.
    fn page_msr(&mut self, msr: u32, value: u64) -> bool;

    /// The partition's nested tables now allow an access with rights `access` at `gpa`, which
    /// they refused: they changed meanwhile, as widening a large page's rights does entry by
    /// entry. The VP then just runs again.
    fn spurious(&mut self, gpa: u64, access: Rights) -> bool;

    /// An entry on the walk of `gpa` through the partition's nested tables sets a reserved bit, so
    /// hv's own tables explain a fault that the processor reports with one (`Exit::NestedFault`'s
    /// `reserved`), which hv's proofs rule out. If none does, the processor refuses `gpa` itself,
    /// and the VMM takes the fault as one at an address that nothing maps, whatever the tables hold
    /// there: the VP, run again, would only fault again.
    fn malformed(&mut self, gpa: u64) -> bool;

    /// The partition's hypercall policy lists call code `code` (hv-spec's `Exit::FastCall`): hv
    /// serves the VP's VMCALL of it in the run (`fast::flush_call`), rather than its VMM. A
    /// policy lists only the four flush calls, and only where it uses fast path 1. The run's log,
    /// `calls`, takes the answer.
    fn fast_call(&self, code: u16, calls: &mut Tracked<Calls>) -> (r: bool)
        ensures
            final(calls)@.made() == old(calls)@.made().push(Call::Listed(code, r)),
    ;

    /// The VP's XMM0 to XMM5, which the CPU holds while the run runs the VP, as `enter` loaded them
    /// and the VP's exit left them, and which a fast call's input continues in. The run reads them
    /// only for a call that the policy lists (`fast_call`).
    fn xmm(&self) -> [u128; 6];

    /// Reads the `len` bytes at guest-physical address `gpa`, within one page, of a call's input
    /// (`call::input_span`) into the start of `input`: false, reading nothing, where the VP's
    /// partition doesn't map them as readable RAM. The run reads them only for a call that the
    /// policy lists (`fast_call`).
    fn read_input(&mut self, gpa: u64, len: u64, input: &mut [u8; 4096]) -> bool;

    /// The paging features of hv's CPUs (`vps::translate::Paging`), with which the run fetches an
    /// instruction from the partition's memory (`fetch::fetch`).
    fn features(&self) -> (f: Features)
        ensures
            f.wf(),
    ;

    /// Loads XCR0 `xcr0` into the CPU, which holds the VP's XCR0 while the run handles its exits:
    /// the value that the VP's XSETBV set (`own::handle`), which XSETBV takes for components that
    /// hv's CPUs support (`own::spec::hosted`). It changes nothing else that the CPU holds, `regs`.
    fn xsetbv(&mut self, xcr0: u64, regs: &mut Tracked<Held>)
        requires
            xcr0_ok(xcr0, own::spec::hosted() & CHILD_XSTATE),
        ensures
            final(regs)@.at(HwReg::Xcr0) == xcr0,
            forall|r: HwReg|
                software(r) && !(r is Xcr0) ==> #[trigger] final(regs)@.at(r) == old(regs)@.at(r),
    ;

    /// Writes 0 to the CPU's IA32_XSS, which holds the VP's while the run handles its exits: the
    /// value that the VP's WRMSR set (`own::handle`). It changes nothing else that the CPU holds,
    /// `regs`.
    fn clear_xss(&mut self, regs: &mut Tracked<Held>)
        ensures
            final(regs)@.at(HwReg::Msr(IA32_XSS)) == 0,
            forall|r: HwReg|
                software(r) && r != HwReg::Msr(IA32_XSS) ==> #[trigger] final(regs)@.at(r) == old(
                    regs,
                )@.at(r),
    ;

    /// Whether the CPU that serves the exit has IBPB: it does where the children's CPUID announces
    /// IBPB (hv-spec's `exit::handled::msr::has_ibpb`), which hv's glue clears where any of hv's
    /// CPUs lacks it.
    fn has_ibpb(&self) -> (r: bool)
        ensures
            hv_spec::exit::handled::msr::has_ibpb() ==> r,
    ;

    /// Has the CPU drop the branch predictions trained so far (IBPB), for the VP's WRMSR of 1 to
    /// IA32_PRED_CMD (`own::handle`), which it adds to the run's log, `calls`: nothing else tells the
    /// proofs that it did. The CPU has IBPB, as it does where the children's CPUID announces it
    /// (`has_ibpb`).
    fn ibpb(&mut self, calls: &mut Tracked<Calls>)
        requires
            hv_spec::exit::handled::msr::has_ibpb(),
        ensures
            final(calls)@.made() == old(calls)@.made().push(Call::Ibpb),
    ;
}

/// The VMM's interrupt window is open to the VP with task priority `cr8`.
fn vmm_interrupt(windows: Windows, cr8: u8) -> (r: bool)
    ensures
        r == (windows.interrupt && (windows.class == 0 || cr8 < windows.class)),
{
    windows.interrupt && (windows.class == 0 || cr8 < windows.class)
}

/// Plan `mine`, hv's own for an entry of the VP of record `rec`, with the windows `windows` that the VMM
/// asked for (`steps::opening`), and the ones whose exits are the VMM's (`steps::theirs`). The VMM's
/// windows wait while the entry holds back a delivery: the VP takes no other event before it, and
/// hv's plan opens only the window that this delivery needs. A stage B VP's VMM asks for the interrupt
/// window only for its PIC, which goes ahead of the vLAPIC's vectors, so that window's exit is the
/// VMM's even if hv waits for it too.
fn open_windows<B>(mine: Plan, windows: Windows, rec: &Record<B>) -> (r: (Plan, Windows))
    ensures
        r.0 == opening(mine, windows, *rec),
        r.1 == theirs(mine, windows, *rec),
{
    let free = mine.inject.is_some() || rec.redo.is_none();
    let interrupt = free && vmm_interrupt(windows, rec.cr8);
    let nmi = free && windows.nmi;
    let plan = Plan {
        inject: mine.inject,
        interrupt_window: mine.interrupt_window || interrupt,
        nmi_window: mine.nmi_window || nmi,
    };
    let vmms = Windows {
        interrupt: interrupt && (rec.apic || !mine.interrupt_window),
        class: 0,
        nmi: nmi && !mine.nmi_window,
    };
    (plan, vmms)
}

/// A stage B VP's PIC vectors, as its run keeps them from entry to entry (`run`): the one that the
/// run page holds, untaken (`left`), and the PIC's vector of the VP's delivery, if that delivery is
/// the PIC's (`carried`): the one to redo, or the one that the entry injects or holds back, which
/// sets a delivery that an exit cuts short or displaces apart from the vLAPIC's. Before each plan,
/// `carried` is the delivery to redo's vector as the record marks it the PIC's (`spec_pic_of`),
/// which the VP's PIC origin reads too (`switch::stage_b::untake::lemma_origin_b`).
struct Pic {
    left: Option<u8>,
    carried: Option<u8>,
}

impl Pic {
    /// Both are vectors that the run page's injection takes, from 16 to 255.
    spec fn wf(self) -> bool {
        &&& self.left matches Some(v) ==> 16 <= v
        &&& self.carried matches Some(v) ==> 16 <= v
    }

    /// What `handled` did with these vectors, for the proofs, where it returns `r`.
    spec fn back(
        self,
        held: Option<Injection>,
        interrupted: Option<Injection>,
        redo: Option<Injection>,
        r: Pic,
    ) -> PicBack {
        PicBack { left: self.left, carried: self.carried, held, interrupted, redo, back: r.left }
    }

    /// Once an exit's handling leaves `redo` to redo: if the PIC's vector that the entry carried
    /// isn't the delivery to redo, but the entry held it back (`held`) or an exit cut it short
    /// (`interrupted`), the handling displaced it (`give_back` passes it over), and it goes back
    /// to the run page, never to the IRR. The run page holds one vector: if another one waits
    /// there, which only a VMM that injects without waiting for its window leaves, the PIC's vector
    /// is lost, as hardware loses an external interrupt whose delivery faults, and hv-spec forces no
    /// `Untake`. Then the VP's delivery is the PIC's only if it's the one to redo. So the run page's
    /// vector changes only when the page held none, and then to the one that the entry carried, from
    /// 16 (`Pic::wf`): a vector goes back only as the page's only one. It states what it did, for
    /// the proofs (`pic_back`).
    fn handled(
        self,
        held: Option<Injection>,
        interrupted: Option<Injection>,
        redo: Option<Injection>,
    ) -> (r: Pic)
        requires
            self.wf(),
        ensures
            r.wf(),
            r.left == self.left || (self.left is None && r.left == self.carried),
            r.carried == if spec_is_pic(redo, self.carried) {
                self.carried
            } else {
                None
            },
            r.carried == spec_pic_of(redo, r.carried is Some),
            self.back(held, interrupted, redo, r).ok(),
    {
        let ghost before = self;
        let r = if is_pic(redo, self.carried) {
            self
        } else if is_pic(held, self.carried) || is_pic(interrupted, self.carried) {
            let free = match (self.left, self.carried) {
                (None, _) => true,
                (Some(v), Some(c)) => v == c,
                _ => false,
            };
            Pic {
                left: if free {
                    self.carried
                } else {
                    self.left
                },
                carried: None,
            }
        } else {
            Pic { left: self.left, carried: None }
        };
        proof {
            reveal(spec_is_pic);
            reveal(spec_pic_of);
            pic_back(before.back(held, interrupted, redo, r));
        }
        r
    }
}

/// `pic_of`'s value: the vector of delivery `e`, an external interrupt from 16 to 255, if `pic`
/// says that it's the PIC's. It's opaque, so that `run`, which keeps it as its PIC vector's tie to
/// the record, doesn't unfold it.
#[verifier::opaque]
pub open spec fn spec_pic_of(e: Option<Injection>, pic: bool) -> Option<u8> {
    match e {
        Some(Injection::Interrupt { vector }) if pic && vector >= 16 => Some(vector),
        _ => None,
    }
}

/// The vector of delivery `e`, an external interrupt from 16 to 255, if `pic` says that it's the
/// PIC's.
fn pic_of(e: Option<Injection>, pic: bool) -> (r: Option<u8>)
    ensures
        r == spec_pic_of(e, pic),
        r matches Some(v) ==> 16 <= v,
{
    proof {
        reveal(spec_pic_of);
    }
    match e {
        Some(Injection::Interrupt { vector }) if pic && vector >= 16 => Some(vector),
        _ => None,
    }
}

/// `is_pic`'s value: delivery `e` is the PIC's vector that the entry carried. It's opaque, as
/// `spec_pic_of` is.
#[verifier::opaque]
pub open spec fn spec_is_pic(e: Option<Injection>, carried: Option<u8>) -> bool {
    match (e, carried) {
        (Some(Injection::Interrupt { vector }), Some(v)) => vector == v,
        _ => false,
    }
}

/// Delivery `e` is the PIC's vector that the entry carried (`Pic::carried`). The vector alone tells
/// it: while `carried` is `Some(v)`, the PIC's `v` is the VP's only external interrupt in delivery,
/// since an entry makes one delivery, and the guest's own external interrupts exit to hv rather
/// than reach its IDT.
fn is_pic(e: Option<Injection>, carried: Option<u8>) -> (r: bool)
    ensures
        r == spec_is_pic(e, carried),
{
    proof {
        reveal(spec_is_pic);
    }
    match (e, carried) {
        (Some(Injection::Interrupt { vector }), Some(v)) => vector == v,
        _ => false,
    }
}

/// Puts back `e`, an NMI or an external interrupt that hv took for an earlier entry and that an
/// exit's handling displaces before the VP ran any of its handler (hv-spec's `Step::Untake`), as a
/// step of the run's (`steps`), unless it's the PIC's vector that the entry carried (`carried`),
/// which goes back to the run page once the handling ends (`Pic::handled`). For a stage A VP, it goes
/// into the slot's event words, with their seal in `last` (`HeldBus::give`), whose entries the step
/// holds (`Given`). For a stage B VP (`apic`), it goes into the VP's APIC side, on the dispatch's bus
/// (`apic::untake`), as its VMM's, a source that hv-spec permits at every child's VP, and the run
/// states what it took back, for the proofs (`untaken`); `last` then takes the hold's last entry.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn give_back<B: ControlBlock, M: Records<Record<B>>, K: Kick>(
    bus: &HeldBus<'_, '_, Record<B>, M, K>,
    apic: bool,
    carried: Option<u8>,
    e: Injection,
    last: &mut Tracked<Last>,
    steps: &mut Ghost<Steps<B>>,
)
    requires
        e is Nmi || e is Interrupt,
        bus.of_side(old(last)@),
        old(last)@.writes.made() == old(steps)@.writes(),
        old(steps)@.exiting(carried),
        old(steps)@.rec().apic == apic,
    ensures
        final(steps)@.still(old(steps)@, carried),
        final(steps)@.gave(old(steps)@, returns(Some(e), carried)),
        bus.of_side(final(last)@),
        final(last)@.writes.made() == final(steps)@.writes(),
{
    if is_pic(Some(e), carried) {
    } else if !apic {
        let Tracked(entries) = bus.give(e, Tracked(None), last);
        proof {
            let g = Given {
                injection: e,
                carried,
                found: entries.0,
                left: entries.1,
                inst: bus.events_id(),
            };
            steps@ = steps@.give(g);
        }
    } else {
        let ghost event = hv_spec::state::Event {
            source: hv_spec::state::IrqSource::Vmm,
            vector: match e {
                Injection::Interrupt { vector } => vector as nat,
                _ => 2,
            },
        };
        let (Tracked(entries), Ghost(vp)) = bus.untake(Ghost(event), e, last);
        proof {
            let u = Untaken {
                injection: e,
                event,
                carried,
                found: entries.0,
                left: entries.1,
                inst: bus.side_id(),
                vp,
            };
            untaken(u);
            steps@ = steps@.untake(u);
        }
    }
}

/// `keep`'s delivery to redo: the one that the exit interrupted, or else the one that waited.
pub open spec fn spec_keep(interrupted: Option<Injection>, held: Option<Injection>) -> Option<
    Injection,
> {
    match interrupted {
        Some(e) => Some(e),
        None => held,
    }
}

/// The delivery to redo after an exit that interrupted `interrupted`, or none, when `held` waited
/// in the record: the interrupted delivery goes first, and a held event that it displaces goes
/// back (`give_back`, to a stage B VP's APIC side if `apic`, else to its slot, but for the PIC's
/// vector `carried`, with `last` the side's last entry).
/// Only an NMI or an interrupt waits: `plan` always injects an exception or a software event to
/// redo, which the VP can always take.
#[allow(clippy::too_many_arguments, reason = "the exit's deliveries, and where they go")]
fn keep<B: ControlBlock, M: Records<Record<B>>, K: Kick>(
    bus: &HeldBus<'_, '_, Record<B>, M, K>,
    apic: bool,
    carried: Option<u8>,
    interrupted: Option<Injection>,
    held: Option<Injection>,
    last: &mut Tracked<Last>,
    steps: &mut Ghost<Steps<B>>,
) -> (r: Option<Injection>)
    requires
        bus.of_side(old(last)@),
        old(last)@.writes.made() == old(steps)@.writes(),
        interrupted is Some && held is Some ==> old(steps)@.exiting(carried),
        interrupted is Some && held is Some ==> old(steps)@.rec().apic == apic,
    ensures
        old(steps)@.exiting(carried) ==> final(steps)@.still(old(steps)@, carried),
        final(steps)@.gave(old(steps)@, displaced(interrupted, held, carried, r)),
        bus.of_side(final(last)@),
        final(last)@.writes.made() == final(steps)@.writes(),
        r == spec_keep(interrupted, held),
        interrupted is None || held is None ==> final(steps)@ == old(steps)@,
{
    match (interrupted, held) {
        (Some(e), Some(h)) => {
            reassert(bus, apic, carried, Some(h), last, steps);
            Some(e)
        },
        (Some(e), None) => Some(e),
        (None, h) => h,
    }
}

/// Gives `e` back if it's an NMI or an external interrupt (`give_back`, to a stage B VP's APIC
/// side if `apic`, else to its slot, but for the PIC's vector `carried`, with `last` the side's
/// last entry): an event that a reflected or raised exception displaced. hv drops an exception or a
/// software event, since its instruction runs again.
fn reassert<B: ControlBlock, M: Records<Record<B>>, K: Kick>(
    bus: &HeldBus<'_, '_, Record<B>, M, K>,
    apic: bool,
    carried: Option<u8>,
    e: Option<Injection>,
    last: &mut Tracked<Last>,
    steps: &mut Ghost<Steps<B>>,
)
    requires
        bus.of_side(old(last)@),
        old(last)@.writes.made() == old(steps)@.writes(),
        old(steps)@.exiting(carried),
        old(steps)@.rec().apic == apic,
    ensures
        final(steps)@.still(old(steps)@, carried),
        final(steps)@.gave(old(steps)@, returns(e, carried)),
        bus.of_side(final(last)@),
        final(last)@.writes.made() == final(steps)@.writes(),
{
    if let Some(x) = e {
        match x {
            Injection::Nmi | Injection::Interrupt { .. } => give_back(
                bus,
                apic,
                carried,
                x,
                last,
                steps,
            ),
            _ => {},
        }
    }
}

/// The guest state of `block` that delivering an exception records.
fn recorded_by<B: ControlBlock>(block: &B) -> (r: Recorded)
    ensures
        r == recorded_of(block.guest()),
{
    Recorded {
        rflags: block.reg(Reg::Rflags),
        dr6: block.reg(Reg::Dr6),
        dr7: block.reg(Reg::Dr7),
        cr2: block.reg(Reg::Cr2),
    }
}

/// Records `r` in `block`, as delivering an exception does. A ready block stays ready.
fn record<B: ControlBlock>(block: &mut B, r: Recorded)
    ensures
        final(block).guest() == with_recorded(old(block).guest(), r),
        final(block).placement() == old(block).placement(),
        final(block).guest().intercepts == old(block).guest().intercepts,
        final(block).guest().cr0_owned == old(block).guest().cr0_owned,
        final(block).guest().cr4_owned == old(block).guest().cr4_owned,
        final(block).guest().filter == old(block).guest().filter,
        final(block).guest().activity == old(block).guest().activity,
        final(block).guest().vp_tag == old(block).guest().vp_tag,
        final(block).guest().nested_root == old(block).guest().nested_root,
        forall|caps: Caps| ready(*old(block), caps) ==> #[trigger] ready(*final(block), caps),
{
    let ghost before = *block;
    block.set_reg(Reg::Rflags, r.rflags);
    block.set_reg(Reg::Dr6, r.dr6);
    block.set_reg(Reg::Dr7, r.dr7);
    block.set_reg(Reg::Cr2, r.cr2);
    proof {
        assert forall|caps: Caps| ready(before, caps) implies #[trigger] ready(*block, caps) by {
            proofs::lemma_kept(before, *block, caps);
        }
    }
}

/// Handles a child's WRMSR of EDX:EAX to IA32_DEBUGCTL, which the partition's MSR policy covers:
/// if `exits::debugctl_ok` accepts the value, the VP's IA32_DEBUGCTL stays 0 and the WRMSR of
/// `len` bytes completes; otherwise the WRMSR raises #GP, and nothing changes. A ready block stays
/// ready.
fn write_debugctl<B: ControlBlock>(block: &mut B, len: u8) -> (h: Handled)
    ensures
        final(block).placement() == old(block).placement(),
        if debugctl_ok(edx_eax_of(old(block).guest())) {
            h == Handled::Done && final(block).guest() == completed(
                old(block).guest().with_reg(Reg::DebugCtl, 0),
                len,
            )
        } else {
            h == (Handled::Raise { vector: 13, error_code: Some(0) }) && *final(block) == *old(
                block,
            )
        },
        forall|caps: Caps| ready(*old(block), caps) ==> #[trigger] ready(*final(block), caps),
{
    let ghost before = *block;
    if exits::write_debugctl(edx_eax(block)) {
        block.set_reg(Reg::DebugCtl, 0);
        complete(block, len);
        proof {
            assert forall|caps: Caps| ready(before, caps) implies #[trigger] ready(
                *block,
                caps,
            ) by {
                proofs::lemma_kept(before, *block, caps);
            }
        }
        Handled::Done
    } else {
        Handled::Raise { vector: 13, error_code: Some(0) }
    }
}

/// Handles a child's RDMSR or WRMSR of the synthetic MSR `msr` that places a page,
/// `MSR_GUEST_OS_ID`, `MSR_HYPERCALL`, or `MSR_REFERENCE_TSC`, which the partition's MSR policy
/// covers (hv-spec's `exit::page_access`, or `exit::time::time_access` for the reference TSC MSR,
/// whose registers' part it is): an RDMSR of `len` bytes completes with the partition's value in
/// EDX:EAX, from the host's mirror (`msr_read`); a WRMSR of EDX:EAX goes to the host's
/// `page_msr`, and completes if the partition takes the value (`msr_written`), or raises #GP and
/// changes nothing (`msr_refused`). It leaves what it read of the host in `read`
/// (`msr_served`), and the run's log, `calls`, takes an RDMSR's read (`spec::paged`). A ready
/// block stays ready.
fn page_access<B: ControlBlock, H: Host<B>>(
    block: &mut B,
    host: &mut H,
    msr: u32,
    write: bool,
    len: u8,
    read: &mut Ghost<HostRead>,
    calls: &mut Tracked<Calls>,
) -> (h: Handled)
    requires
        msr == MSR_GUEST_OS_ID || msr == MSR_HYPERCALL || msr == MSR_REFERENCE_TSC,
    ensures
        final(block).placement() == old(block).placement(),
        msr_served(*old(block), *final(block), msr, write, len, final(read)@, h),
        forall|caps: Caps| ready(*old(block), caps) ==> #[trigger] ready(*final(block), caps),
        final(calls)@.made() == spec::paged(
            old(calls)@.made(),
            Exit::Msr { msr, write },
            final(read)@,
        ),
{
    let ghost before = *block;
    if write {
        let took = host.page_msr(msr, edx_eax(block));
        *read = Ghost(HostRead { value: 0, took, vp: 0, tsc: 0, offset: 0, hz: 0, input: None });
        if !took {
            return Handled::Raise { vector: 13, error_code: Some(0) };
        }
        complete(block, len);
    } else {
        let v = host.page_read(msr, calls);
        *read =
        Ghost(HostRead { value: v, took: false, vp: 0, tsc: 0, offset: 0, hz: 0, input: None });
        block.set_reg(Reg::Gpr(0), v & 0xffff_ffff);
        block.set_reg(Reg::Gpr(2), v >> 32);
        let ghost mid = *block;
        proof {
            assert(block.guest() == with_edx_eax(before.guest(), v));
        }
        complete(block, len);
        proof {
            assert(read@.value_of(msr) == v);
            assert(spec::msr_answered(before, mid, *block, read@.value_of(msr), len));
        }
    }
    proof {
        assert forall|caps: Caps| ready(before, caps) implies #[trigger] ready(*block, caps) by {
            proofs::lemma_kept(before, *block, caps);
        }
    }
    Handled::Done
}

/// The value of `msr`, a synthetic MSR that the guest only reads, for VP `vp` of a partition whose
/// TSC offset is `offset`, at host TSC `tsc`, on a TSC of `hz` Hz: the VP's index; the frequency;
/// or reference time at the guest's TSC, the host's plus the offset, modulo 2^64. That's hv-spec's
/// `exit::time::time_value` where the model's VP index, offset and frequency are these.
pub open spec fn read_only_value(msr: u32, vp: u8, tsc: u64, offset: u64, hz: u64) -> u64 {
    if msr == MSR_VP_INDEX {
        vp as u64
    } else if msr == MSR_TSC_FREQUENCY {
        hz
    } else {
        hv_spec::exit::time::scaled(
            (tsc as nat + offset as nat) % 0x1_0000_0000_0000_0000,
            hv_spec::exit::time::scale(hz as nat),
        ) as u64
    }
}

/// What the run read of the host to answer a child's access to a synthetic MSR, for the proofs
/// (T7, #2938): for one that places a page, the value that `Host::page_read` gave, or whether the
/// partition took a WRMSR's value (`Host::page_msr`); for one that the guest only reads, the VP's
/// index (`HeldBus::vp`), the host's TSC (`Host::tsc`), the partition's TSC offset
/// (`Host::tsc_offset`), and the TSC's frequency (`Host::frequency`); and the input of a call
/// that hv served (`fast::flush_call`): none if it couldn't read it, and an empty one for a call
/// that passes it in registers. `switch::answered` takes them as the model's (`answered_as`), on
/// the word of hv's DispatchVp glue (docs/TRUSTED.md).
pub struct HostRead {
    pub value: u64,
    pub took: bool,
    pub vp: u8,
    pub tsc: u64,
    pub offset: u64,
    pub hz: u64,
    pub input: Option<Seq<u8>>,
}

impl HostRead {
    /// The value that hv's answer to an RDMSR of `msr` reads: the page's MSR's, or
    /// `read_only_value`'s.
    pub open spec fn value_of(self, msr: u32) -> u64 {
        if msr == MSR_GUEST_OS_ID || msr == MSR_HYPERCALL || msr == MSR_REFERENCE_TSC {
            self.value
        } else {
            read_only_value(msr, self.vp, self.tsc, self.offset, self.hz)
        }
    }

    /// hv completes a WRMSR of `msr`: it places a page, and the partition took the value.
    pub open spec fn takes(self, msr: u32) -> bool {
        &&& msr == MSR_GUEST_OS_ID || msr == MSR_HYPERCALL || msr == MSR_REFERENCE_TSC
        &&& self.took
    }
}

/// How hv answers a child's RDMSR or WRMSR (`write`) of the synthetic MSR `msr`, `len` bytes long,
/// from block `before` to `after`, with `h`, from what it read of the host, `read`: an RDMSR
/// completes with `read`'s value in EDX:EAX (`spec::msr_answered`), a WRMSR whose value the
/// partition took completes, and any other WRMSR raises #GP(0) and changes nothing.
pub open spec fn msr_served<B: ControlBlock>(
    before: B,
    after: B,
    msr: u32,
    write: bool,
    len: u8,
    read: HostRead,
    h: Handled,
) -> bool {
    if !write {
        h == Handled::Done && exists|mid: B| #[trigger]
            spec::msr_answered(before, mid, after, read.value_of(msr), len)
    } else if read.takes(msr) {
        h == Handled::Done && after.guest() == completed(before.guest(), len)
    } else {
        h == (Handled::Raise { vector: 13, error_code: Some(0) }) && after == before
    }
}

/// Handles a child's RDMSR or WRMSR of a synthetic MSR that the guest only reads, `msr`:
/// `MSR_VP_INDEX`, `MSR_TSC_FREQUENCY`, or `MSR_TIME_REF_COUNT`, which the partition's MSR policy
/// covers (hv-spec's `exit::time::time_access`, whose registers' part it is), at host TSC `tsc`,
/// with the partition's TSC offset `offset`. An RDMSR of `len` bytes completes with its value in
/// EDX:EAX (`msr_read`): `read_only_value` for VP `vp` and the host's frequency, which is the index
/// of the VP; the TSC's frequency; or the partition's reference time at the VP's TSC, scaled to
/// 100 ns units as the reference TSC page has the guest scale it (`time::scaled`). A WRMSR raises
/// #GP and changes nothing (`msr_refused`). A ready block stays ready.
#[allow(clippy::too_many_arguments, reason = "the access, the VP, and the host's TSC and offset")]
fn read_only_access<B: ControlBlock, H: Host<B>>(
    block: &mut B,
    host: &H,
    vp: u8,
    tsc: u64,
    offset: u64,
    msr: u32,
    write: bool,
    len: u8,
) -> (h: Handled)
    ensures
        final(block).placement() == old(block).placement(),
        if !write {
            h == Handled::Done && exists|mid: B|
                spec::msr_answered(
                    *old(block),
                    mid,
                    *final(block),
                    read_only_value(msr, vp, tsc, offset, host.frequency()),
                    len,
                )
        } else {
            h == (Handled::Raise { vector: 13, error_code: Some(0) }) && *final(block) == *old(
                block,
            )
        },
        forall|caps: Caps| ready(*old(block), caps) ==> #[trigger] ready(*final(block), caps),
{
    if write {
        return Handled::Raise { vector: 13, error_code: Some(0) };
    }
    let ghost before = *block;
    let v = if msr == MSR_VP_INDEX {
        vp as u64
    } else if msr == MSR_TSC_FREQUENCY {
        host.tsc_frequency()
    } else {
        time::scaled(tsc.wrapping_add(offset), time::scale(host.tsc_frequency()))
    };
    assert(v == read_only_value(msr, vp, tsc, offset, host.frequency()));
    block.set_reg(Reg::Gpr(0), v & 0xffff_ffff);
    block.set_reg(Reg::Gpr(2), v >> 32);
    let ghost mid = *block;
    proof {
        assert(block.guest() == with_edx_eax(before.guest(), v));
    }
    complete(block, len);
    proof {
        assert(spec::msr_answered(before, mid, *block, v, len));
        assert forall|caps: Caps| ready(before, caps) implies #[trigger] ready(*block, caps) by {
            proofs::lemma_kept(before, *block, caps);
        }
    }
    Handled::Done
}

/// The synthetic MSR that exit `exit` accesses, and whether it writes it, if hv answers it in the
/// run once the partition's MSR policy covers it: one that places a page (`page_access`), or one
/// that the guest only reads (`read_only_access`).
fn synthetic(exit: Exit) -> (r: Option<(u32, bool)>)
    ensures
        r matches Some((msr, write)) ==> exit == (Exit::Msr { msr, write }) && spec::synthetic_msr(
            msr,
        ),
        r is None ==> (exit matches Exit::Msr { msr, .. } ==> !spec::synthetic_msr(msr)),
{
    match exit {
        Exit::Msr { msr, write } => if places_page(msr) || msr == MSR_VP_INDEX || msr
            == MSR_TSC_FREQUENCY || msr == MSR_TIME_REF_COUNT {
            Some((msr, write))
        } else {
            None
        },
        _ => None,
    }
}

/// `msr` is a synthetic MSR that places a page: the hypercall page's, or the reference TSC page's.
fn places_page(msr: u32) -> (r: bool)
    ensures
        r == (msr == MSR_GUEST_OS_ID || msr == MSR_HYPERCALL || msr == MSR_REFERENCE_TSC),
{
    msr == MSR_GUEST_OS_ID || msr == MSR_HYPERCALL || msr == MSR_REFERENCE_TSC
}

/// Handles a child's RDMSR or WRMSR of the synthetic MSR `msr`, which the partition's MSR policy
/// covers (`synthetic`): one that places a page (`page_access`), or one that the guest only reads,
/// of the VP of `bus`, which its dispatch holds, or of its partition (`read_only_access`), at the
/// host's TSC and with the partition's TSC offset as it reads them now (`Host::tsc`,
/// `Host::tsc_offset`). It leaves what it read of the host in `read` (`msr_served`), and the run's
/// log, `calls`, takes an RDMSR's read of a page's MSR (`spec::paged`). A ready block stays ready.
#[allow(clippy::too_many_arguments, reason = "the access, and what hv read for it")]
fn synthetic_access<B: ControlBlock, H: Host<B>>(
    block: &mut B,
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<B>, H::Memory, H::Kicks>,
    msr: u32,
    write: bool,
    len: u8,
    read: &mut Ghost<HostRead>,
    calls: &mut Tracked<Calls>,
) -> (h: Handled)
    ensures
        final(block).placement() == old(block).placement(),
        msr_served(*old(block), *final(block), msr, write, len, final(read)@, h),
        forall|caps: Caps| ready(*old(block), caps) ==> #[trigger] ready(*final(block), caps),
        final(calls)@.made() == spec::paged(
            old(calls)@.made(),
            Exit::Msr { msr, write },
            final(read)@,
        ),
{
    if places_page(msr) {
        page_access::<B, H>(block, host, msr, write, len, read, calls)
    } else {
        let (tsc, offset, vp) = (host.tsc(), host.tsc_offset(), bus.vp());
        *read =
        Ghost(
            HostRead { value: 0, took: false, vp, tsc, offset, hz: host.frequency(), input: None },
        );
        let ghost (before, v) = (*block, read_only_value(msr, vp, tsc, offset, host.frequency()));
        let h = read_only_access::<B, H>(block, host, vp, tsc, offset, msr, write, len);
        proof {
            if !write {
                let mid = choose|mid: B| spec::msr_answered(before, mid, *block, v, len);
                assert(read@.value_of(msr) == v);
                assert(spec::msr_answered(before, mid, *block, read@.value_of(msr), len));
            }
        }
        h
    }
}

/// Whether the TLFS refuses the child's VMCALL with #UD, for a partition whose hypercall page hv
/// keeps, with hypercall MSR `msr`: outside protected mode, above CPL 0, or while the page is
/// disabled (`spec::vmcall_refused`).
fn vmcall_refused<B: ControlBlock>(block: &B, msr: u64) -> (r: bool)
    ensures
        r == spec::vmcall_refused(block.guest(), msr),
{
    let cr0 = block.reg(Reg::Cr0);
    let ss = block.reg(Reg::Attributes(Segment::Ss));
    cr0 & 1 == 0 || (ss >> 5u64) & 3 != 0 || msr & ENABLE == 0
}

/// The value that a MOV to a control register from general register `gpr` of `block`'s guest
/// writes: the register's low 32 bits outside 64-bit mode.
fn source<B: ControlBlock>(block: &B, gpr: u8) -> (v: u64)
    requires
        gpr < 16,
    ensures
        v == spec::source(block.guest(), gpr),
{
    let value = block.reg(Reg::Gpr(gpr));
    if block.reg(Reg::Efer) & 0x400 != 0 && block.reg(Reg::Attributes(Segment::Cs)) & 0x2000 != 0 {
        value
    } else {
        value & 0xffff_ffff
    }
}

/// The registers of `block` that decide a child's MOV to CR0 or CR4.
fn cr_state<B: ControlBlock>(block: &B) -> (s: CrState)
    ensures
        s == cr_state_of(block.guest()),
{
    let tr = block.reg(Reg::Attributes(Segment::Tr)) & 0xf;
    CrState {
        cr0: block.reg(Reg::Cr0),
        cr3: block.reg(Reg::Cr3),
        cr4: block.reg(Reg::Cr4),
        efer: block.reg(Reg::Efer),
        cs_l: block.reg(Reg::Attributes(Segment::Cs)) & 0x2000 != 0,
        tr_16bit: tr == 1 || tr == 3,
    }
}

/// Handles a child's MOV of `value` to CR0, of `len` bytes, which exited because it changes a bit
/// that hv owns, as `exits::mov_to_cr0` decides it (`spec::write_cr0`), completing it first where
/// it takes it (`spec::completed_to`).
fn write_cr0<B: ControlBlock>(block: &mut B, value: u64, len: u8) -> (h: Handled)
    ensures
        (final(block).guest(), h) == spec::write_cr0(
            old(block).guest(),
            value,
            len,
            B::spec_fixed(),
        ),
        !(h is Raise) ==> exists|mid: B| #[trigger] spec::completed_to(*old(block), mid, len),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
        forall|c: Caps| #[trigger] final(block).filter_ok(c) == old(block).filter_ok(c),
{
    let s = cr_state(block);
    let fixed = B::fixed();
    proof {
        B::lemma_fixed();
    }
    match exits::mov_to_cr0(&s, value, fixed.cr0) {
        Cr0Write::Gp => Handled::Raise { vector: 13, error_code: Some(0) },
        Cr0Write::Set { shadow, actual, efer, paging } => {
            let ghost before = *block;
            complete(block, len);
            proof {
                assert(spec::completed_to(before, *block, len));
            }
            let (_, cr4) = block.cr_ownership();
            block.set_cr_ownership(Owned { mask: OWNED_CR0, shadow }, cr4);
            block.set_reg(Reg::Cr0, actual);
            block.set_reg(Reg::Efer, efer);
            if paging {
                Handled::Paging
            } else {
                Handled::Done
            }
        },
    }
}

/// Handles a child's MOV of `value` to CR4, of `len` bytes, which exited because it changes a bit
/// that hv owns, as `exits::mov_to_cr4` decides it (`spec::write_cr4`), completing it first where
/// it takes it (`spec::completed_to`).
fn write_cr4<B: ControlBlock, M: Blocks<B>>(block: &mut B, value: u64, len: u8) -> (h: Handled)
    ensures
        (final(block).guest(), h) == spec::write_cr4(
            old(block).guest(),
            value,
            len,
            B::spec_fixed(),
        ),
        !(h is Raise) ==> exists|mid: B| #[trigger] spec::completed_to(*old(block), mid, len),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
        forall|c: Caps| #[trigger] final(block).filter_ok(c) == old(block).filter_ok(c),
{
    let s = cr_state(block);
    match exits::mov_to_cr4(&s, value, exits::cr4_settable::<B, M>(), B::fixed().cr4) {
        Cr4Write::Gp => Handled::Raise { vector: 13, error_code: Some(0) },
        Cr4Write::Set { shadow, actual } => {
            let ghost before = *block;
            complete(block, len);
            proof {
                assert(spec::completed_to(before, *block, len));
            }
            let (cr0, _) = block.cr_ownership();
            block.set_cr_ownership(cr0, Owned { mask: OWNED_CR4, shadow });
            block.set_reg(Reg::Cr4, actual);
            Handled::Paging
        },
    }
}

/// Handles a child's MOV to or from control register `cr` (`op`), of `len` bytes, which exited
/// (`spec::cr_access`): a read or a write of CR8, the task priority that the VP's record holds, and
/// a write of CR0 or CR4, which changes a bit that hv owns. The others go to the VMM. A ready block
/// stays ready.
fn cr_access<B: ControlBlock, M: Blocks<B>>(rec: &mut Record<B>, cr: u8, op: CrOp, len: u8) -> (h:
    Handled)
    requires
        old(rec).wf(),
        op matches CrOp::Write { gpr } ==> gpr < 16,
        op matches CrOp::Read { gpr } ==> gpr < 16,
    ensures
        (final(rec).block.guest(), final(rec).cr8, h) == spec::cr_access(
            old(rec).block.guest(),
            old(rec).cr8,
            cr,
            op,
            len,
            B::spec_fixed(),
        ),
        *final(rec) == (Record { block: final(rec).block, cr8: final(rec).cr8, ..*old(rec) }),
        cr == 8 && op is Read ==> (op matches CrOp::Read { gpr } ==> exists|mid: B| #[trigger]
            spec::gpr_answered(
                old(rec).block,
                mid,
                final(rec).block,
                gpr,
                old(rec).cr8 as u64,
                len,
            )),
        (cr == 0 || cr == 4) && op is Write && !(h is Raise) ==> exists|mid: B| #[trigger]
            spec::completed_to(old(rec).block, mid, len),
        final(rec).wf(),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        final(rec).keeps_areas(*old(rec)),
        forall|caps: Caps| ready(old(rec).block, caps) ==> #[trigger] ready(final(rec).block, caps),
{
    let ghost before = *rec;
    let h = match op {
        CrOp::Read { gpr } => if cr == 8 {
            rec.block.set_reg(Reg::Gpr(gpr), rec.cr8 as u64);
            let ghost mid = rec.block;
            complete(&mut rec.block, len);
            proof {
                assert(spec::gpr_answered(before.block, mid, rec.block, gpr, rec.cr8 as u64, len));
            }
            Handled::Done
        } else {
            Handled::Vmm
        },
        CrOp::Write { gpr } => {
            let value = source(&rec.block, gpr);
            proof {
                assert(OWNED_CR0 & CHILD_CR0 == CHILD_CR0) by (compute_only);
                B::lemma_fixed();
                proofs::lemma_cr4_taken(value);
                lemma_cr4_written(value, B::spec_fixed().cr4);
            }
            if cr == 8 {
                match exits::mov_to_cr8(value) {
                    Some(cr8) => {
                        rec.cr8 = cr8;
                        complete(&mut rec.block, len);
                        Handled::Done
                    },
                    None => Handled::Raise { vector: 13, error_code: Some(0) },
                }
            } else if cr == 0 {
                write_cr0(&mut rec.block, value, len)
            } else if cr == 4 {
                write_cr4::<B, M>(&mut rec.block, value, len)
            } else {
                Handled::Vmm
            }
        },
        _ => Handled::Vmm,
    };
    proof {
        assert forall|caps: Caps| ready(before.block, caps) implies #[trigger] ready(
            rec.block,
            caps,
        ) by {
            proofs::lemma_cr_access(
                before.block,
                rec.block,
                caps,
                (before.cr8, rec.cr8),
                cr,
                op,
                len,
                h,
            );
        }
    }
    h
}

/// The access to its vLAPIC that exit `exit` of a stage B VP is, if any (`apic::access`): a RDMSR
/// or a WRMSR of one of the APIC's MSRs, or a MOV from or to CR8, with the MOV's general register.
fn vlapic_op(exit: Exit) -> (r: Option<(Access, u8)>)
    requires
        exit.wf(),
    ensures
        hv_virt::exit::spec::apic_access(exit) == match r {
            Some((access, _)) => Some(crate::apic::access::spec::access_view(access)),
            None => None,
        },
        r matches Some((access, gpr)) ==> {
            &&& gpr < 16
            &&& access matches Access::Read(msr) ==> spec_apic_msr(msr)
            &&& access matches Access::Write(msr) ==> spec_apic_msr(msr)
            &&& !(access is PageRead || access is PageWrite)
        },
        exit matches Exit::Msr { msr, .. } ==> (r is Some <==> spec_apic_msr(msr)),
        r matches Some((_, gpr)) ==> (exit matches Exit::CrAccess { op: CrOp::Read { gpr: g }, .. }
            ==> g == gpr),
        r matches Some((_, gpr)) ==> (exit matches Exit::CrAccess { op: CrOp::Write { gpr: g }, .. }
            ==> g == gpr),
{
    match exit {
        Exit::Msr { msr, write } => if !apic_msr(msr) {
            None
        } else if write {
            Some((Access::Write(msr), 0))
        } else {
            Some((Access::Read(msr), 0))
        },
        Exit::CrAccess { cr: 8, op: CrOp::Read { gpr } } => Some((Access::Cr8Read, gpr)),
        Exit::CrAccess { cr: 8, op: CrOp::Write { gpr } } => Some((Access::Cr8Write, gpr)),
        _ => None,
    }
}

/// Completes the stage B VP's vLAPIC access `access` of `len` bytes, of block `block`, whose outcome
/// is `o` (`spec::vlapic_access`): a read's value goes to general register `gpr` for a MOV from CR8
/// or a load from the xAPIC page, and to EDX:EAX otherwise, and a read or a write completes the
/// instruction (`spec::access_answered`). Any other outcome leaves the block as it was. A ready
/// block stays ready.
fn complete_access<B: ControlBlock>(block: &mut B, access: Access, o: Outcome, gpr: u8, len: u8)
    requires
        gpr < 16,
    ensures
        final(block).guest() == spec::vlapic_access(old(block).guest(), access, o, gpr, len),
        spec::access_answered(*old(block), *final(block), access, o, gpr, len),
        final(block).placement() == old(block).placement(),
        !(o is Read || o is Written) ==> *final(block) == *old(block),
        forall|caps: Caps| ready(*old(block), caps) ==> #[trigger] ready(*final(block), caps),
{
    proof {
        reveal(spec::vlapic_access);
    }
    let ghost before = *block;
    match o {
        Outcome::Read(value) => {
            if let Access::Cr8Read
            | Access::PageRead(_) = access {
                block.set_reg(Reg::Gpr(gpr), value);
            } else {
                block.set_reg(Reg::Gpr(0), value & 0xffff_ffff);
                block.set_reg(Reg::Gpr(2), value >> 32);
            }
            let ghost mid = *block;
            complete(block, len);
            proof {
                if access is Cr8Read || access is PageRead {
                    assert(spec::gpr_answered(before, mid, *block, gpr, value, len));
                } else {
                    assert(spec::msr_answered(before, mid, *block, value, len));
                }
            }
        },
        Outcome::Written(_) => complete(block, len),
        _ => {},
    }
    proof {
        assert forall|caps: Caps| ready(before, caps) implies #[trigger] ready(*block, caps) by {
            proofs::lemma_kept(before, *block, caps);
        }
    }
}

/// The vLAPIC takes every access but one to a page that it doesn't claim.
proof fn lemma_unclaimed<B: ControlBlock>(a: Accessed<B>)
    requires
        a.ok(),
    ensures
        a.outcome is Unclaimed ==> a.access is PageRead || a.access is PageWrite,
{
    reveal(applies);
}

/// Serves the stage B VP of record `rec`'s access `access` to its vLAPIC, of `len` bytes, which is
/// hv-spec's `op`, from the APIC side that the host's lock holds (`apic::access::apply`), against
/// the physical-address width of the VP's CPUID, capped at 63 (hv-spec's `exit::maxphyaddr`), with
/// the root's TSC at `tsc`, and completes the instruction once the hold ended
/// (`spec::vlapic_access`): a RDMSR with the value in EDX:EAX, a MOV from CR8 or a load from the
/// xAPIC page with it in general register `gpr`, and a write of EDX:EAX, of `gpr` for a MOV to CR8,
/// or of `store` for a store to the xAPIC page, the MOV that `spec::page_op` says, which hv fetched
/// on `cpu` after the exit, with the CPU's runs where the run's steps are (`Steps::now`). A fault,
/// a slot that holds no APIC side, and an access to the xAPIC page that the vLAPIC doesn't claim
/// (`Outcome::Unclaimed`), leave the VP as it was. A ready block stays ready. It then states what
/// it served, for the proofs (`accessed`), and `last` takes the hold's last entry. A completed ICR,
/// an xAPIC one for a store to the page and an x2APIC one otherwise, is sent on the same bus, the
/// dispatch's, within its partition, after the sender's lock is free, and `last` then takes the
/// send's last entry of the sender's side, if the send held it (`HeldBus::send_ipi`). `info` is the
/// exit that the entry on `cpu` returned (`returned`), and an access to the xAPIC page is the
/// instruction's own, not one of an event's delivery. The access is the next step of the run
/// (`steps`), which is at that exit, with the run page's vector and the phase that `at` gives, and
/// with the guest that hv keeps a ready block's (`record::spec::child_guest`).
#[allow(clippy::too_many_arguments, reason = "the VP, its bus, the access and its MOV, and its ghost state")]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn vlapic_access<P: Processor<Block = B>, B: ControlBlock, M: Records<Record<B>>, K: Kick>(
    rec: &mut Record<B>,
    bus: &HeldBus<'_, '_, Record<B>, M, K>,
    access: Access,
    Ghost(op): Ghost<hv_spec::exit::ApicAccess>,
    gpr: u8,
    len: u8,
    store: u64,
    tsc: u64,
    Ghost(info): Ghost<ExitInfo>,
    Ghost(cpu): Ghost<P>,
    last: &mut Tracked<Last>,
    steps: &mut Ghost<Steps<B>>,
    Ghost(at): Ghost<(Option<u8>, Option<Injection>, Option<u8>)>,
) -> (r: (Outcome, Option<WakeSet>, Ghost<Option<Trace>>))
    requires
        old(rec).apic,
        child_guest(*old(rec)),
        gpr < 16,
        reports(info, old(rec).block.exit_report()),
        info.exit.described(old(rec).block.exit_report()),
        returned(cpu, old(rec).block, info),
        names(info.exit, access, op, gpr),
        access is PageRead || access is PageWrite ==> info.interrupted is None,
        access matches Access::Read(msr) ==> spec_apic_msr(msr),
        access matches Access::Write(msr) ==> spec_apic_msr(msr),
        if access is PageRead || access is PageWrite {
            &&& spec::page_op(
                old(rec).block.guest(),
                access,
                op,
                gpr,
                len,
                store,
                (cpu.cpu(), cpu.runs().len()),
            )
            &&& old(steps)@.now() == (cpu.cpu(), cpu.runs().len())
        } else {
            op == access_view(access) && len == info.insn_len
        },
        limits_ok(old(rec).table(), old(rec).limits),
        old(steps)@.at_exit(*old(rec), at.0, info, at.1, at.2),
        old(steps)@.did().own.allows(access),
        bus.of_side(old(last)@),
        old(last)@.writes.made() == old(steps)@.writes(),
    ensures
        final(steps)@.quiet_since(old(steps)@),
        final(steps)@.at_exit(*final(rec), at.0, info, at.1, at.2),
        final(steps)@.did() == (Did { own: Own::accessed(r.0), ..old(steps)@.did() }),
        r.1 is Some ==> Own::accessed(r.0) is Done,
        r.0 is Unclaimed ==> access is PageRead || access is PageWrite,
        access is PageRead || access is PageWrite ==> !(r.0 is Fault),
        *final(rec) == (Record { block: final(rec).block, ..*old(rec) }),
        final(rec).block.placement() == old(rec).block.placement(),
        old(rec).wf() ==> final(rec).wf(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        final(rec).block.guest().activity == old(rec).block.guest().activity,
        final(rec).runs_as(*old(rec)),
        final(rec).block.guest() == spec::vlapic_access(
            old(rec).block.guest(),
            access,
            r.0,
            gpr,
            len,
        ),
        !(r.0 is Read || r.0 is Written) ==> *final(rec) == *old(rec),
        forall|caps: Caps| ready(old(rec).block, caps) ==> #[trigger] ready(final(rec).block, caps),
        bus@.routed(r.0, !(access is PageWrite), r.1, r.2@),
        r.1 matches Some(w) ==> bits(w).contains(true),
        bus.of_side(final(last)@),
        final(last)@.writes.made() == final(steps)@.writes(),
{
    reveal(ApicBus::routed);
    let operand = match access {
        Access::Cr8Write => source(&rec.block, gpr),
        Access::PageRead(_) | Access::PageWrite(_) => store,
        _ => edx_eax(&rec.block),
    };
    let width = if rec.limits.physical > 63 {
        63
    } else {
        rec.limits.physical as u64
    };
    let (o, Tracked(entries), Ghost(vp)) = bus.apply(access, operand, width, tsc, last);
    let ghost found = *rec;
    complete_access(&mut rec.block, access, o, gpr, len);
    proof {
        proofs::lemma_vlapic_access(found, *rec, access, o, gpr, len);
        let a = Accessed {
            rec: found,
            info,
            access,
            op,
            at: (cpu.cpu(), cpu.runs().len()),
            gpr,
            len,
            operand,
            width,
            tsc,
            outcome: o,
            found: entries.0,
            left: entries.1,
            inst: bus.side_id(),
            vp,
        };
        accessed(a);
        lemma_unclaimed(a);
        let (held, carried, did) = (at.1, at.2, steps@.did());
        let phase = Phase::Exited { info, held, carried, did };
        let done = Did { own: Own::accessed(o), ..did };
        let after = Phase::Exited { info, held, carried, did: done };
        let to = Point { rec: *rec, left: at.0, phase: after };
        steps@ = steps@.add(found, at.0, phase, Step::Accessed(a), to);
    }
    if let Outcome::Written(Effect::Ipi(icr)) = o {
        let x2apic = !matches!(access, Access::PageWrite(_));
        let (wake, Ghost(trace)) = bus.send_ipi(icr, x2apic, last);
        (o, wake, Ghost(Some(trace)))
    } else {
        (o, None, Ghost(None))
    }
}

/// The VP of record `rec` has both a delivery to redo (the ABI's pending interruption) and a
/// pending exception event (its pending event 0), which DispatchVp refuses (docs/abi.md).
pub open spec fn both_pending<B>(rec: Record<B>) -> bool {
    rec.event0 & 1 == 1 && rec.redo is Some
}

/// Exception `vector` pushes an error code: #DF, #TS, #NP, #SS, #GP, #PF, or #AC, as hv-vmx's
/// `exception_has_error_code` and the register policy's `error_code` take it (children have no
/// CET, so no #CP).
pub open spec fn spec_pushes_error_code(vector: u64) -> bool {
    vector == 8 || 10 <= vector <= 14 || vector == 17
}

#[verifier::when_used_as_spec(spec_pushes_error_code)]
fn pushes_error_code(vector: u64) -> (r: bool)
    ensures
        r == spec_pushes_error_code(vector),
{
    vector == 8 || (10..=14).contains(&vector) || vector == 17
}

/// Whether VM entry can make the delivery that a VP with CR0 `cr0`, delivery to redo `redo` (the
/// ABI's pending interruption), and pending exception event `event0` (its pending event 0) makes
/// first, as `take_event` would plan it: outside real mode, an exception pushes an error code
/// exactly where its vector does, and in real mode none. VM entry refuses the others on CPUs
/// without IA32_VMX_BASIC[56] (SDM Vol. 3C, "Checks on VM-Entry Control Fields"), so DispatchVp
/// refuses them on every CPU, before it takes the event (docs/abi.md). Only CR0's PE counts.
pub open spec fn spec_delivery_ok(cr0: u64, redo: Option<Injection>, event0: u128) -> bool {
    let protected = cr0 & 1 != 0;
    match redo {
        Some(Injection::Exception { vector, error_code }) => if protected {
            error_code is Some == spec_pushes_error_code(vector as u64)
        } else {
            error_code is None
        },
        Some(_) => true,
        None => event0 & 1 == 0 || !protected || (event0 & 0x100 != 0) == spec_pushes_error_code(
            ((event0 >> 16) & 0xff) as u64,
        ),
    }
}

#[verifier::when_used_as_spec(spec_delivery_ok)]
pub fn delivery_ok(cr0: u64, redo: Option<Injection>, event0: u128) -> (r: bool)
    ensures
        r == spec_delivery_ok(cr0, redo, event0),
{
    let protected = cr0 & 1 != 0;
    match redo {
        Some(Injection::Exception { vector, error_code }) => if protected {
            error_code.is_some() == pushes_error_code(vector as u64)
        } else {
            error_code.is_none()
        },
        Some(_) => true,
        None => event0 & 1 == 0 || !protected || (event0 & 0x100 != 0) == pushes_error_code(
            ((event0 >> 16) & 0xff) as u64,
        ),
    }
}

/// The delivery that `take_event` makes of record `rec`'s pending exception event: the exception with
/// the event's vector, and its error code where the event delivers one, but not in real mode.
pub open spec fn exception_of<B: ControlBlock>(rec: Record<B>) -> Injection {
    let event = rec.event0;
    Injection::Exception {
        vector: ((event >> 16) & 0xff) as u8,
        error_code: if event & 0x100 != 0 && rec.block.guest().reg(Reg::Cr0) & 1 != 0 {
            Some(((event >> 32) & 0xffff_ffff) as u32)
        } else {
            None
        },
    }
}

/// Takes the pending exception event of record `rec`, the ABI's pending event 0 in its TLFS format
/// (hv-abi's `PendingException`), into the delivery that the VP's next entry makes first, as hv
/// delivers an exception that it reflects (hv-virt's `reflect`): the event's vector, its error code
/// where the event delivers one, but not in real mode, where no exception pushes one, and its
/// parameter as the exception's payload, which a #PF records in CR2 and a #DB in DR6. A #DB's
/// parameter reports debug conditions only, as hv-vmx takes a #DB's exit qualification: hv ignores
/// its bits outside `DEBUG_CONDITIONS`, which would clear DR6's fixed bits or set its reserved high
/// half. The event is no longer pending then, and it's the delivery to redo (`exception_of`), not
/// the PIC's. False, with nothing changed, if a delivery already waits: a VP holds at most one of
/// the two (`both_pending`).
pub fn take_event<B: ControlBlock>(rec: &mut Record<B>) -> (taken: bool)
    requires
        old(rec).wf(),
    ensures
        final(rec).wf(),
        final(rec).keeps_areas(*old(rec)),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        final(rec).block.guest().activity == old(rec).block.guest().activity,
        taken == !both_pending(*old(rec)),
        !taken ==> *final(rec) == *old(rec),
        taken ==> final(rec).event0 & 1 == 0,
        taken && old(rec).event0 & 1 == 1 ==> final(rec).redo == Some(exception_of(*old(rec)))
            && !final(rec).redo_pic,
        old(rec).event0 & 1 == 0 ==> *final(rec) == *old(rec),
        forall|caps: Caps| ready(old(rec).block, caps) ==> #[trigger] ready(final(rec).block, caps),
        *final(rec) == (Record {
            block: final(rec).block,
            redo: final(rec).redo,
            redo_pic: final(rec).redo_pic,
            event0: final(rec).event0,
            ..*old(rec)
        }),
{
    let event = rec.event0;
    if event & 1 == 0 {
        return true;
    }
    proof {
        assert(event & 1 != 0 ==> event & 1 == 1) by (bit_vector);
    }
    if rec.redo.is_some() {
        return false;
    }
    let vector = (event >> 16) & 0xff;
    let error = (event >> 32) & 0xffff_ffff;
    proof {
        assert((event >> 16) & 0xff <= 0xff) by (bit_vector);
        assert((event >> 32) & 0xffff_ffff <= 0xffff_ffff) by (bit_vector);
        assert(0u128 & 1 == 0) by (bit_vector);
    }
    let error_code = if event & 0x100 != 0 && rec.block.reg(Reg::Cr0) & 1 != 0 {
        Some(error as u32)
    } else {
        None
    };
    let parameter = (event >> 64) as u64;
    let payload = if vector == 1 {
        parameter & DEBUG_CONDITIONS
    } else if vector == 14 {
        parameter
    } else {
        0
    };
    let exception = Exit::Exception { vector: vector as u8, error_code, payload, software: false };
    let (now, recorded) = reflect(exception, 0, recorded_by(&rec.block));
    record(&mut rec.block, recorded);
    rec.redo = Some(now);
    rec.redo_pic = false;
    rec.event0 = 0;
    true
}

/// How a run planned an entry, for the proofs (T5): from a stage A VP's asserted events
/// (`Planned`), or from a stage B VP's APIC side (`PlannedB`).
#[allow(clippy::large_enum_variant, reason = "only ghost code builds it")]
pub enum Planning<B> {
    A(Planned<B>),
    B(PlannedB<B>),
}

impl<B: ControlBlock> Planning<B> {
    /// The plan's facts at the VP's level (T5): `Planned::ok` or `PlannedB::ok`.
    pub open spec fn ok(self) -> bool {
        match self {
            Planning::A(p) => p.ok(),
            Planning::B(p) => p.ok(),
        }
    }
}

/// Plans from a stage A VP's asserted events, which its slot's event words on the dispatch's bus
/// hold (`HeldBus::snapshot`), but for an interrupt that the VP's CR8 holds back (`above_cr8`), and
/// takes a fresh injection from them (`HeldBus::take`), with the words' seal in `last`. Other CPUs
/// may assert events between the snapshot and the take, so after taking an interrupt it reads each
/// word once more (`HeldBus::reread`): if an NMI that the VP can take, or a higher vector, came in
/// meanwhile, it gives the interrupt back (`HeldBus::give`) and plans again from a new snapshot, so
/// that what it takes always goes first among the events that the take found (#3293). The give
/// comes after the second look, so the new snapshot loses no event of the first one. While the
/// run holds the seal, events only come in, so each new plan goes higher, to the NMI at most, for
/// which it doesn't look again, as nothing goes before an NMI. The run loop needs the witnessed
/// plan, not the snapshot and event-history proof that establish it. The plan is the witness's
/// (`Planned::plan`), and `last`'s writes take the plan's, which the witness has (`Planned::writes`).
fn plan_a<B: ControlBlock, M: Records<Record<B>>, K: Kick>(
    bus: &HeldBus<'_, '_, Record<B>, M, K>,
    rec: &Record<B>,
    state: Interruptibility,
    debug: bool,
    last: &mut Tracked<Last>,
) -> (r: (Plan, Ghost<Planned<B>>))
    requires
        bus.of_side(old(last)@),
        rec.block.guest().activity is Active || rec.block.guest().activity is Halted,
        state == rec.block.guest().interruptibility(),
        debug == debug_pending_spec(
            rec.block.guest().reg(Reg::PendingDebug),
            rec.block.guest().reg(Reg::Dr7),
        ),
    ensures
        r.1@.ok(),
        r.1@.rec == *rec,
        r.1@.inject == r.0.inject,
        r.1@.plan() == r.0,
        bus.of_side(final(last)@),
        final(last)@.side == old(last)@.side,
        final(last)@.writes.made() == old(last)@.writes.made() + r.1@.writes(),
{
    let (mut events, mut seen) = bus.snapshot(Tracked(None), last);
    let ghost first = seen@.value().events;
    let ghost mut floor = 0int;
    let ghost mut back: Seq<Back> = Seq::empty();
    loop
        invariant
            bus.of_side(last@),
            last@.side == old(last)@.side,
            last@.writes.made() == old(last)@.writes.made() + back_writes(back),
            forall|i: int| 0 <= i < back.len() ==> #[trigger] took_back(back[i]),
            rec.block.guest().activity is Active || rec.block.guest().activity is Halted,
            state == rec.block.guest().interruptibility(),
            debug == debug_pending_spec(
                rec.block.guest().reg(Reg::PendingDebug),
                rec.block.guest().reg(Reg::Dr7),
            ),
            seen@.instance_id() == bus.events_id(),
            standing(seen@.value()),
            seen@.value().clears == last@.words.value()->clears,
            shows(seen@.value(), events.nmi, events.interrupt),
            // A plan that gives its interrupt back loses no event of the first snapshot.
            first.subset_of(seen@.value().events),
            0 <= floor <= 256,
            chosen(
                None,
                events.nmi,
                above_cr8_spec(events.interrupt, rec.cr8),
                state,
                debug,
            ) matches Some(Injection::Interrupt { vector }) ==> vector >= floor,
        decreases 256 - floor,
    {
        let mine = plan(rec.redo, events.nmi, above_cr8(events.interrupt, rec.cr8), state, debug);
        let ghost mut planned = Planned {
            words: seen@.value(),
            taken: None,
            back,
            nmi: events.nmi,
            interrupt: events.interrupt,
            state,
            debug,
            rec: *rec,
            redo: rec.redo,
            inject: mine.inject,
        };
        proof {
            lemma_record_agrees(*rec, seen@.value().events);
        }
        if let (None, Some(e)) = (rec.redo, mine.inject) {
            let Tracked(taken) = bus.take(e, seen, last);
            if let Injection::Interrupt { vector } = e {
                let (again, Tracked(read)) = bus.reread(Tracked(taken.1), last);
                let higher = match again.interrupt {
                    Some(w) => w > vector,
                    None => false,
                };
                if again.nmi && state.can_take(Injection::Nmi) || higher {
                    let Tracked(gave) = bus.give(e, Tracked(Some(read)), last);
                    let (next, now) = bus.snapshot(Tracked(Some(gave.1)), last);
                    proof {
                        let b = (e, taken, gave);
                        // The take found the interrupt, which the snapshot had.
                        assert(vectors(planned.words.words).contains(vector as nat));
                        assert(back.push(b).drop_last() =~= back);
                        assert forall|i: int| 0 <= i < back.len() + 1 implies #[trigger] took_back(
                            back.push(b)[i],
                        ) by {
                            if i < back.len() {
                                assert(took_back(back[i]));
                            }
                        }
                        back = back.push(b);
                        let f = hv_spec::state::Event {
                            source: hv_spec::state::IrqSource::Vmm,
                            vector: vector as nat,
                        };
                        // Every event that the take found, the first snapshot's among them, is
                        // back after the give.
                        assert(taken.0.value().events.subset_of(gave.1.value().events)) by {
                            assert forall|g| #[trigger]
                                taken.0.value().events.contains(
                                    g,
                                ) implies gave.1.value().events.contains(g) by {
                                if g != f {
                                    assert(taken.1.value().events.contains(g));
                                }
                            }
                        }
                        assert(read.value().events.subset_of(now@.value().events));
                        // What the second look found is still there, so the next plan goes first.
                        assert(again.nmi ==> now@.value().events.contains(
                            hv_spec::state::Event {
                                source: hv_spec::state::IrqSource::Vmm,
                                vector: 2,
                            },
                        ));
                        if let Some(w) = again.interrupt {
                            let f = hv_spec::state::Event {
                                source: hv_spec::state::IrqSource::Vmm,
                                vector: w as nat,
                            };
                            assert(now@.value().events.contains(f));
                            assert(vectors(now@.value().words).contains(w as nat));
                        }
                        floor = vector + 1;
                    }
                    events = next;
                    seen = now;
                    continue;
                }
                proof {
                    assert(vectors(planned.words.words).contains(vector as nat));
                    lemma_first_taken(*rec, taken.0, taken.1, vector, again.nmi, again.interrupt);
                }
            }
            proof {
                planned.taken = Some(taken);
            }
        }
        return (mine, Ghost(planned));
    }
}

/// The time at which a hold of a stage B VP's lock looks at the VP's timer: now, by the root's TSC,
/// with the partition's TSC offset, which a call may set while the VP runs, and the floor for a
/// periodic count (`apic::timer::floor`), one of the two for the TSC's frequency.
pub(crate) fn timer_now<B: ControlBlock, H: Host<B>>(host: &H) -> (now: Now)
    ensures
        exists|nested: bool| now.floor == #[trigger] floor_of(host.frequency(), nested),
{
    Now {
        tsc: host.tsc(),
        offset: host.tsc_offset(),
        floor: floor(host.tsc_frequency(), host.nested()),
    }
}

/// Plans the next entry of the stage B VP of record `rec`, with blocking `state`, a debug exception
/// first if `debug`, and the PIC's vector of its run page that `pic` keeps, from its APIC side, and
/// takes what the plan injects fresh, in one hold of the VP's lock (`apic::plan::plan_take`), which
/// expires the timer first if it's due now (`timer_now`), for the VP whose slot holds the lock
/// (`apic::LocalPred::vp`); the run page's vector goes if the plan injects it, which makes it the
/// PIC's delivery that the entry carries (`Pic::carried`). It returns the plan, whether the vLAPIC
/// accepts the PIC's interrupts, which the VMM's interrupt window waits for, whether the run ends
/// before the entry so that hvdrv re-arms its timer at the timer's deadline as the hold left it
/// (`apic::timer::rearms`), and what the run planned the entry from (T5), or `None` for a slot that
/// holds no APIC side, which a dispatch never finds (`crate::apic`), a VP that isn't active, which
/// a run never plans for (`apic::halt`), or one with a latched INIT or SIPI, which its next
/// dispatch applies: the run then ends as hv's own return, with the VP as it was. `last` takes the
/// hold's last entry.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn plan_b<B: ControlBlock, H: Host<B>>(
    host: &H,
    bus: &HeldBus<'_, '_, Record<B>, H::Memory, H::Kicks>,
    rec: &Record<B>,
    state: Interruptibility,
    debug: bool,
    pic: &mut Pic,
    last: &mut Tracked<Last>,
) -> (r: Option<(Plan, bool, bool, Ghost<PlannedB<B>>)>)
    requires
        state == rec.block.guest().interruptibility(),
        debug == debug_pending_spec(
            rec.block.guest().reg(Reg::PendingDebug),
            rec.block.guest().reg(Reg::Dr7),
        ),
        old(pic).wf(),
        bus.of_side(old(last)@),
    ensures
        final(pic).wf(),
        r is None ==> *final(pic) == *old(pic),
        r matches Some((p, accepts, _, planned)) ==> {
            &&& planned@.ok()
            &&& planned@.rec == *rec
            &&& planned@.plan == p
            &&& accepts == accepts_pic(planned@.before)
            &&& planned@.pic == old(pic).left
            &&& (final(pic).left, final(pic).carried) == planned@.moved(
                old(pic).left,
                old(pic).carried,
            )
        },
        bus.of_side(final(last)@),
        final(last)@.words == old(last)@.words,
        r is None ==> final(last)@.writes.made() == old(last)@.writes.made(),
        r matches Some((_, _, _, planned)) ==> final(last)@.writes.made() == old(
            last,
        )@.writes.made().push(Write::Side(planned@.found, planned@.left)),
{
    let left = pic.left;
    let now = timer_now(host);
    let (r, Tracked(entries), Ghost(vp)) = bus.plan_take(
        rec.redo,
        state,
        debug,
        left,
        Some(now),
        last,
    );
    let t = match r {
        None => {
            return None;
        },
        Some(t) => t,
    };
    let ghost planned = PlannedB {
        start: entries.0.value()->Some_0,
        before: entries.1.value()->Some_0,
        after: entries.2.value()->Some_0,
        same: entries.1.key() == entries.0.key(),
        found: entries.0,
        left: entries.2,
        vp,
        state,
        debug,
        rec: *rec,
        redo: rec.redo,
        pic: left,
        now: Some(now),
        plan: t.plan,
        from: t.pic,
    };
    proof {
        lemma_record_agrees_b(*rec, planned.before, left);
    }
    if t.pic {
        pic.carried = left;
        pic.left = None;
    }
    proof {
        reveal(PlannedB::moved);
    }
    let late = rearms(t.deadline, host.armed());
    Some((t.plan, t.accepts, late, Ghost(planned)))
}

/// An entry's plan, hv's own, the VMM's windows that the entry may open with it (`steps::opening`),
/// whether the root must rearm its timer first, and the stage-specific witnesses of the plan and of
/// the entry it leaves (`plan_entry`).
type EntryPlan<B> = (Plan, Windows, bool, Ghost<Planning<B>>, Ghost<Late<B>>);

/// Plan one entry and carry its stage-specific witness without expanding the APIC history in
/// the run loop. Only stage B can ask the root to rearm its timer before entry, and only stage B's
/// plan holds the APIC side, whose last entry `last` then takes. The plan, with the windows that the
/// VMM asked for, which the run's log, `calls`, takes the read of (`Host::asked`), is the run's next
/// step (`Step::Planned`), and no plan is none.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn plan_entry<B: ControlBlock, H: Host<B>>(
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<B>, H::Memory, H::Kicks>,
    rec: &Record<B>,
    pic: &mut Pic,
    last: &mut Tracked<Last>,
    steps: &mut Ghost<Steps<B>>,
    calls: &mut Tracked<Calls>,
) -> (r: Option<EntryPlan<B>>)
    requires
        rec.block.guest().activity is Active || rec.block.guest().activity is Halted,
        old(pic).wf(),
        old(pic).carried == spec_pic_of(rec.redo, rec.redo_pic),
        bus.of_side(old(last)@),
        old(last)@.writes.made() == old(steps)@.writes(),
        old(steps)@.ends(*rec, old(pic).left, Phase::Out, None),
        old(calls)@.made() == looked(old(steps)@.calls()).push(Call::Refresh),
    ensures
        r is None ==> final(steps)@ == old(steps)@ && final(calls)@ == old(calls)@,
        r matches Some((plan, windows, _, _, _)) ==> {
            &&& final(steps)@.first() == old(steps)@.first()
            &&& final(steps)@.on() == old(steps)@.on()
            &&& final(steps)@.written == old(steps)@.written
            &&& final(calls)@.made() == final(steps)@.calls()
            &&& final(steps)@.entries() == old(steps)@.entries()
            &&& final(steps)@.ends(
                *rec,
                final(pic).left,
                Phase::Planned {
                    plan: opening(plan, windows, *rec),
                    vmms: theirs(plan, windows, *rec),
                    carried: final(pic).carried,
                },
                None,
            )
        },
        final(pic).wf(),
        r is None ==> rec.apic && *final(pic) == *old(pic),
        r matches Some((_, _, _, _, entry)) ==> pic_from(
            entry@,
            *rec,
            final(pic).carried,
            final(pic).left,
        ),
        r matches Some((plan, _, late, witness, entry)) ==> match witness@ {
            Planning::A(a) => !rec.apic && !late && a.ok() && a.rec == *rec && a.inject
                == plan.inject,
            Planning::B(b) => rec.apic && b.ok() && b.rec == *rec && b.plan == plan,
        },
        r matches Some((plan, _, _, _, entry)) ==> entry@.of(
            *rec,
            plan.inject,
            final(pic).carried is Some,
        ),
        bus.of_side(final(last)@),
        final(last)@.writes.made() == final(steps)@.writes(),
{
    let state = rec.block.interruptibility();
    let debug = debug_pending(rec.block.reg(Reg::PendingDebug), rec.block.reg(Reg::Dr7));
    if rec.apic {
        let (p, accepts, late, Ghost(b)) = plan_b(host, bus, rec, state, debug, pic, last)?;
        // The VMM's interrupt window is for its PIC alone, so it waits for the vLAPIC to accept the
        // PIC's interrupts and for the run page's vector to go.
        let vmm = host.asked(calls);
        let windows = Windows {
            interrupt: vmm.interrupt && accepts && pic.left.is_none(),
            class: 0,
            nmi: vmm.nmi,
        };
        let ghost entry = Late {
            planned: b,
            rec: requeued(*rec, p.inject, pic.carried is Some),
            carried: old(pic).carried,
            left: pic.left,
            planned_a: arbitrary(),
        };
        proof {
            reveal(Late::ok);
            reveal(Late::of);
            reveal(pic_from);
            reveal(replanned);
            lemma_late_carries(entry);
            steps@ = planned(
                steps@,
                entry,
                vmm,
                *rec,
                old(pic).left,
                opening(p, windows, *rec),
                theirs(p, windows, *rec),
                *pic,
            );
        }
        Some((p, windows, late, Ghost(Planning::B(b)), Ghost(entry)))
    } else {
        let (p, Ghost(a)) = plan_a(bus, rec, state, debug, last);
        let windows = host.asked(calls);
        let ghost entry = Late {
            planned: arbitrary(),
            rec: requeued(*rec, p.inject, pic.carried is Some),
            carried: arbitrary(),
            left: arbitrary(),
            planned_a: a,
        };
        proof {
            reveal(Late::ok_a);
            reveal(Late::of);
            reveal(pic_from);
            reveal(replanned);
            steps@ = planned(
                steps@,
                entry,
                windows,
                *rec,
                old(pic).left,
                opening(p, windows, *rec),
                theirs(p, windows, *rec),
                *pic,
            );
        }
        Some((p, windows, false, Ghost(Planning::A(a)), Ghost(entry)))
    }
}

/// Adds the step of `plan_entry`'s plan to `steps`: hv planned the entry `entry` from record `rec`
/// and the run page's PIC vector `left`, with the windows `w` that the VMM asked for, as plan `plan`,
/// which leaves the PIC's vectors `pic`, and of whose windows the VMM's are `vmms`.
proof fn planned<B: ControlBlock>(
    steps: Steps<B>,
    entry: Late<B>,
    w: Windows,
    rec: Record<B>,
    left: Option<u8>,
    plan: Plan,
    vmms: Windows,
    pic: Pic,
) -> (r: Steps<B>)
    requires
        steps.ends(rec, left, Phase::Out, None),
        steps::opens(entry, w, rec, pic.left, plan, vmms),
        entry.of(rec, plan.inject, pic.carried is Some),
        pic_from(entry, rec, pic.carried, pic.left),
        if rec.apic {
            &&& entry.planned.rec == rec && entry.planned.pic == left
            &&& entry.planned.plan.inject == plan.inject
        } else {
            &&& entry.planned_a.rec == rec && pic.left == left
            &&& entry.planned_a.inject == plan.inject
        },
    ensures
        r.first() == steps.first(),
        r.on() == steps.on(),
        r.written == steps.written,
        r.calls() == looked(steps.calls()).push(Call::Refresh).push(Call::Windows(w)),
        r.writes() == Step::Planned(entry, w).writes(steps.writes()),
        r.entries() == steps.entries(),
        r.ends(rec, pic.left, Phase::Planned { plan, vmms, carried: pic.carried }, None),
{
    let phase = Phase::Planned { plan, vmms, carried: pic.carried };
    steps.add(rec, left, Phase::Out, Step::Planned(entry, w), Point { rec, left: pic.left, phase })
}

/// Decides what hv does with the stage B VP of record `rec` if it halts at its HLT, which hv
/// completed (`halting`), or if its APIC side says that it's halted or waits for a SIPI, in one
/// hold of the VP's lock (`apic::halt::hold`): the timer expires first if it's due now
/// (`timer_now`), and the VMM's NMI pends if `nmi`; then hv decides from the record's deliveries
/// and blocking, the PIC's vector `pic` in the run page, and the VMM's request for the interrupt
/// window, as hv-spec's `halt_decision` decides for the VP's model (`Host::decided`). It returns
/// the stop that ends the run (`stop_of`): hv's own return for a latched INIT or SIPI, which the
/// VP's next dispatch applies, the interrupt window's exit, for the VMM, `Stop::Halted`, or hv's
/// own return for a slot that holds no APIC side, which a dispatch never finds; or `None` if the VP
/// runs, active or woken. A dispatch decides in the hold in which it applies the VP's latches
/// instead (`dispatch::latch`). `last` takes the hold's last entry. It also returns what the hold
/// did, for the proofs, at a HLT (`HaltHeld::ok`).
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) fn halt<B: ControlBlock, H: Host<B>>(
    host: &H,
    bus: &HeldBus<'_, '_, Record<B>, H::Memory, H::Kicks>,
    rec: &Record<B>,
    nmi: bool,
    halting: bool,
    pic: Option<u8>,
    last: &mut Tracked<Last>,
) -> (r: (Option<Stop>, Ghost<HaltHeld>))
    requires
        pic matches Some(v) ==> 16 <= v,
        bus.of_side(old(last)@),
    ensures
        bus.of_side(final(last)@),
        final(last)@.words == old(last)@.words,
        final(last)@.writes.made() == old(last)@.writes.made().push(
            Write::Side(r.1@.found, r.1@.left),
        ),
        halting && !nmi ==> r.1@.ok(*rec, pic) && r.0 == r.1@.stop(),
{
    let window = host.windows().interrupt;
    let w = Waiting {
        redo: rec.redo,
        exception: rec.event0 & 1 == 1,
        state: rec.block.interruptibility(),
        debug: debug_pending(rec.block.reg(Reg::PendingDebug), rec.block.reg(Reg::Dr7)),
        window,
    };
    let now = timer_now(host);
    let (r, Tracked(entries), Ghost(vp)) = bus.hold(nmi, halting, w, pic, now, last);
    let ghost held = HaltHeld {
        found: entries.0,
        read: entries.1,
        left: entries.2,
        inst: bus.side_id(),
        vp,
        now,
        window,
        decision: match r {
            Some(d) => d,
            None => None,
        },
    };
    proof {
        reveal(HaltHeld::ok);
    }
    match r {
        None => (Some(Stop::Interrupted), Ghost(held)),
        Some(None) => (None, Ghost(held)),
        Some(Some(d)) => {
            proof {
                let before = entries.1.value()->Some_0;
                let (read, activity) = (pended(before, nmi), asleep(before, halting));
                assert(w == waiting(*rec, window));
                let decided = Decided { rec: *rec, apic: read, activity, pic, window, decision: d };
                lemma_decided(decided);
                host.decided(decided);
            }
            (stop_of(d), Ghost(held))
        },
    }
}

/// The stop that ends a stage B VP's run for hv's decision `d` (`apic::halt::Halt`), or `None` if
/// the VP wakes: hv's own return for a latched INIT or SIPI, which the VP's next dispatch applies,
/// the interrupt window's exit, for the VMM, or `Stop::Halted`.
pub open spec fn spec_stop_of(d: Halt) -> Option<Stop> {
    match d {
        Halt::Interrupt => Some(Stop::Interrupted),
        Halt::Wake => None,
        Halt::Window => Some(
            Stop::Exit(
                ExitInfo { exit: Exit::InterruptWindow, insn_len: 0, interrupted: None, reason: 0 },
            ),
        ),
        Halt::Sleep => Some(Stop::Halted),
    }
}

#[verifier::when_used_as_spec(spec_stop_of)]
pub(crate) fn stop_of(d: Halt) -> (r: Option<Stop>)
    ensures
        r == spec_stop_of(d),
{
    match d {
        // A latch ends the run as hv's own return, for the VP's next dispatch.
        Halt::Interrupt => Some(Stop::Interrupted),
        Halt::Wake => None,
        Halt::Window => Some(
            Stop::Exit(
                ExitInfo { exit: Exit::InterruptWindow, insn_len: 0, interrupted: None, reason: 0 },
            ),
        ),
        Halt::Sleep => Some(Stop::Halted),
    }
}

/// Handles the HLT exit `info` of the stage B VP of record `rec`, which `route` sends to hv: the
/// delivery to redo is the one that the entry held back, `held`, or that the exit cut short (`keep`,
/// which gives back a displaced one, but the PIC's vector `carried`); then hv completes the HLT,
/// which ends an STI shadow and sets RFLAGS.TF's single step pending, and decides as for a halted
/// VP (`halt`), with the PIC's vector `left` in the run page, both as the entry's plan left them
/// (`pic_from`, which `entry` witnesses). It returns None if the VP wakes, so that the run's next
/// plan injects what woke it, and otherwise the stop that ends the run, which hv handled itself:
/// hv's own return for a latched INIT or SIPI, the VMM's window exit, or `Stop::Halted`. It keeps a
/// ready block ready, as `handle_exit` does, with the same frame, and `last` takes the last entry
/// of its holds of the APIC side. The VP ran to the exit with the guest that hv keeps a ready
/// block's (`record::spec::child_guest`), which `halting` states. The halt is the run's next step.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments, reason = "the exit, the run's deliveries, and its ghost entry")]
fn halt_exit<B: ControlBlock, H: Host<B>>(
    rec: &mut Record<B>,
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<B>, H::Memory, H::Kicks>,
    info: ExitInfo,
    held: Option<Injection>,
    carried: Option<u8>,
    left: Option<u8>,
    Ghost(entry): Ghost<Late<B>>,
    last: &mut Tracked<Last>,
    steps: &mut Ghost<Steps<B>>,
) -> (r: Option<(Stop, bool)>)
    requires
        old(rec).wf(),
        old(rec).apic,
        info.wf(),
        info.exit is Hlt,
        len_fits(info.interrupted),
        len_fits(held),
        reports(info, old(rec).block.exit_report()),
        info.exit.described(old(rec).block.exit_report()),
        left matches Some(v) ==> 16 <= v,
        pic_from(entry, *old(rec), carried, left),
        bus.of_side(old(last)@),
        old(last)@.writes.made() == old(steps)@.writes(),
        child_guest(*old(rec)),
        old(steps)@.at_exit(*old(rec), left, info, held, carried),
        old(steps)@.did().own.undone(),
    ensures
        !final(steps)@.did().own.undone(),
        final(steps)@.finishes(*final(rec), info, held, r),
        final(steps)@.quiet_since(old(steps)@),
        final(steps)@.at_exit(*final(rec), left, info, held, carried),
        final(steps)@.gave(
            old(steps)@,
            displaced(info.interrupted, held, carried, final(rec).redo),
        ),
        final(rec).wf(),
        final(rec).keeps_areas(*old(rec)),
        final(rec).apic == old(rec).apic,
        final(rec).redo == spec_keep(info.interrupted, held),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        forall|caps: Caps| #[trigger] ready(old(rec).block, caps) ==> ready(final(rec).block, caps),
        final(rec).limits == old(rec).limits,
        final(rec).block.guest().activity == old(rec).block.guest().activity,
        final(rec).xcr0 == old(rec).xcr0 && final(rec).msrs == old(rec).msrs,
        bus.of_side(final(last)@),
        final(last)@.writes.made() == final(steps)@.writes(),
{
    let ghost ran = *rec;
    rec.redo = keep(bus, rec.apic, carried, info.interrupted, held, last, steps);
    let ghost before = rec.block;
    complete(&mut rec.block, info.insn_len);
    proof {
        assert forall|caps: Caps| #[trigger] ready(before, caps) implies ready(rec.block, caps) by {
            proofs::lemma_completed(before, rec.block, caps, info.insn_len);
        }
        halting(Halting { ran, rec: *rec, info, held });
    }
    let (stop, Ghost(decided)) = halt(host, bus, rec, false, true, left, last);
    proof {
        let did = steps@.did();
        let phase = Phase::Exited { info, held, carried, did };
        let done = Did { own: Own::done(decided.stop()), ..did };
        let h = Halting { ran, rec: *rec, info, held };
        let to = Point { rec: *rec, left, phase: Phase::Exited { info, held, carried, did: done } };
        steps@ = steps@.add(ran, left, phase, Step::Halted(h, decided), to);
        lemma_concluded(*rec, *rec, info, held);
    }
    let stop = stop?;
    Some((stop, true))
}

/// Handles the child's RDMSR or WRMSR of `msr` (`write`), exit `info` of the VP of record `rec`,
/// which `route` sends to hv: hv handles a covered write to IA32_DEBUGCTL (`write_debugctl`), and a
/// covered access to IA32_SPEC_CTRL, which exits only where hv doesn't switch it
/// (`switch::ChildFilter::spec_ctrl`), whose CPUs don't list it, so it raises #GP, as on a CPU
/// without it; it answers the synthetic MSRs of the enlightenments' fast paths 0, 3, and 4
/// (`synthetic_exit`), and fast path 5's MTRRs, IA32_MTRRCAP, and SYSCFG (`mtrr_exit`); and
/// `own::handle` handles the others (`vmm_exit`). It keeps `handle_exit`'s frame of the record, as
/// each exit kind's handling does, and answers a synthetic MSR as `synthetic_exit` does
/// (`synthetic_served`), with what it read of the host in `read`, and the others as
/// `msr_handled` says. The run's log, `calls`, takes the VP's IBPB and an RDMSR's read of a page's
/// MSR (`spec::served_calls`).
#[allow(clippy::too_many_arguments, reason = "`served_exit`'s, with the MSR")]
fn msr_exit<B: ControlBlock, H: Host<B>>(
    rec: &mut Record<B>,
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<B>, H::Memory, H::Kicks>,
    info: ExitInfo,
    msr: u32,
    write: bool,
    read: &mut Ghost<HostRead>,
    calls: &mut Tracked<Calls>,
    regs: &mut Tracked<Held>,
) -> (h: Handled)
    requires
        old(rec).wf(),
        info.exit == (Exit::Msr { msr, write }),
        handles(old(rec).block.guest(), old(rec).apic, Disposition::Handle, info.exit),
    ensures
        final(rec).wf(),
        final(rec).keeps_areas(*old(rec)),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        forall|caps: Caps| #[trigger] ready(old(rec).block, caps) ==> ready(final(rec).block, caps),
        final(rec).limits == old(rec).limits,
        xcr0_ok(old(rec).xcr0, old(rec).limits.features) ==> xcr0_ok(
            final(rec).xcr0,
            old(rec).limits.features,
        ),
        steady(*old(rec), *final(rec)),
        !(old(rec).apic && spec_apic_msr(msr)) ==> !(h is Vmm),
        msr_handled(
            *old(rec),
            *final(rec),
            info,
            msr,
            write,
            final(read)@,
            <H::Memory as Blocks<B>>::backend() == Backend::Svm,
            h,
        ),
        final(calls)@.made() == spec::served_calls(
            old(calls)@.made(),
            old(rec).block.guest(),
            info.exit,
            final(read)@,
        ),
        Switched::of(old(regs)@, *old(rec)).reloads::<B>(Switched::of(final(regs)@, *final(rec))),
{
    proof {
        reveal(handles);
    }
    if write && msr == IA32_DEBUGCTL {
        write_debugctl(&mut rec.block, info.insn_len)
    } else if msr == IA32_SPEC_CTRL {
        Handled::Raise { vector: 13, error_code: Some(0) }
    } else if let Some((msr, write)) = synthetic(info.exit) {
        synthetic_exit(rec, host, bus, msr, write, info.insn_len, read, calls)
    } else if mtrr::answered(msr) {
        proof {
            assert(msr != exits::IA32_PRED_CMD) by {
                reveal(mtrr::spec::answered);
            }
        }
        mtrr_exit(rec, host, msr, write, info.insn_len)
    } else {
        proof {
            if spec::handleable(msr) {
                vmm::lemma_msr_host(rec.block.guest(), msr, write);
            }
        }
        vmm_exit(rec, host, info, calls, regs)
    }
}

/// Handles the child's RDMSR or WRMSR of the synthetic MSR `msr` that hv answers in the run
/// (`synthetic`): one that places a page, or one that the guest only reads (`synthetic_access`).
/// It changes only the record's block: an RDMSR completes with a value in EDX:EAX
/// (`spec::msr_answered`), and a WRMSR completes or raises #GP(0), as hv-spec's `msr_read`,
/// `msr_written` and `msr_refused` have them (`switch::synthetic`), from what it read of the host,
/// which it leaves in `read` (`synthetic_served`), and the run's log, `calls`, takes an RDMSR's
/// read of a page's MSR (`spec::paged`). It keeps `handle_exit`'s frame of the record.
#[allow(clippy::too_many_arguments, reason = "the access, and what hv read for it")]
fn synthetic_exit<B: ControlBlock, H: Host<B>>(
    rec: &mut Record<B>,
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<B>, H::Memory, H::Kicks>,
    msr: u32,
    write: bool,
    len: u8,
    read: &mut Ghost<HostRead>,
    calls: &mut Tracked<Calls>,
) -> (h: Handled)
    requires
        old(rec).wf(),
    ensures
        final(rec).wf(),
        final(rec).keeps_areas(*old(rec)),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        forall|caps: Caps| #[trigger] ready(old(rec).block, caps) ==> ready(final(rec).block, caps),
        final(rec).limits == old(rec).limits,
        xcr0_ok(old(rec).xcr0, old(rec).limits.features) ==> xcr0_ok(
            final(rec).xcr0,
            old(rec).limits.features,
        ),
        steady(*old(rec), *final(rec)),
        !(h is Vmm),
        *final(rec) == (Record { block: final(rec).block, ..*old(rec) }),
        synthetic_served(*old(rec), *final(rec), msr, write, len, final(read)@, h),
        final(calls)@.made() == spec::paged(
            old(calls)@.made(),
            Exit::Msr { msr, write },
            final(read)@,
        ),
{
    // The VP's index comes from `bus` in `synthetic_access`, which keeps the bus's invariant out of
    // this query.
    synthetic_access::<B, H>(&mut rec.block, host, bus, msr, write, len, read, calls)
}

/// How `synthetic_exit` answers an RDMSR or a WRMSR (`write`) of `msr`, `len` bytes long, from
/// record `before` to `after`, with `h`, from what it read of the host, `read`: as `msr_served`
/// says of the record's block, the only part of the record that it changes.
pub open spec fn synthetic_served<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    msr: u32,
    write: bool,
    len: u8,
    read: HostRead,
    h: Handled,
) -> bool {
    msr_served(before.block, after.block, msr, write, len, read, h)
}

/// Handles the child's RDMSR or WRMSR of `msr`, one of the MTRRs, IA32_MTRRCAP, or SYSCFG, which hv
/// answers in the run (`mtrr::access`), with SYSCFG as the host's backend has it (`Host::syscfg`),
/// as `mtrr_served` says. It keeps `handle_exit`'s frame of the record.
fn mtrr_exit<B: ControlBlock, H: Host<B>>(
    rec: &mut Record<B>,
    host: &H,
    msr: u32,
    write: bool,
    len: u8,
) -> (h: Handled)
    requires
        old(rec).wf(),
        mtrr::spec::answered(msr),
    ensures
        final(rec).wf(),
        final(rec).keeps_areas(*old(rec)),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        forall|caps: Caps| #[trigger] ready(old(rec).block, caps) ==> ready(final(rec).block, caps),
        final(rec).limits == old(rec).limits,
        xcr0_ok(old(rec).xcr0, old(rec).limits.features) ==> xcr0_ok(
            final(rec).xcr0,
            old(rec).limits.features,
        ),
        steady(*old(rec), *final(rec)),
        !(h is Vmm),
        mtrr_served(
            *old(rec),
            *final(rec),
            msr,
            write,
            len,
            <H::Memory as Blocks<B>>::backend() == Backend::Svm,
            h,
        ),
{
    proof {
        reveal(mtrr::spec::access);
    }
    mtrr::access(rec, msr, write, len, host.syscfg())
}

/// Handles the child's CPUID of `len` bytes, of the VP of record `rec`, whose areas `M` reaches:
/// it completes with the results that the VP's CPUID table and registers give for the leaf in EAX
/// and the subleaf in ECX (`exits::cpuid::answer`, hv-spec's `exit::cpuid_result`) in EAX, EBX,
/// ECX, and EDX (`spec::with_cpuid`), and the rest of the record stays as it was. It keeps
/// `handle_exit`'s frame of the record.
fn cpuid_exit<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>(
    rec: &mut Record<B>,
    len: u8,
) -> (h: Handled)
    requires
        old(rec).wf(),
        old(rec).areas::<M>(),
    ensures
        h == Handled::Done,
        *final(rec) == (Record { block: final(rec).block, ..*old(rec) }),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest() == completed(
            spec::with_cpuid(
                old(rec).block.guest(),
                exits::cpuid::child_cpuid(
                    *old(rec),
                    old(rec).block.guest().reg(Reg::Gpr(0)) as u32 as nat,
                    old(rec).block.guest().reg(Reg::Gpr(1)) as u32 as nat,
                ),
            ),
            len,
        ),
        exists|mid: B| #[trigger]
            spec::cpuid_answered(
                old(rec).block,
                mid,
                final(rec).block,
                exits::cpuid::child_cpuid(
                    *old(rec),
                    old(rec).block.guest().reg(Reg::Gpr(0)) as u32 as nat,
                    old(rec).block.guest().reg(Reg::Gpr(1)) as u32 as nat,
                ),
                len,
            ),
        final(rec).wf(),
        final(rec).keeps_areas(*old(rec)),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        forall|caps: Caps| #[trigger] ready(old(rec).block, caps) ==> ready(final(rec).block, caps),
        steady(*old(rec), *final(rec)),
{
    let leaf = rec.block.reg(Reg::Gpr(0)) as u32;
    let subleaf = rec.block.reg(Reg::Gpr(1)) as u32;
    let r = exits::cpuid::answer::<B, M>(rec, leaf, subleaf);
    let ghost before = rec.block;
    rec.block.set_reg(Reg::Gpr(0), r[0] as u64);
    rec.block.set_reg(Reg::Gpr(3), r[1] as u64);
    rec.block.set_reg(Reg::Gpr(1), r[2] as u64);
    rec.block.set_reg(Reg::Gpr(2), r[3] as u64);
    let ghost mid = rec.block;
    complete(&mut rec.block, len);
    proof {
        assert(spec::cpuid_answered(
            old(rec).block,
            mid,
            rec.block,
            exits::cpuid::child_cpuid(*old(rec), leaf as nat, subleaf as nat),
            len,
        ));
        assert forall|caps: Caps| ready(before, caps) implies #[trigger] ready(rec.block, caps) by {
            proofs::lemma_kept(before, rec.block, caps);
        }
    }
    Handled::Done
}

/// Handles the child's VMCALL of `len` bytes, which `route` sends to hv: a call that the
/// partition's hypercall policy lists, whose registers are `served` (`fast::served`), which hv
/// serves (`fast::flush_call`), leaving the input that it read in `read`; otherwise only a VMCALL
/// that the TLFS refuses reaches here (`vmcall_refused`): #UD, with RIP where it is. It keeps
/// `handle_exit`'s frame of the record.
fn call_exit<B: ControlBlock, H: Host<B>>(
    rec: &mut Record<B>,
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<B>, H::Memory, H::Kicks>,
    served: Option<CallRegs>,
    len: u8,
    read: &mut Ghost<HostRead>,
) -> (h: Handled)
    requires
        old(rec).wf(),
        served matches Some(c) ==> fast::of_vmcall(c, old(rec).block.guest()),
    ensures
        final(rec).wf(),
        final(rec).keeps_areas(*old(rec)),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        forall|caps: Caps| #[trigger] ready(old(rec).block, caps) ==> ready(final(rec).block, caps),
        final(rec).limits == old(rec).limits,
        xcr0_ok(old(rec).xcr0, old(rec).limits.features) ==> xcr0_ok(
            final(rec).xcr0,
            old(rec).limits.features,
        ),
        steady(*old(rec), *final(rec)),
        !(h is Vmm),
        served matches Some(r) ==> (h is Done || h is Paging) && *final(rec) == (Record {
            block: final(rec).block,
            ..*old(rec)
        }) && r == call::spec::of_guest(old(rec).block.guest(), r.xmm) && spec::call_returned(
            r,
            final(read)@.input,
            old(rec).block,
            final(rec).block,
            len,
        ),
        served is None ==> h == (Handled::Raise { vector: 6, error_code: None }) && *final(rec)
            == *old(rec),
{
    if let Some(r) = served {
        let ghost before = rec.block;
        let mut input = Ghost(None);
        let h = fast::flush_call(&mut rec.block, host, bus, r, len, &mut input);
        *read = Ghost(HostRead { input: input@, ..read@ });
        proof {
            fast::lemma_of_vmcall(r, before.guest());
            fast::lemma_returned_activity(r, input@, before, rec.block, len);
        }
        h
    } else {
        Handled::Raise { vector: 6, error_code: None }
    }
}

/// Handles the child's MOV to or from control register `cr` (`op`), of `len` bytes, which exited
/// (`cr_access`), as the block lets it exit, so never for the VMM (`vmm::lemma_cr_host`), as
/// `cr_served` says. It keeps `handle_exit`'s frame of the record.
fn cr_exit<B: ControlBlock, M: Blocks<B>>(rec: &mut Record<B>, cr: u8, op: CrOp, len: u8) -> (h:
    Handled)
    requires
        old(rec).wf(),
        op matches CrOp::Write { gpr } ==> gpr < 16,
        op matches CrOp::Read { gpr } ==> gpr < 16,
        handles(
            old(rec).block.guest(),
            old(rec).apic,
            Disposition::Handle,
            Exit::CrAccess { cr, op },
        ),
    ensures
        final(rec).wf(),
        final(rec).keeps_areas(*old(rec)),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        forall|caps: Caps| #[trigger] ready(old(rec).block, caps) ==> ready(final(rec).block, caps),
        final(rec).limits == old(rec).limits,
        xcr0_ok(old(rec).xcr0, old(rec).limits.features) ==> xcr0_ok(
            final(rec).xcr0,
            old(rec).limits.features,
        ),
        steady(*old(rec), *final(rec)),
        !(h is Vmm),
        cr_served(*old(rec), *final(rec), cr, op, len, h),
{
    proof {
        reveal(handles);
        vmm::lemma_cr_host(rec.block.guest(), rec.cr8, cr, op, len, B::spec_fixed());
    }
    cr_access::<B, M>(rec, cr, op, len)
}

/// Handles exit `info` of the child's VP of record `rec` as hv does itself (`own::handle`), or
/// leaves it to the VMM, but for the exits that hv handles itself (`spec::host_handles`). It keeps
/// `handle_exit`'s frame of the record, and the run's log, `calls`, takes what `own::handle` calls.
fn vmm_exit<B: ControlBlock, H: Host<B>>(
    rec: &mut Record<B>,
    host: &mut H,
    info: ExitInfo,
    calls: &mut Tracked<Calls>,
    regs: &mut Tracked<Held>,
) -> (h: Handled)
    requires
        old(rec).wf(),
    ensures
        final(rec).wf(),
        final(rec).keeps_areas(*old(rec)),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        forall|caps: Caps| #[trigger] ready(old(rec).block, caps) ==> ready(final(rec).block, caps),
        final(rec).limits == old(rec).limits,
        xcr0_ok(old(rec).xcr0, old(rec).limits.features) ==> xcr0_ok(
            final(rec).xcr0,
            old(rec).limits.features,
        ),
        steady(*old(rec), *final(rec)),
        spec::host_handles(info.exit) ==> !(h is Vmm),
        own::spec::effect(*old(rec), *final(rec), info, h),
        final(calls)@.made() == own::spec::calls(
            old(calls)@.made(),
            old(rec).block.guest(),
            info.exit,
        ),
        Switched::of(old(regs)@, *old(rec)).reloads::<B>(Switched::of(final(regs)@, *final(rec))),
{
    let ghost before = *rec;
    let h = own::handle(rec, host, info, calls, regs);
    proof {
        proofs::lemma_handled_xcr0(before, *rec, h is Done, info.insn_len);
        proofs::lemma_handled_steady(before, *rec, h is Done, info.insn_len);
        assert forall|caps: Caps| #[trigger] ready(before.block, caps) implies ready(
            rec.block,
            caps,
        ) by {
            proofs::lemma_handled(before, *rec, caps, h is Done, info.insn_len);
        }
    }
    h
}

/// What `served_exit` leaves of record `before`, as `after`, with `h`, for exit `info`, with the
/// call registers `served`, what hv read of the host for a synthetic MSR, `read`, and on CPUs that
/// have SYSCFG if `syscfg`, as each exit's handler has it: CPUID (`cpuid_exit`) and an MSR access
/// (`msr_handled`) as they say, a VMCALL that hv serves as `call_exit` returns it and one that it
/// refuses with #UD, a control-register access as `cr_served` says, and every other exit as
/// `own::spec::effect` says. Opaque, so that `handle_exit`'s query only passes it on
/// (`lemma_answer`, `lemma_effect`).
#[verifier::opaque]
pub open spec fn serves<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    info: ExitInfo,
    served: Option<CallRegs>,
    read: HostRead,
    syscfg: bool,
    h: Handled,
) -> bool {
    let len = info.insn_len;
    let kept = after == Record { block: after.block, ..before };
    match info.exit {
        Exit::Cpuid => h == Handled::Done && kept && cpuid_served(before, after, len),
        Exit::Msr { msr, write } => msr_handled(before, after, info, msr, write, read, syscfg, h),
        Exit::Hypercall => match served {
            Some(r) => (h is Done || h is Paging) && kept && r == call::spec::of_guest(
                before.block.guest(),
                r.xmm,
            ) && spec::call_returned(r, read.input, before.block, after.block, len),
            None => h == (Handled::Raise { vector: 6, error_code: None }) && after == before,
        },
        Exit::CrAccess { cr, op } => cr_served(before, after, cr, op, len, h),
        _ => own::spec::effect(before, after, info, h),
    }
}

/// How `msr_exit` handles an RDMSR, or a WRMSR if `write`, of `msr`, exit `info`, from record
/// `before` to `after`, with `h`, from what it read of the host, `read`, on CPUs that have SYSCFG
/// if `syscfg`: a synthetic MSR as `synthetic_served` says, with only the block changed; a WRMSR
/// to IA32_DEBUGCTL that `debugctl_ok` takes keeps it 0 and completes, and any other raises #GP(0)
/// and changes nothing, as an access to IA32_SPEC_CTRL does; the MTRRs, IA32_MTRRCAP, and SYSCFG
/// as `mtrr_served` says; and any other MSR as `own::spec::effect` says.
pub open spec fn msr_handled<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    info: ExitInfo,
    msr: u32,
    write: bool,
    read: HostRead,
    syscfg: bool,
    h: Handled,
) -> bool {
    let (g, len) = (before.block.guest(), info.insn_len);
    let kept = after == Record { block: after.block, ..before };
    if spec::synthetic_msr(msr) {
        kept && synthetic_served(before, after, msr, write, len, read, h)
    } else if write && msr == IA32_DEBUGCTL && debugctl_ok(edx_eax_of(g)) {
        h == Handled::Done && kept && after.block.guest() == completed(
            g.with_reg(Reg::DebugCtl, 0),
            len,
        )
    } else if write && msr == IA32_DEBUGCTL || msr == IA32_SPEC_CTRL {
        h == spec::gp() && after == before
    } else if mtrr::spec::answered(msr) {
        mtrr_served(before, after, msr, write, len, syscfg, h)
    } else {
        own::spec::effect(before, after, info, h)
    }
}

/// How `mtrr_exit` answers an RDMSR, or a WRMSR if `write`, of `msr`, `len` bytes long, from record
/// `before` to `after`, with `h`, on CPUs that have SYSCFG if `syscfg`: as `mtrr::spec::access`
/// says of the guest and the MTRRs, the only parts of the record that it changes, and only a
/// WRMSR that completes changes the MTRRs. An RDMSR that completes loads `mtrr::spec::read` into
/// EDX:EAX first (`spec::msr_answered`).
pub open spec fn mtrr_served<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    msr: u32,
    write: bool,
    len: u8,
    syscfg: bool,
    h: Handled,
) -> bool {
    let g = before.block.guest();
    &&& (after.block.guest(), after.mtrrs@, h) == mtrr::spec::access(
        g,
        before.mtrrs@,
        before.limits,
        msr,
        write,
        len,
        syscfg,
    )
    &&& after == Record { block: after.block, mtrrs: after.mtrrs, ..before }
    &&& !(write && h is Done) ==> after.mtrrs == before.mtrrs
    &&& !write && h is Done ==> exists|mid: B| #[trigger]
        spec::msr_answered(
            before.block,
            mid,
            after.block,
            mtrr::spec::read(before.mtrrs@, msr),
            len,
        )
}

/// How `cr_exit` handles a MOV to or from control register `cr` (`op`), `len` bytes long, from
/// record `before` to `after`, with `h`: as `spec::cr_access` says of the guest and CR8, the only
/// parts of the record that it changes. A MOV from CR8 writes the general register first
/// (`spec::gpr_answered`), and a MOV to CR0 or CR4 that hv takes completes first
/// (`spec::completed_to`).
pub open spec fn cr_served<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    cr: u8,
    op: CrOp,
    len: u8,
    h: Handled,
) -> bool {
    &&& (after.block.guest(), after.cr8, h) == spec::cr_access(
        before.block.guest(),
        before.cr8,
        cr,
        op,
        len,
        B::spec_fixed(),
    )
    &&& after == Record { block: after.block, cr8: after.cr8, ..before }
    &&& (cr == 8 && op is Read ==> (op matches CrOp::Read { gpr } ==> exists|mid: B| #[trigger]
        spec::gpr_answered(before.block, mid, after.block, gpr, before.cr8 as u64, len)))
    &&& (cr == 0 || cr == 4) && op is Write && !(h is Raise) ==> exists|mid: B| #[trigger]
        spec::completed_to(before.block, mid, len)
}

/// How `cpuid_exit` answers a CPUID, `len` bytes long, from record `before` to `after`: it
/// completes with the results of the leaf in EAX and the subleaf in ECX in EAX, EBX, ECX, and EDX
/// (`spec::cpuid_answered`, `exits::cpuid::child_cpuid`).
pub open spec fn cpuid_served<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    len: u8,
) -> bool {
    let g = before.block.guest();
    exists|mid: B| #[trigger]
        spec::cpuid_answered(
            before.block,
            mid,
            after.block,
            exits::cpuid::child_cpuid(
                before,
                g.reg(Reg::Gpr(0)) as u32 as nat,
                g.reg(Reg::Gpr(1)) as u32 as nat,
            ),
            len,
        )
}

/// How `settle_exit` ends exit `info`, which hv handled itself with `h`, from record `mid` to
/// `rec`, with `held` the delivery that the entry held back: a completion takes the delivery to
/// redo that `keep` gives, and a fault sets RFLAGS.RF and becomes the delivery to redo, with its
/// error code outside real mode. Opaque, so that `handle_exit`'s query only passes it on
/// (`lemma_answer`).
#[verifier::opaque]
pub open spec fn concluded<B: ControlBlock>(
    mid: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
    held: Option<Injection>,
    h: Handled,
) -> bool {
    match h {
        Handled::Raise { vector, error_code } => {
            let g = mid.block.guest();
            let code = if rec.block.guest().reg(Reg::Cr0) & 1 != 0 {
                error_code
            } else {
                None
            };
            &&& rec == Record {
                block: rec.block,
                redo: Some(Injection::Exception { vector, error_code: code }),
                ..mid
            }
            &&& rec.block.guest() == g.with_reg(Reg::Rflags, g.reg(Reg::Rflags) | RFLAGS_RF)
        },
        _ => rec == Record { redo: spec_keep(info.interrupted, held), ..mid },
    }
}

/// An exit whose handling only takes the delivery to redo that `keep` gives, from record `mid` to `rec`,
/// ends as a completed one (`concluded`).
proof fn lemma_concluded<B: ControlBlock>(
    mid: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
    held: Option<Injection>,
)
    requires
        rec == (Record { redo: spec_keep(info.interrupted, held), ..mid }),
    ensures
        concluded(mid, rec, info, held, Handled::Done),
{
    reveal(concluded);
}

/// A record that an exit's handling left (`concluded`), and that the run then gave only a new PIC mark, is
/// that record but for the mark (`steps::finished`).
proof fn lemma_concluded_pic<B: ControlBlock>(
    mid: Record<B>,
    handled_rec: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
    held: Option<Injection>,
    h: Handled,
)
    requires
        concluded(mid, handled_rec, info, held, h),
        rec == (Record { redo_pic: rec.redo_pic, ..handled_rec }),
    ensures
        concluded(mid, Record { redo_pic: mid.redo_pic, ..rec }, info, held, h),
{
    reveal(concluded);
    assert(Record { redo_pic: mid.redo_pic, ..rec } == handled_rec);
}

/// `handle_exit`'s ending of an exit that hv answers itself (`answers`), from record `mid`, which
/// `served_exit` left of `ran` with `h`, from what it read of the host, `read`, on CPUs that have
/// SYSCFG if `syscfg` (`serves`), to `rec`, as `settle_exit` ends it (`concluded`): the run then
/// answered the exit (`Exited::answered`).
proof fn lemma_answer<B: ControlBlock>(
    ran: Record<B>,
    mid: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
    held: Option<Injection>,
    served: Option<CallRegs>,
    read: HostRead,
    syscfg: bool,
    h: Handled,
)
    requires
        answers(info.exit),
        serves(ran, mid, info, served, read, syscfg, h),
        concluded(mid, rec, info, held, h),
    ensures
        (Exited { ran, rec, info, held }).answered(served, read),
{
    reveal(serves);
    reveal(concluded);
    reveal(Exited::answered);
}

impl<B: ControlBlock> Exited<B> {
    /// The run handled the exit itself, from `ran` to `rec`, through a record that `served_exit`
    /// left with some `h` other than `Handled::Vmm`, with the call registers `served`, what hv
    /// read of the host, `read`, and on CPUs that have SYSCFG if `syscfg` (`serves`), and which
    /// `settle_exit` then ended (`concluded`), up to the PIC mark, which the run sets afterwards
    /// (`finish_exit`), for the proofs that this is hv-spec's `exit::handled`. Opaque, as
    /// `answered` is.
    #[verifier::opaque]
    pub open spec fn effected(
        self,
        served: Option<CallRegs>,
        read: HostRead,
        syscfg: bool,
    ) -> bool {
        exists|mid: Record<B>, h: Handled| #[trigger]
            serves(self.ran, mid, self.info, served, read, syscfg, h) && !(h is Vmm) && concluded(
                mid,
                Record { redo_pic: mid.redo_pic, ..self.rec },
                self.info,
                self.held,
                h,
            )
    }
}

/// `handle_exit`'s ending of an exit that hv handles itself, from record `mid`, which
/// `served_exit` left of `ran` with `h` (`serves`), to `rec`, as `settle_exit` ends it
/// (`concluded`), with `mid`'s PIC mark: the run then handled the exit (`Exited::effected`).
proof fn lemma_effect<B: ControlBlock>(
    ran: Record<B>,
    mid: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
    held: Option<Injection>,
    served: Option<CallRegs>,
    read: HostRead,
    syscfg: bool,
    h: Handled,
)
    requires
        serves(ran, mid, info, served, read, syscfg, h),
        !(h is Vmm),
        concluded(mid, rec, info, held, h),
        rec.redo_pic == mid.redo_pic,
    ensures
        (Exited { ran, rec, info, held }).effected(served, read, syscfg),
{
    reveal(Exited::effected);
    assert(Record { redo_pic: mid.redo_pic, ..rec } == rec);
}

/// A record that `handle_exit` handled an exit in (`Exited::effected`), and that the run then gave
/// only a new PIC mark, still handled it.
proof fn lemma_effected_pic<B: ControlBlock>(
    ran: Record<B>,
    handled_rec: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
    held: Option<Injection>,
    served: Option<CallRegs>,
    read: HostRead,
    syscfg: bool,
)
    requires
        (Exited { ran, rec: handled_rec, info, held }).effected(served, read, syscfg),
        rec == (Record { redo_pic: rec.redo_pic, ..handled_rec }),
    ensures
        (Exited { ran, rec, info, held }).effected(served, read, syscfg),
{
    reveal(Exited::effected);
    let (mid, h) = choose|mid: Record<B>, h: Handled| #[trigger]
        serves(ran, mid, info, served, read, syscfg, h) && !(h is Vmm) && concluded(
            mid,
            Record { redo_pic: mid.redo_pic, ..handled_rec },
            info,
            held,
            h,
        );
    assert(Record { redo_pic: mid.redo_pic, ..rec } == Record {
        redo_pic: mid.redo_pic,
        ..handled_rec
    });
}

/// Ends exit `info` of the child's VP of record `rec` on `cpu`, which hv handled itself with `h`,
/// as `concluded` says, with `held` the delivery that the entry held back, and `carried` the PIC's
/// vector of a stage B VP's delivery, which a displaced event never goes back to (`reassert`,
/// with `last` its side's last entry): a completion takes the delivery to redo that `keep` gives,
/// after a flush of the VP's linear translations where it changed paging, so that the CPU holds none
/// of them (`Processor::linear`, T6), and a fault sets RFLAGS.RF and becomes the delivery to redo. Its own function, so that `handle_exit`'s query
/// sees only these ensures (#2774).
#[allow(clippy::too_many_arguments, reason = "`handle_exit`'s, with the exit's handling")]
fn settle_exit<P: Processor, H: Host<P::Block>>(
    cpu: &mut P,
    rec: &mut Record<P::Block>,
    bus: &HeldBus<'_, '_, Record<P::Block>, H::Memory, H::Kicks>,
    info: ExitInfo,
    held: Option<Injection>,
    carried: Option<u8>,
    h: Handled,
    last: &mut Tracked<Last>,
    steps: &mut Ghost<Steps<P::Block>>,
)
    requires
        old(rec).wf(),
        len_fits(info.interrupted),
        len_fits(held),
        !(h is Vmm),
        bus.of_side(old(last)@),
        old(last)@.writes.made() == old(steps)@.writes(),
        old(steps)@.exiting(carried),
        old(steps)@.rec().apic == old(rec).apic,
    ensures
        final(steps)@.still(old(steps)@, carried),
        final(steps)@.gave(
            old(steps)@,
            displaced(info.interrupted, held, carried, final(rec).redo),
        ),
        final(rec).wf(),
        final(rec).keeps_areas(*old(rec)),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        final(rec).block.guest().activity == old(rec).block.guest().activity,
        *final(rec) == (Record { block: final(rec).block, redo: final(rec).redo, ..*old(rec) }),
        final(cpu).cpu() == old(cpu).cpu(),
        final(cpu).caps() == old(cpu).caps(),
        final(cpu).entry_caps() == old(cpu).entry_caps(),
        final(cpu).runs_on() == old(cpu).runs_on(),
        final(cpu).runs() == old(cpu).runs(),
        final(cpu).current() == old(cpu).current(),
        ready(old(rec).block, old(cpu).caps()) ==> ready(final(rec).block, old(cpu).caps()),
        bus.of_side(final(last)@),
        final(last)@.writes.made() == final(steps)@.writes(),
        concluded(*old(rec), *final(rec), info, held, h),
        h is Paging ==> !final(cpu).linear().contains(final(rec).block.guest().vp_tag),
{
    let ghost caps = cpu.caps();
    match h {
        Handled::Raise { vector, error_code } => {
            // Delivering a fault pushes RFLAGS with RF set, so that the instruction's retry skips
            // an instruction breakpoint on it, but an injection pushes RFLAGS as it is (SDM Vol.
            // 3A §6.12.1), so hv sets RF, as `reflection` records it for the faults that hv
            // reflects.
            let rflags = rec.block.reg(Reg::Rflags);
            let ghost b = rec.block;
            rec.block.set_reg(Reg::Rflags, rflags | RFLAGS_RF);
            proof {
                if ready(b, caps) {
                    proofs::lemma_set(b, rec.block, caps, Reg::Rflags, rflags | RFLAGS_RF);
                }
            }
            reassert(bus, rec.apic, carried, info.interrupted, last, steps);
            reassert(bus, rec.apic, carried, held, last, steps);
            // In real mode no exception pushes an error code, and VM entry refuses to deliver one
            // there (SDM Vol. 3C §27.2.1.3).
            let error_code = if rec.block.reg(Reg::Cr0) & 1 != 0 {
                error_code
            } else {
                None
            };
            rec.redo = Some(Injection::Exception { vector, error_code });
        },
        _ => {
            if let Handled::Paging = h {
                cpu.flush(Flush::Vp(rec.block.vp_tag()));
            }
            rec.redo = keep(bus, rec.apic, carried, info.interrupted, held, last, steps);
        },
    }
    proof {
        reveal(concluded);
        assert(concluded(*old(rec), *rec, info, held, h));
    }
}

/// Handles exit `info` of the child's VP of record `rec`, which `route` sends to hv, and which is
/// none of an exception, a stage B VP's HLT, and a stage B VP's access to its vLAPIC: an MSR
/// access (`msr_exit`), a VMCALL whose registers are `served` (`call_exit`), a control-register
/// access (`cr_exit`), CPUID (`cpuid_exit`), or an exit that `own::handle` handles (`vmm_exit`).
/// None goes to the VMM, as `handles` says (`vmm::lemma_host_handles`). The run's log, `calls`, has
/// every call that the exit asks for (`spec::served_calls`). Its own function, so that `handle_exit`'s
/// query sees only this function's frame of the record and its `!(h is Vmm)` (#2483).
#[allow(clippy::too_many_arguments, reason = "`handle_exit`'s, but for what only it uses")]
fn served_exit<B: ControlBlock, H: Host<B>>(
    rec: &mut Record<B>,
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<B>, H::Memory, H::Kicks>,
    info: ExitInfo,
    served: Option<CallRegs>,
    read: &mut Ghost<HostRead>,
    calls: &mut Tracked<Calls>,
    regs: &mut Tracked<Held>,
) -> (h: Handled)
    requires
        old(rec).wf(),
        old(rec).areas::<H::Memory>(),
        info.wf(),
        served matches Some(c) ==> fast::of_vmcall(c, old(rec).block.guest()),
        handles(old(rec).block.guest(), old(rec).apic, Disposition::Handle, info.exit),
        !(info.exit is Exception),
        !(old(rec).apic && info.exit is Hlt),
        old(rec).apic ==> (info.exit matches Exit::Msr { msr, .. } ==> !spec_apic_msr(msr)),
    ensures
        final(rec).wf(),
        final(rec).keeps_areas(*old(rec)),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        forall|caps: Caps| #[trigger] ready(old(rec).block, caps) ==> ready(final(rec).block, caps),
        final(rec).limits == old(rec).limits,
        xcr0_ok(old(rec).xcr0, old(rec).limits.features) ==> xcr0_ok(
            final(rec).xcr0,
            old(rec).limits.features,
        ),
        steady(*old(rec), *final(rec)),
        !(h is Vmm),
        serves(
            *old(rec),
            *final(rec),
            info,
            served,
            final(read)@,
            <H::Memory as Blocks<B>>::backend() == Backend::Svm,
            h,
        ),
        final(calls)@.made() == spec::served_calls(
            old(calls)@.made(),
            old(rec).block.guest(),
            info.exit,
            final(read)@,
        ),
        Switched::of(old(regs)@, *old(rec)).reloads::<B>(Switched::of(final(regs)@, *final(rec))),
{
    let ghost syscfg = <H::Memory as Blocks<B>>::backend() == Backend::Svm;
    match info.exit {
        Exit::Msr { msr, write } => {
            let h = msr_exit(rec, host, bus, info, msr, write, read, calls, regs);
            proof {
                reveal(serves);
                assert(serves(*old(rec), *rec, info, served, read@, syscfg, h));
            }
            h
        },
        Exit::Hypercall => {
            let h = call_exit(rec, host, bus, served, info.insn_len, read);
            proof {
                reveal(serves);
                assert(serves(*old(rec), *rec, info, served, read@, syscfg, h));
            }
            h
        },
        Exit::CrAccess { cr, op } => {
            let h = cr_exit::<B, H::Memory>(rec, cr, op, info.insn_len);
            proof {
                reveal(serves);
                assert(serves(*old(rec), *rec, info, served, read@, syscfg, h));
            }
            h
        },
        Exit::Cpuid => {
            let ghost before = *rec;
            let h = cpuid_exit::<B, H::Memory>(rec, info.insn_len);
            proof {
                reveal(serves);
                assert(cpuid_served(before, *rec, info.insn_len));
                assert(serves(*old(rec), *rec, info, served, read@, syscfg, h));
            }
            h
        },
        _ => {
            proof {
                vmm::lemma_host_handles(
                    rec.block.guest(),
                    rec.apic,
                    Disposition::Handle,
                    info.exit,
                );
            }
            let h = vmm_exit(rec, host, info, calls, regs);
            proof {
                reveal(serves);
                assert(serves(*old(rec), *rec, info, served, read@, syscfg, h));
            }
            h
        },
    }
}

/// Shuts the VP of record `rec` down where the reflection of exception exit `info`, from the
/// state `before` that the guest's deliveries record, shuts it down (`Reflection::Shutdown`): the
/// exception failed no VM entry, so it and the delivery that the exit cut short combine to a
/// shutdown. It clears the record's delivery to redo and sets the guest's activity to a shutdown,
/// as `reflected_off` says, and keeps a ready block ready. Apart from `handle_exit`, so that its
/// proof sees only these ensures.
fn reflect_off<B: ControlBlock>(
    rec: &mut Record<B>,
    Ghost(info): Ghost<ExitInfo>,
    Ghost(before): Ghost<Recorded>,
    Ghost(caps): Ghost<Caps>,
)
    requires
        old(rec).wf(),
        info.exit is Exception,
        reflection(info, before, false) is Shutdown,
    ensures
        final(rec).wf(),
        final(rec).keeps_areas(*old(rec)),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        final(rec).limits == old(rec).limits,
        final(rec).xcr0 == old(rec).xcr0 && final(rec).msrs == old(rec).msrs,
        ready(old(rec).block, caps) ==> ready(final(rec).block, caps),
        reflected_off(*old(rec), *final(rec), info),
{
    rec.redo = None;
    let ghost b = rec.block;
    rec.block.set_activity(Activity::Shutdown);
    proof {
        if ready(b, caps) {
            proofs::lemma_shut(b, rec.block, caps);
        }
        reveal(reflected_off);
    }
}

/// Injects the exception of exit `info` that hv reflects into the VP of record `rec`, where its
/// reflection from the state that the guest records injects `now` and records `recorded`
/// (`Reflection::Inject`): it records `recorded` in the guest and makes `now` the record's
/// delivery to redo, as `reflected_on` says, and keeps a ready block ready. Apart from
/// `handle_exit`, as `reflect_off` is.
fn reflect_on<B: ControlBlock>(
    rec: &mut Record<B>,
    Ghost(info): Ghost<ExitInfo>,
    Ghost(caps): Ghost<Caps>,
    now: Injection,
    recorded: Recorded,
)
    requires
        old(rec).wf(),
        info.wf(),
        info.exit is Exception,
        reflection(info, recorded_of(old(rec).block.guest()), false) matches Reflection::Inject {
            now: n,
            recorded: r,
            ..
        } && n == now && r == recorded,
    ensures
        final(rec).wf(),
        final(rec).keeps_areas(*old(rec)),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        final(rec).limits == old(rec).limits,
        final(rec).xcr0 == old(rec).xcr0 && final(rec).msrs == old(rec).msrs,
        ready(old(rec).block, caps) ==> ready(final(rec).block, caps),
        steady(*old(rec), *final(rec)),
        reflected_on(*old(rec), *final(rec), info),
        final(rec).redo == Some(now),
{
    record(&mut rec.block, recorded);
    rec.redo = Some(now);
    proof {
        reveal(reflected_on);
    }
}

/// hv's handling of a child's MOV to or from a control register, from record `ran` to `mid` with
/// result `h` (`serves`), and then to `rec` as `settle_exit` ends it (`concluded`), leaves the CPU,
/// which may cache guest-linear translations under the VP tags `linear`, none of the VP's if the
/// MOV turned paging on or off or changed CR4 (`spec::paging_flushed`): `settle_exit` flushes where
/// `h` asks for it, and `h` does there.
proof fn lemma_paging<B: ControlBlock>(
    ran: Record<B>,
    mid: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
    held: Option<Injection>,
    served: Option<CallRegs>,
    read: HostRead,
    syscfg: bool,
    h: Handled,
    linear: Set<u64>,
)
    requires
        serves(ran, mid, info, served, read, syscfg, h),
        concluded(mid, rec, info, held, h),
        info.exit is CrAccess,
        h is Paging ==> !linear.contains(rec.block.guest().vp_tag),
    ensures
        spec::paging_flushed(ran.block.guest(), rec.block.guest(), linear),
{
    reveal(serves);
    reveal(concluded);
    reveal(spec::paging_flushed);
    B::lemma_fixed();
    let (g, f0) = (ran.block.guest(), B::spec_fixed().cr0);
    if let Exit::CrAccess { op: CrOp::Write { gpr }, .. } = info.exit {
        let (value, cr0) = (spec::source(g, gpr), g.reg(Reg::Cr0));
        let after = hv_hwspec::cr::cr0_after_mov(value);
        assert(CHILD_CR0 == 0x6000_0000) by (compute_only);
        assert(after & 0x8000_0000 == value & 0x8000_0000) by (bit_vector)
            requires
                after == (value & 0xe005_003fu64) | 0x10,
        ;
        assert(((after & !0x6000_0000u64) | f0) & 0x8000_0000 == after & 0x8000_0000)
            by (bit_vector)
            requires
                f0 & !0x20u64 == 0,
        ;
        assert((value & (1u64 << 31u64) != 0) == (cr0 & (1u64 << 31u64) != 0) ==> value
            & 0x8000_0000 == cr0 & 0x8000_0000) by (bit_vector);
    }
}

/// What hv leaves of exit `e`, which disposition `d` routes and `handle_exit` handled: `e` has the
/// record that the VP ran to the exit with, and the one that the handling left, and the run goes on, or
/// ends as `r` says. Each kind of exit has its own: one that hv forwards, or has nothing to do for
/// (`redone`), one that shuts the VP down (`shut_off`), a stage A VP's HLT (`halted_off`), an exception
/// that hv reflects, and one that hv serves itself (`serves_itself`), with the call registers `served`,
/// what hv read of the host, `read`, and whether the CPUs have SYSCFG, `syscfg`. Of a stage B VP's HLT
/// and its accesses to its vLAPIC, the run's steps say it (`Steps::finishes`).
/// The run's calls of its host were `log.0` at the exit, and are `log.1` now: only an exit that hv
/// serves itself may ask for more (`spec::served_calls`), and an NMI's, which hv's NMI handler takes
/// (`Host::nmi`). Opaque, so that `finish_exit` passes it on to
/// `exit_ended`, which goes through the kinds.
#[verifier::opaque]
pub open spec fn handled_as<B: ControlBlock>(
    d: Disposition,
    e: Exited<B>,
    r: Option<(Stop, bool)>,
    served: Option<CallRegs>,
    read: HostRead,
    syscfg: bool,
    log: (Seq<Call>, Seq<Call>),
) -> bool {
    let x = e.info.exit;
    let on = r is None || r == Some((Stop::Interrupted, true));
    &&& leads(d, e.info, r)
    &&& forwarded(d, x) || passed(d) ==> redone(e.ran, e.rec, e.info, e.held)
    &&& shuts(d, x) ==> shut_off(e.ran, e.rec, e.info, e.held)
    &&& halts_out(d, x) ==> halted_off(e.ran, e.rec, e.info, e.held)
    &&& serves_itself(e.ran.apic, d, x) ==> {
        &&& on || r == Some((Stop::Shutdown, false))
        &&& on ==> steady(e.ran, e.rec)
        &&& on && x is Exception ==> reflected_on(e.ran, e.rec, e.info)
        &&& !on ==> reflected_off(e.ran, e.rec, e.info)
        &&& answers(x) ==> r is None && e.answered(served, read)
        &&& !(x is Exception) ==> r is None && e.effected(served, read, syscfg)
    }
    &&& log.1 == if serves_itself(e.ran.apic, d, x) {
        spec::served_calls(log.0, e.ran.block.guest(), x, read)
    } else if d is Nmi {
        log.0.push(Call::Nmi)
    } else {
        log.0
    }
}

/// Handles exit `info` that an entry of the child's VP of record `rec` on `cpu` returned, as
/// `Processor::enter` ensures of it (`returned`), which `route` sends to `disposition`, with `held`
/// the delivery that the entry held back, `carried` the PIC's vector of a stage B VP's delivery
/// (`Pic::carried`), which the handling never gives to the vLAPIC, and `left` the PIC's vector in
/// its run page (`Pic::left`), which a stage B VP's HLT reads (`halt_exit`), both as the entry's
/// plan left them (`pic_from`, which `entry` witnesses), and `served` the registers of a VMCALL
/// that hv serves (`fast::served`), and leaves in `read` what it read of the host to answer a
/// synthetic MSR (`synthetic_exit`): hv handles the exit itself and the VP runs again (None), or
/// the run stops, for the reason that it returns, and with whether hv handled this exit itself
/// first. It keeps a ready block ready, so its caller, `finish_exit`, sees only these ensures of
/// each exit's handling, and `last` takes the last entry of the handling's holds of a stage B VP's
/// APIC side, if it holds the side. The run stays at the exit, and its steps (`steps`) take what the
/// handling gave back, and a stage B VP's halt or access to its vLAPIC, which alone change the record
/// there; `finish_exit` adds the exit's own step. The run's log, `calls`, has the calls that the exit
/// asks for (`handled_as`).
#[allow(clippy::too_many_arguments, reason = "the exit, its route, and the run's deliveries")]
#[verifier::spinoff_prover]
fn handle_exit<P: Processor, H: Host<P::Block>>(
    cpu: &mut P,
    rec: &mut Record<P::Block>,
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<P::Block>, H::Memory, H::Kicks>,
    info: ExitInfo,
    disposition: Disposition,
    held: Option<Injection>,
    carried: Option<u8>,
    left: Option<u8>,
    Ghost(entry): Ghost<Late<P::Block>>,
    served: Option<CallRegs>,
    read: &mut Ghost<HostRead>,
    wake: &mut Option<WakeSet>,
    last: &mut Tracked<Last>,
    steps: &mut Ghost<Steps<P::Block>>,
    calls: &mut Tracked<Calls>,
    regs: &mut Tracked<Held>,
) -> (r: Option<(Stop, bool)>)
    requires
        old(rec).wf(),
        old(rec).areas::<H::Memory>(),
        info.wf(),
        len_fits(info.interrupted),
        len_fits(held),
        reports(info, old(rec).block.exit_report()),
        returned(*old(cpu), old(rec).block, info),
        left matches Some(v) ==> 16 <= v,
        pic_from(entry, *old(rec), carried, left),
        *old(wake) == None,
        served matches Some(c) ==> fast::of_vmcall(c, old(rec).block.guest()),
        bus.of_side(old(last)@),
        old(last)@.writes.made() == old(steps)@.writes(),
        handles(old(rec).block.guest(), old(rec).apic, disposition, info.exit),
        ready(old(rec).block, old(cpu).caps()),
        limits_ok(old(rec).table(), old(rec).limits),
        old(steps)@.at_exit(*old(rec), left, info, held, carried),
        old(steps)@.did().own.undone(),
    ensures
        if disposition is Handle && !serves_itself(old(rec).apic, disposition, info.exit) {
            &&& !final(steps)@.did().own.undone()
            &&& final(steps)@.finishes(*final(rec), info, held, r)
        } else {
            final(steps)@.did().own == old(steps)@.did().own
        },
        final(steps)@.quiet_since(old(steps)@),
        final(steps)@.at_exit(final(steps)@.rec(), left, info, held, carried),
        final(steps)@.gave(
            old(steps)@,
            displaced(info.interrupted, held, carried, final(rec).redo),
        ),
        final(steps)@.rec().apic == old(rec).apic,
        serves_itself(old(rec).apic, disposition, info.exit) || !(disposition is Handle)
            ==> final(steps)@.rec() == *old(rec),
        *final(wake) != None ==> r == Some((Stop::Interrupted, true)),
        *final(wake) matches Some(w) ==> bits(w).contains(true),
        final(rec).wf(),
        final(rec).keeps_areas(*old(rec)),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        final(cpu).cpu() == old(cpu).cpu(),
        final(cpu).caps() == old(cpu).caps(),
        final(cpu).entry_caps() == old(cpu).entry_caps(),
        final(cpu).runs_on() == old(cpu).runs_on(),
        final(cpu).runs() == old(cpu).runs(),
        Switched::of(old(regs)@, *old(rec)).reloads::<P::Block>(
            Switched::of(final(regs)@, *final(rec)),
        ),
        final(cpu).current() == old(cpu).current(),
        ready(old(rec).block, old(cpu).caps()) ==> ready(final(rec).block, old(cpu).caps()),
        final(rec).limits == old(rec).limits,
        r is None ==> final(rec).block.guest().activity == old(rec).block.guest().activity,
        xcr0_ok(old(rec).xcr0, old(rec).limits.features) ==> xcr0_ok(
            final(rec).xcr0,
            old(rec).limits.features,
        ),
        bus.of_side(final(last)@),
        final(last)@.writes.made() == final(steps)@.writes(),
        handled_as(
            disposition,
            Exited { ran: *old(rec), rec: *final(rec), info, held },
            r,
            served,
            final(read)@,
            <H::Memory as Blocks<P::Block>>::backend() == Backend::Svm,
            (old(calls)@.made(), final(calls)@.made()),
        ),
        serves_itself(old(rec).apic, disposition, info.exit) && info.exit is CrAccess
            ==> spec::paging_flushed(
            old(rec).block.guest(),
            final(rec).block.guest(),
            final(cpu).linear(),
        ),
{
    proof {
        reveal(handled_as);
    }
    // A stage B VP's HLT is hv's to complete and decide on.
    if let (Disposition::Handle, Exit::Hlt, true) = (disposition, info.exit, rec.apic) {
        proof {
            lemma_child_guest(*rec, cpu.caps());
        }
        return halt_exit(rec, host, bus, info, held, carried, left, Ghost(entry), last, steps);
    }
    let ghost caps = cpu.caps();
    if let Disposition::Handle = disposition {
        if let Exit::Exception { .. } = info.exit {
            let before = recorded_by(&rec.block);
            match reflection(info, before, false) {
                Reflection::Inject { now, after, recorded, to_root } => {
                    reflect_on(rec, Ghost(info), Ghost(caps), now, recorded);
                    reassert(bus, rec.apic, carried, after, last, steps);
                    reassert(bus, rec.apic, carried, held, last, steps);
                    // The run ends at one of hv's bounds, after hv handled this exit itself.
                    if to_root {
                        return Some((Stop::Interrupted, true));
                    }
                },
                Reflection::Shutdown => {
                    reassert(bus, rec.apic, carried, held, last, steps);
                    reflect_off(rec, Ghost(info), Ghost(before), Ghost(caps));
                    return Some((Stop::Shutdown, false));
                },
            }
        } else {
            // A stage B VP's accesses to its vLAPIC, which hv serves whatever the policy holds.
            let apic = if rec.apic {
                vlapic_op(info.exit)
            } else {
                None
            };
            let h = if let Some((access, gpr)) = apic {
                proof {
                    lemma_child_guest(*rec, caps);
                }
                let (outcome, receivers, _) = vlapic_access::<P, _, _, _>(
                    rec,
                    bus,
                    access,
                    Ghost(crate::apic::access::spec::access_view(access)),
                    gpr,
                    info.insn_len,
                    0,
                    host.tsc(),
                    Ghost(info),
                    Ghost(*cpu),
                    last,
                    steps,
                    Ghost((left, held, carried)),
                );
                if let Some(w) = receivers {
                    *wake = Some(w);
                    settle_exit::<P, H>(
                        cpu,
                        rec,
                        bus,
                        info,
                        held,
                        carried,
                        Handled::Done,
                        last,
                        steps,
                    );
                    return Some((Stop::Interrupted, true));
                }
                match outcome {
                    Outcome::Fault => Handled::Raise { vector: 13, error_code: Some(0) },
                    // hv completed the EOI, which the VMM's IOAPIC takes.
                    Outcome::Written(Effect::EoiBroadcast(vector)) => {
                        settle_exit::<P, H>(
                            cpu,
                            rec,
                            bus,
                            info,
                            held,
                            carried,
                            Handled::Done,
                            last,
                            steps,
                        );
                        return Some((Stop::ApicEoi { vector }, true));
                    },
                    // The run ends as hv's own return, and the VP makes the access again.
                    Outcome::Gone => {
                        settle_exit::<P, H>(
                            cpu,
                            rec,
                            bus,
                            info,
                            held,
                            carried,
                            Handled::Done,
                            last,
                            steps,
                        );
                        return Some((Stop::Interrupted, false));
                    },
                    // A completed access, including an ICR that didn't wake a sleeping receiver.
                    _ => Handled::Done,
                }
            } else {
                // Each exit kind's handling is a function of its own, which keeps this function's
                // frame of the record, so that this query only routes (#2483).
                served_exit(rec, host, bus, info, served, read, calls, regs)
            };
            if let Handled::Vmm = h {
                rec.redo = keep(bus, rec.apic, carried, info.interrupted, held, last, steps);
                return Some((Stop::Exit(info), false));
            }
            let ghost mid = *rec;
            settle_exit::<P, H>(cpu, rec, bus, info, held, carried, h, last, steps);
            proof {
                let syscfg = <H::Memory as Blocks<P::Block>>::backend() == Backend::Svm;
                if apic is None && answers(info.exit) {
                    lemma_answer(*old(rec), mid, *rec, info, held, served, read@, syscfg, h);
                }
                if apic is None {
                    lemma_effect(*old(rec), mid, *rec, info, held, served, read@, syscfg, h);
                    if info.exit is CrAccess {
                        lemma_paging(
                            *old(rec),
                            mid,
                            *rec,
                            info,
                            held,
                            served,
                            read@,
                            syscfg,
                            h,
                            cpu.linear(),
                        );
                    }
                }
            }
        }
        None
    } else {
        unserved_exit(
            rec,
            host,
            bus,
            info,
            disposition,
            held,
            carried,
            last,
            Ghost(caps),
            steps,
            calls,
        )
    }
}

/// Handles exit `info` for `handle_exit`, whose parameters and result it has, where `route` doesn't
/// have hv handle it itself (`disposition`). hv keeps the delivery to redo (`keep`), and the run
/// stops: for the root, with the VP shut down, or to stop the machine. Or the VP runs again (None):
/// after an NMI, one of hv's own windows, an INIT, or a nested fault that the partition's tables no
/// longer cause. Its own function, so that `handle_exit`'s proof has one path for all of these
/// exits (#3034). The run's log, `calls`, takes an NMI's (`Host::nmi`).
#[allow(clippy::too_many_arguments, reason = "`handle_exit`'s")]
fn unserved_exit<B: ControlBlock, H: Host<B>>(
    rec: &mut Record<B>,
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<B>, H::Memory, H::Kicks>,
    info: ExitInfo,
    disposition: Disposition,
    held: Option<Injection>,
    carried: Option<u8>,
    last: &mut Tracked<Last>,
    Ghost(caps): Ghost<Caps>,
    steps: &mut Ghost<Steps<B>>,
    calls: &mut Tracked<Calls>,
) -> (r: Option<(Stop, bool)>)
    requires
        !(disposition is Handle),
        old(rec).wf(),
        info.wf(),
        len_fits(info.interrupted),
        len_fits(held),
        bus.of_side(old(last)@),
        old(last)@.writes.made() == old(steps)@.writes(),
        old(steps)@.exiting(carried),
        old(steps)@.rec().apic == old(rec).apic,
    ensures
        final(steps)@.still(old(steps)@, carried),
        final(steps)@.gave(
            old(steps)@,
            displaced(info.interrupted, held, carried, final(rec).redo),
        ),
        final(rec).wf(),
        final(rec).keeps_areas(*old(rec)),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        ready(old(rec).block, caps) ==> ready(final(rec).block, caps),
        final(rec).limits == old(rec).limits,
        r is None ==> final(rec).block.guest().activity == old(rec).block.guest().activity,
        final(rec).xcr0 == old(rec).xcr0 && final(rec).msrs == old(rec).msrs,
        bus.of_side(final(last)@),
        final(last)@.writes.made() == final(steps)@.writes(),
        forwarded(disposition, info.exit) || passed(disposition) ==> redone(
            *old(rec),
            *final(rec),
            info,
            held,
        ),
        leads(disposition, info, r),
        shuts(disposition, info.exit) ==> shut_off(*old(rec), *final(rec), info, held),
        halts_out(disposition, info.exit) ==> halted_off(*old(rec), *final(rec), info, held),
        final(calls)@.made() == if disposition is Nmi {
            old(calls)@.made().push(Call::Nmi)
        } else {
            old(calls)@.made()
        },
{
    reveal(redone);
    let ghost ok = ready(rec.block, caps);
    rec.redo = keep(bus, rec.apic, carried, info.interrupted, held, last, steps);
    match disposition {
        // If a kick sent the NMI, what it came for was there first. So the run finds it before
        // its next entry, as it does an NMI that hv then owes the root (`run`).
        Disposition::Nmi => {
            host.nmi(calls);
            None
        },
        Disposition::ToRoot => match info.exit {
            Exit::ExternalInterrupt => Some((Stop::Interrupted, false)),
            Exit::NestedFault { gpa, access, reserved, .. } => {
                if reserved && host.malformed(gpa) {
                    Some((Stop::Reset, false))
                } else if !reserved && host.spurious(gpa, access) {
                    None
                } else {
                    Some((Stop::Exit(info), false))
                }
            },
            Exit::Hlt => {
                let ghost b = rec.block;
                complete(&mut rec.block, info.insn_len);
                proof {
                    if ok {
                        assert(ready(rec.block, caps)) by {
                            proofs::lemma_completed(b, rec.block, caps, info.insn_len);
                        }
                    }
                    reveal(halted_off);
                }
                Some((Stop::Exit(info), false))
            },
            Exit::TripleFault | Exit::Unsupported { .. } => {
                let ghost b = rec.block;
                rec.block.set_activity(Activity::Shutdown);
                proof {
                    if ok {
                        assert(ready(rec.block, caps)) by {
                            proofs::lemma_shut(b, rec.block, caps);
                        }
                    }
                    reveal(shut_off);
                }
                Some((Stop::Shutdown, false))
            },
            _ => Some((Stop::Exit(info), false)),
        },
        Disposition::Reset => {
            if let Exit::MachineCheck { .. } = info.exit {
                Some((Stop::MachineCheck, false))
            } else {
                Some((Stop::Reset, false))
            }
        },
        Disposition::Deliver | Disposition::Drop => None,
        // `Hypercall` is the root's: `route` gives it no child's exit.
        _ => Some((Stop::Exit(info), false)),
    }
}

/// Ends the handling of exit `e`, which disposition `d` routes, in the run's steps, which were `start`
/// at the exit and `steps` once hv handled it: `page_exit` did (`page`), or `handle_exit`
/// (`handled_as`, with the record that it left, `handled`), and the run goes on, or ends as `r` says. The
/// PIC's vectors go where `b` says, and then comes the exit's own step, with the fact that its kind has. For
/// a stage B VP's HLT or access to its vLAPIC, whose work the steps have already, that's how the work left
/// the VP (`Steps::finishes`, `Step::Finished`). The steps then ask for the calls that the run made of its
/// host, `log.1`, if they asked for the ones before the exit, `log.0`. Its own function, so that
/// `finish_exit`'s query doesn't go through the kinds of exits.
#[verifier::spinoff_prover]
proof fn exit_ended<P: Processor>(
    start: Steps<P::Block>,
    steps: Steps<P::Block>,
    cpu: P,
    d: Disposition,
    e: Exited<P::Block>,
    handled: Record<P::Block>,
    page: Option<Option<(Stop, bool)>>,
    r: Option<(Stop, bool)>,
    b: PicBack,
    served: Option<CallRegs>,
    read: HostRead,
    syscfg: bool,
    log: (Seq<Call>, Seq<Call>),
) -> (s: Steps<P::Block>)
    requires
        routed(e.ran.apic, d, e.info.exit),
        e.info.wf(),
        reports(e.info, e.report()),
        returned(cpu, e.ran.block, e.info),
        ready(e.ran.block, cpu.caps()),
        child_exits(e.ran.block.guest()),
        features_hosted(e.ran),
        limits_ok(e.ran.table(), e.ran.limits),
        e.rec == (Record { redo_pic: e.rec.redo_pic, ..handled }),
        e.rec.redo_pic == spec_is_pic(e.rec.redo, b.carried),
        b.ok(),
        b.interrupted == e.info.interrupted,
        b.held == e.held,
        b.redo == e.rec.redo,
        start.did().fresh(),
        start.did().asked matches Some(a) && a.route(start.did().vmms) == d && a.exit == e.info.exit
            && a.apic == e.ran.apic && a.of(e.ran.block.guest()) && a.served() == served is Some,
        hands_window(d, e.info.exit, start.did().vmms),
        steps.quiet_since(start),
        start.calls() == log.0,
        steps.at_exit(steps.rec(), b.left, e.info, e.held, b.carried),
        steps.gave(start, displaced(e.info.interrupted, e.held, b.carried, e.rec.redo)),
        steps.rec().apic == e.ran.apic,
        match page {
            Some(q) => {
                &&& r == q
                &&& log.1 == log.0
                &&& d is ToRoot && e.ran.apic && may_be_page(e.info.exit)
                &&& steps.finishes(handled, e.info, e.held, r)
                &&& r matches Some((stop, true)) ==> stop is Interrupted || stop is ApicEoi
                &&& r matches Some((stop, false)) ==> {
                    &&& stop is Interrupted
                    &&& steps.did().own is Ends
                    &&& steps.rec() == e.ran
                    &&& redone(e.ran, handled, e.info, e.held)
                }
            },
            None => {
                &&& handled_as(d, Exited { rec: handled, ..e }, r, served, read, syscfg, log)
                &&& if d is Handle && !serves_itself(e.ran.apic, d, e.info.exit) {
                    !steps.did().own.undone() && steps.finishes(handled, e.info, e.held, r)
                } else {
                    &&& steps.rec() == e.ran
                    &&& steps.did().own is Not || steps.did().own is Claimed && may_be_page(
                        e.info.exit,
                    )
                }
            },
        },
    ensures
        s.first() == start.first(),
        s.on() == start.on(),
        s.written == start.written,
        s.calls() == log.1,
        s.writes() == steps.writes(),
        !s.gated() && !s.refused(),
        s.entries() == start.entries(),
        r is None ==> s.ends(e.rec, b.back, Phase::Out, None),
        r matches Some((stop, _)) ==> s.ends(e.rec, b.back, Phase::Out, Some(stop)),
        serves_itself(e.ran.apic, d, e.info.exit) ==> r is None || r == Some(
            (Stop::Interrupted, true),
        ) || r == Some((Stop::Shutdown, false)),
{
    reveal(handled_as);
    let (ran, rec, info, held) = (e.ran, e.rec, e.info, e.held);
    let (mid, did, carried) = (steps.rec(), steps.did(), b.carried);
    let own = serves_itself(ran.apic, d, info.exit);
    lemma_child_guest(ran, cpu.caps());
    let stop = match r {
        Some((stop, _)) => Some(stop),
        None => None,
    };
    assert(did.back =~= displaced(info.interrupted, held, carried, rec.redo));
    let phase = Phase::Exited { info, held, carried, did };
    let settled = Did { pic: Some(rec.redo), ..did };
    let after = Phase::Exited { info, held, carried, did: settled };
    let from = Point { rec: mid, left: b.back, phase: after };
    let steps = steps.add(mid, b.left, phase, Step::PicBack(b), from);
    let to = Point { rec, left: b.back, phase: Phase::Out };
    if forwarded(d, info.exit) && (page is None && r is Some || (r matches Some((_, false)))) {
        lemma_redone(ran, handled, rec, info, held);
        exited(cpu, e);
        steps.add(mid, b.back, after, Step::Forwarded(e, stop->Some_0), to)
    } else if forwarded(d, info.exit) && page is None || passed(d) {
        lemma_redone(ran, handled, rec, info, held);
        went_on(cpu, e);
        assert(passes(info.exit, did.vmms) && (d is Nmi) == (info.exit is Nmi)) by {
            reveal(routed);
        }
        steps.add(mid, b.back, after, Step::Passed(e), to)
    } else if shuts(d, info.exit) {
        lemma_shut_off(ran, handled, rec, info, held);
        shut_down(cpu, e);
        steps.add(mid, b.back, after, Step::Shut(e), to)
    } else if halts_out(d, info.exit) {
        // `route` has hv handle a stage B VP's HLT.
        assert(!ran.apic) by {
            reveal(routed);
        }
        lemma_halted_off(ran, handled, rec, info, held);
        halted_out(cpu, e);
        steps.add(mid, b.back, after, Step::Forwarded(e, stop->Some_0), to)
    } else if own && r == Some((Stop::Shutdown, false)) {
        lemma_reflected_off(ran, handled, rec, info, held);
        reflected_shut(e);
        steps.add(mid, b.back, after, Step::Reflected(e), to)
    } else if own {
        reveal(Exited::served);
        if answers(info.exit) {
            lemma_answered_pic(ran, handled, rec, info, held, served, read);
        }
        if info.exit is Exception {
            lemma_reflected_on(ran, handled, rec, info, held);
        } else {
            lemma_effected_pic(ran, handled, rec, info, held, served, read, syscfg);
        }
        let x = Served { exited: e, calls: served, read, syscfg };
        handled_itself(x);
        let s = steps.add(mid, b.back, after, Step::Served(x), to);
        if r is Some {
            returned_early(s, rec, b.back, Reach::Unasked)
        } else {
            s
        }
    } else {
        // `route` stops the machine for a child's exit only where that's `fatal`, and gives none to
        // `Hypercall`, which is the root's.
        assert(d is Reset ==> info.exit is MachineCheck || info.exit is NestedMisconfig) by {
            reveal(routed);
        }
        assert(!(d is Hypercall)) by {
            reveal(routed);
        }
        let step = if stop matches Some(s) && fatal(info.exit, s) {
            Step::Halt(stop->Some_0, false)
        } else {
            lemma_concluded_pic(mid, handled, rec, info, held, did.own.handled());
            Step::Finished(stop)
        };
        steps.add(mid, b.back, after, step, to)
    }
}

/// Handles exit `info` that the entry returned (`returned`) as `handle_exit` does, or a stage B
/// VP's access to its xAPIC page as `page::page_exit` does, with its result, and then settles the
/// run's PIC vectors `pic`, as the entry's plan left them (`pic_from`, which `entry` witnesses),
/// which it returns: a vector that the handling displaced goes back to the run page
/// (`Pic::handled`), and the record's PIC mark follows. If the run then returns the CPU to the root
/// after an exit that it forwards, or goes on after one that it passed over, it states what the run
/// left of the VP, for the proofs (`exited`, `went_on`). The run's log, `calls`, has exactly the calls
/// that its steps ask for (`Steps::calls`). Its own function, so that `run`'s loop, whose proof it made
/// too costly, doesn't see what such an exit leaves of the record (`redone`).
#[allow(clippy::too_many_arguments, reason = "`handle_exit`'s, with the run's PIC vectors")]
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn finish_exit<P: Processor, H: Host<P::Block>>(
    cpu: &mut P,
    rec: &mut Record<P::Block>,
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<P::Block>, H::Memory, H::Kicks>,
    info: ExitInfo,
    disposition: Disposition,
    held: Option<Injection>,
    pic: Pic,
    Ghost(entry): Ghost<Late<P::Block>>,
    served: Option<CallRegs>,
    wake: &mut Option<WakeSet>,
    last: &mut Tracked<Last>,
    steps: &mut Ghost<Steps<P::Block>>,
    calls: &mut Tracked<Calls>,
    regs: &mut Tracked<Held>,
) -> (r: (Option<(Stop, bool)>, Pic))
    requires
        old(calls)@.made() == old(steps)@.calls(),
        old(steps)@.at_exit(*old(rec), pic.left, info, held, pic.carried),
        old(steps)@.did().fresh(),
        old(steps)@.did().asked matches Some(a) && a.route(old(steps)@.did().vmms) == disposition
            && a.exit == info.exit && a.apic == old(rec).apic && a.of(old(rec).block.guest())
            && a.served() == served is Some,
        hands_window(disposition, info.exit, old(steps)@.did().vmms),
        old(rec).wf(),
        old(rec).areas::<H::Memory>(),
        info.wf(),
        len_fits(info.interrupted),
        len_fits(held),
        reports(info, old(rec).block.exit_report()),
        returned(*old(cpu), old(rec).block, info),
        old(steps)@.now() == (old(cpu).cpu(), old(cpu).runs().len()),
        pic.wf(),
        pic_from(entry, *old(rec), pic.carried, pic.left),
        *old(wake) == None,
        served matches Some(c) ==> fast::of_vmcall(c, old(rec).block.guest()),
        bus.of_side(old(last)@),
        old(last)@.writes.made() == old(steps)@.writes(),
        handles(old(rec).block.guest(), old(rec).apic, disposition, info.exit),
        routed(old(rec).apic, disposition, info.exit),
        ready(old(rec).block, old(cpu).caps()),
        features_hosted(*old(rec)),
        limits_ok(old(rec).table(), old(rec).limits),
    ensures
        *final(wake) != None ==> r.0 == Some((Stop::Interrupted, true)),
        *final(wake) matches Some(w) ==> bits(w).contains(true),
        final(rec).wf(),
        final(rec).keeps_areas(*old(rec)),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        final(cpu).cpu() == old(cpu).cpu(),
        final(cpu).caps() == old(cpu).caps(),
        final(cpu).entry_caps() == old(cpu).entry_caps(),
        final(cpu).runs_on() == old(cpu).runs_on(),
        final(cpu).runs() == old(cpu).runs(),
        Switched::of(old(regs)@, *old(rec)).reloads::<P::Block>(
            Switched::of(final(regs)@, *final(rec)),
        ),
        final(cpu).current() == old(cpu).current(),
        ready(old(rec).block, old(cpu).caps()) ==> ready(final(rec).block, old(cpu).caps()),
        final(rec).limits == old(rec).limits,
        r.0 is None ==> final(rec).block.guest().activity == old(rec).block.guest().activity,
        xcr0_ok(old(rec).xcr0, old(rec).limits.features) ==> xcr0_ok(
            final(rec).xcr0,
            old(rec).limits.features,
        ),
        bus.of_side(final(last)@),
        final(last)@.writes.made() == final(steps)@.writes(),
        r.1.wf(),
        r.1.carried == spec_pic_of(final(rec).redo, final(rec).redo_pic),
        serves_itself(old(rec).apic, disposition, info.exit) ==> r.0 is None || r.0 == Some(
            (Stop::Interrupted, true),
        ) || r.0 == Some((Stop::Shutdown, false)),
        final(steps)@.first() == old(steps)@.first(),
        final(steps)@.on() == old(steps)@.on(),
        final(steps)@.written == old(steps)@.written,
        final(calls)@.made() == final(steps)@.calls(),
        !final(steps)@.gated() && !final(steps)@.refused(),
        final(steps)@.entries() == old(steps)@.entries(),
        r.0 is None ==> final(steps)@.ends(*final(rec), r.1.left, Phase::Out, None),
        r.0 matches Some(s) ==> final(steps)@.ends(*final(rec), r.1.left, Phase::Out, Some(s.0)),
{
    let ghost (ran, entered) = (*rec, *cpu);
    let ghost syscfg = <H::Memory as Blocks<P::Block>>::backend() == Backend::Svm;
    // A stage B VP's access to its xAPIC page, which hv serves if the vLAPIC claims the page.
    let page = if let (
        Disposition::ToRoot,
        Exit::NestedFault { gpa, access, final_translation: true, reserved: false, .. },
        true,
    ) = (disposition, info.exit, rec.apic) {
        proof {
            lemma_child_guest(*rec, cpu.caps());
        }
        page::page_exit::<P, _, _>(
            rec,
            host,
            bus,
            info,
            gpa,
            access,
            held,
            pic.carried,
            wake,
            &*cpu,
            last,
            steps,
            Ghost(pic.left),
        )
    } else {
        None
    };
    let mut read = Ghost(arbitrary());
    let r = match page {
        Some(r) => r,
        None => handle_exit(
            cpu,
            rec,
            host,
            bus,
            info,
            disposition,
            held,
            pic.carried,
            pic.left,
            Ghost(entry),
            served,
            &mut read,
            wake,
            last,
            steps,
            calls,
            regs,
        ),
    };
    let ghost handled = *rec;
    let ghost before = pic;
    let pic = pic.handled(held, info.interrupted, rec.redo);
    rec.redo_pic = pic.carried.is_some();
    proof {
        let e = Exited { ran, rec: *rec, info, held };
        let b = before.back(held, info.interrupted, rec.redo, pic);
        assert(rec.redo_pic == spec_is_pic(rec.redo, before.carried)) by {
            reveal(spec_is_pic);
        }
        steps@ = exit_ended(
            old(steps)@,
            steps@,
            entered,
            disposition,
            e,
            handled,
            page,
            r,
            b,
            served,
            read@,
            syscfg,
            (old(calls)@.made(), calls@.made()),
        );
    }
    (r, pic)
}

/// Enters the VP whose control block is `block` on `cpu`, where the block is current, as each
/// iteration of `run` does once it planned the entry: the block takes the entry's plan `p`, which
/// `planning` witnesses, and the partition's TSC offset `offset`, and the VP enters only if the
/// block then passes the entry checks (T8), outside 32-bit PAE paging mode, after the host's
/// `entering`. It returns the entry's exit, or none, with no injection planned, where the checks
/// fail. If the plan had none either, they refused the guest's state (`record::spec::admitted`). An
/// entry that ran nothing, refused or held back, changes only the guest's plan and TSC offset
/// (`replanned`), leaves the plan's windows in the block, and gives the plan's injection back as
/// interrupted. The entry runs the VP under the nested root `root` and the VP tag `tag` that the
/// block held before, which the plan's setters keep: `run` passes the tag that it started with, so
/// each of its entries runs under it. A ready block stays ready (`record::spec::ready`). Its own
/// function, so that `run`'s loop doesn't carry these steps, with which an assertion of the entry's
/// tag made the loop's proof unstable (#2602). The entry uses up `check`, the CPU's check of what it
/// caches under `root` (`Host::refresh`), or the run's log, `calls`, takes it as unused. The log takes
/// the host's `entering` where the VP enters. In each run of the guest that the CPU made for the
/// entry, the VP ran on its own registers (`runs::on_own`), unless a machine check failed it.
#[allow(clippy::too_many_arguments, reason = "the entry's plan and offset, and its ghost facts")]
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn enter_planned<P: Processor, H: Host<P::Block>>(
    cpu: &mut P,
    block: &mut P::Block,
    host: &mut H,
    p: Plan,
    offset: u64,
    Ghost(planning): Ghost<Planning<P::Block>>,
    Ghost(caps): Ghost<Caps>,
    Ghost(root): Ghost<u64>,
    Ghost(tag): Ghost<u64>,
    Tracked(check): Tracked<Refreshed<'_>>,
    calls: &mut Tracked<Calls>,
    regs: &mut Tracked<Held>,
) -> (r: Option<ExitInfo>)
    requires
        check.root() == root,
        check.cpu() == old(cpu).cpu(),
        old(block).placement().child,
        old(block).guest().intercepts.child_safe(),
        old(block).guest().child_owned(),
        old(cpu).current() == Some(old(block).placement().id),
        old(block).placement().cpu == Some(old(cpu).cpu()),
        old(cpu).caps() == caps,
        caps.allows(old(block).guest().intercepts),
        spec_ctrl_apart::<P>(old(block).guest().filter, old(cpu).runs_on()),
        old(block).guest().activity is Active,
        ready(*old(block), caps),
        planning.ok(),
        old(block).guest().nested_root == root,
        old(block).guest().vp_tag == tag,
        (old(block).guest().filter.msr)(IA32_XSS, true),
    ensures
        final(cpu).cpu() == old(cpu).cpu(),
        final(cpu).caps() == old(cpu).caps(),
        final(cpu).entry_caps() == old(cpu).entry_caps(),
        final(cpu).runs_on() == old(cpu).runs_on(),
        old(cpu).runs().is_prefix_of(final(cpu).runs()),
        r is None || r->Some_0.exit is Gated ==> final(cpu).runs() == old(cpu).runs(),
        r is None || r->Some_0.exit is Gated ==> same::<P::Block>(old(regs)@, final(regs)@),
        keeps(old(regs)@, final(regs)@, true),
        final(cpu).current() == old(cpu).current(),
        final(block).placement().id == old(block).placement().id,
        final(block).placement().cpu == old(block).placement().cpu,
        final(block).placement().child == old(block).placement().child,
        final(block).guest().intercepts == old(block).guest().intercepts,
        final(block).guest().child_owned(),
        final(block).guest().cr0_owned == old(block).guest().cr0_owned,
        final(block).guest().cr4_owned == old(block).guest().cr4_owned,
        final(block).guest().filter == old(block).guest().filter,
        final(block).guest().vp_tag == tag,
        final(block).guest().nested_root == root,
        final(block).guest().activity is Active,
        ready(*final(block), caps),
        r is Some ==> !crate::dispatch::spec_pae_paging(old(block).guest()),
        r matches Some(info) ==> info.wf(),
        r matches Some(info) ==> reports(info, final(block).exit_report()),
        r matches Some(info) ==> returned(*final(cpu), *final(block), info),
        r matches Some(info) ==> final(cpu).gave_up_on() is Some ==> info.exit is Unsupported,
        r matches Some(info) ==> final(block).guest().allows_exit(info.exit),
        r matches Some(info) ==> final(block).guest().cr_exit_ok(info.exit),
        r is None || !r->Some_0.exit.entered() ==> replanned(
            old(block).guest(),
            final(block).guest(),
        ),
        r is None && p.inject is None ==> !admitted::<P>(old(cpu).entry_caps()).contains(
            final(block).guest().state(),
        ),
        r is Some && !r->Some_0.exit.entered() ==> r->Some_0.interrupted == p.inject,
        r is Some && !r->Some_0.exit.entered() ==> {
            &&& final(block).guest().interrupt_window == p.interrupt_window
            &&& final(block).guest().nmi_window == p.nmi_window
        },
        r is Some && len_fits(p.inject) ==> len_fits(r->Some_0.interrupted),
        r matches Some(info) ==> info.exit != (Exit::MachineCheck { entry: true }) ==> on_own::<P>(
            final(cpu).runs_on(),
            old(cpu).runs().len() as int,
            final(cpu).runs(),
            (old(regs)@, final(regs)@),
            old(block).guest(),
            final(block).guest(),
            info.exit,
        ),
        final(calls)@.made() == old(calls)@.made().push(
            if r is None {
                Call::Unused
            } else {
                Call::Entering
            },
        ),
{
    reveal(replanned);
    let ghost top = *block;
    block.set_plan(p);
    block.set_tsc_offset(offset);
    if pae_paging(block) || !cpu.check(block) {
        let ghost refused = *block;
        // The VP parks with no injection planned, so that DispatchVp's next check reads only
        // its view (`record::spec::checkable`).
        block.set_plan(Plan { inject: None, interrupt_window: false, nmi_window: false });
        proof {
            assert(ready(*block, caps)) by {
                proofs::lemma_planned(top, *block, caps);
            }
            calls.borrow_mut().unused(check);
            if p.inject is None {
                proofs::lemma_not_admitted(*cpu, top, refused, *block);
            }
        }
        return None;
    }
    host.entering(calls);
    proof {
        match planning {
            Planning::A(a) => host.planned(a),
            Planning::B(b) => host.planned_b(b),
        }
    }
    let ghost pre = *block;
    // The entry runs the VP under the nested root that `refresh` handed the protocol, and under
    // the VP tag that the run started with.
    proof {
        assert(pre.guest().nested_root == root);
        assert(pre.guest().vp_tag == tag);
        assert(pre.guest().filter.reaches(IA32_SPEC_CTRL) ==> P::switches_spec_ctrl(cpu.runs_on()))
            by {
            reveal(spec_ctrl_apart);
        }
        assert(settled(pre, caps)) by {
            proofs::lemma_planned(top, pre, caps);
        }
    }
    let ghost was = *cpu;
    let info = cpu.enter(block, Tracked(check), regs);
    proof {
        assert(ready(*block, caps) && block.guest().child_owned()) by {
            proofs::lemma_ran(pre, *block, caps);
        }
        assert(determined(top.guest(), P::Block::spec_fixed()) && determined(
            block.guest(),
            P::Block::spec_fixed(),
        )) by {
            reveal(ready);
        }
        runs::lemma_entered(was, pre, *cpu, *block, info, top.guest(), old(regs)@, regs@);
    }
    Some(info)
}

/// Enters the planned entry of the VP of record `rec` on `cpu` (`enter_planned`), with `held` the
/// delivery that waits in the record and `carried` the PIC's vector of a stage B VP's delivery
/// (`Pic::carried`), as each iteration of `run` does, and returns the entry's exit, or the stop
/// that ends the run where the entry ran nothing: the entry checks refused it (`Stop::Invalid`),
/// the backend held it back (`Exit::Gated`), which never left hv, or a machine check failed it.
/// Its delivery to redo is then the plan's injection, or else the entry's (`keep`, with `last`):
/// the one that came back as interrupted, or else `held`, marked the PIC's if `carried` is. A
/// refused entry leaves the VP as the model's `Exit::EntryRefused` does (`Step::Refused`), and a
/// gated one as its `Exit::Yield` does, as `entry` says (`requeue`). A gated entry and a machine
/// check stop the run only on the exit that the entry returned (`returned`). The host learns of
/// every exit but the gate's (`Host::exited`). Where the backend gave up an NMI's or a machine
/// check's exit (`Processor::given_up`), which `run` would see only as an unsupported one, the host
/// takes the NMI (`Host::nmi`), and the machine check stops the run, and hv. An exit leaves the
/// record but for its control block as it was, and `entry` still names the PIC's vectors of the
/// record, `carried` and `left` (`pic_from`). The run's log, `calls`, has the calls that its steps
/// ask for, as before: for an entry that ran the VP to its exit, the host's `entering`, `exited`,
/// and `nmi` where the backend gave up an NMI (`steps::entered`). The runs of guests that the CPU
/// has made since `start` stay the ones of the steps' entries (`runs::all_on_own`), unless a
/// machine check stops hv. Its own function, so that `run`'s loop holds only this contract for the
/// entry and the returns where it ran nothing (#2746).
#[allow(clippy::too_many_arguments, reason = "`enter_planned`'s, with the run's deliveries")]
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn enter_run<P: Processor, H: Host<P::Block>>(
    cpu: &mut P,
    rec: &mut Record<P::Block>,
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<P::Block>, H::Memory, H::Kicks>,
    plan: Plan,
    Ghost(vmms): Ghost<Windows>,
    held: Option<Injection>,
    carried: Option<u8>,
    Ghost(left): Ghost<Option<u8>>,
    Ghost(planning): Ghost<Planning<P::Block>>,
    Ghost(entry): Ghost<Late<P::Block>>,
    Ghost(caps): Ghost<Caps>,
    Ghost(root): Ghost<u64>,
    Ghost(tag): Ghost<u64>,
    Tracked(check): Tracked<Refreshed<'_>>,
    last: &mut Tracked<Last>,
    steps: &mut Ghost<Steps<P::Block>>,
    calls: &mut Tracked<Calls>,
    regs: &mut Tracked<Held>,
    Ghost(start): Ghost<(Seq<P::Run>, Switched)>,
) -> (r: Result<ExitInfo, Stop>)
    requires
        Switched::of(old(regs)@, *old(rec)).current(),
        ran_own::<P>(
            old(cpu).runs_on(),
            start,
            (old(cpu).runs(), Switched::of(old(regs)@, *old(rec))),
            old(steps)@.entries(),
        ),
        old(calls)@.made() == old(steps)@.calls(),
        old(steps)@.ends(*old(rec), left, Phase::Planned { plan, vmms, carried }, None),
        check.root() == root,
        check.cpu() == old(cpu).cpu(),
        old(rec).wf(),
        old(cpu).current() == Some(old(rec).block.placement().id),
        old(rec).block.placement().cpu == Some(old(cpu).cpu()),
        old(cpu).caps() == caps,
        caps.allows(old(rec).block.guest().intercepts),
        spec_ctrl_apart::<P>(old(rec).block.guest().filter, old(cpu).runs_on()),
        old(rec).block.guest().activity is Active,
        ready(old(rec).block, caps),
        planning.ok(),
        old(rec).block.guest().nested_root == root,
        old(rec).block.guest().vp_tag == tag,
        held == (if plan.inject is None {
            old(rec).redo
        } else {
            None
        }),
        len_fits(plan.inject),
        entry.of(*old(rec), plan.inject, carried is Some),
        pic_from(entry, *old(rec), carried, left),
        bus.of_side(old(last)@),
        old(last)@.writes.made() == old(steps)@.writes(),
    ensures
        final(cpu).cpu() == old(cpu).cpu(),
        final(cpu).caps() == old(cpu).caps(),
        final(cpu).entry_caps() == old(cpu).entry_caps(),
        final(cpu).runs_on() == old(cpu).runs_on(),
        final(cpu).current() == old(cpu).current(),
        *final(rec) == (Record {
            block: final(rec).block,
            redo: final(rec).redo,
            redo_pic: final(rec).redo_pic,
            ..*old(rec)
        }),
        final(rec).wf(),
        final(rec).block.placement().id == old(rec).block.placement().id,
        final(rec).block.placement().cpu == old(rec).block.placement().cpu,
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        final(rec).block.guest().filter == old(rec).block.guest().filter,
        final(rec).block.guest().vp_tag == tag,
        final(rec).block.guest().nested_root == root,
        final(rec).block.guest().activity is Active,
        ready(final(rec).block, caps),
        r matches Ok(info) ==> {
            &&& info.wf()
            &&& len_fits(info.interrupted)
            &&& reports(info, final(rec).block.exit_report())
            &&& returned(*final(cpu), final(rec).block, info)
            &&& final(cpu).gave_up_on() != Some(GivenUp::MachineCheck)
            &&& final(rec).redo == old(rec).redo
            &&& final(rec).redo_pic == old(rec).redo_pic
            &&& pic_from(entry, *final(rec), carried, left)
            &&& final(rec).block.guest().allows_exit(info.exit)
            &&& final(rec).block.guest().cr_exit_ok(info.exit)
        },
        final(steps)@.first() == old(steps)@.first(),
        final(steps)@.on() == old(steps)@.on(),
        final(steps)@.written == old(steps)@.written,
        final(calls)@.made() == final(steps)@.calls(),
        Switched::of(final(regs)@, *final(rec)).current(),
        r == Err::<ExitInfo, Stop>(Stop::MachineCheck) || ran_own::<P>(
            final(cpu).runs_on(),
            start,
            (final(cpu).runs(), Switched::of(final(regs)@, *final(rec))),
            final(steps)@.entries(),
        ),
        r is Ok ==> final(calls)@.made() == steps::entered(
            old(calls)@.made(),
            final(cpu).gave_up_on() == Some(GivenUp::Nmi),
        ),
        final(steps)@.gated() ==> held_back::<P>(final(rec).block),
        final(steps)@.refused() ==> turned_away::<P>(old(cpu).entry_caps(), *final(rec)),
        r matches Ok(info) ==> {
            &&& final(steps)@.at_exit(*final(rec), left, info, held, carried)
            &&& final(steps)@.did() == Did::nothing(among(vmms, info.exit))
            &&& runs::last(start.1, final(steps)@.entries()) == Switched::of(
                final(regs)@,
                *final(rec),
            )
        },
        r matches Err(stop) ==> final(steps)@.ends(*final(rec), left, Phase::Out, Some(stop)),
        r == Err::<ExitInfo, Stop>(Stop::Interrupted) ==> exists|info: ExitInfo|
            info.exit is Gated && #[trigger] returned(*final(cpu), final(rec).block, info),
        r == Err::<ExitInfo, Stop>(Stop::MachineCheck) ==> exists|info: ExitInfo|
            (info.exit == (Exit::MachineCheck { entry: true }) || final(cpu).gave_up_on() == Some(
                GivenUp::MachineCheck,
            )) && #[trigger] returned(*final(cpu), final(rec).block, info),
        bus.of_side(final(last)@),
        final(last)@.writes.made() == final(steps)@.writes(),
{
    let ghost planned = *rec;
    let ghost phase = Phase::Planned { plan, vmms, carried };
    let ghost (was, entries) = ((cpu.runs(), Switched::of(regs@, *rec)), steps@.entries());
    proof {
        lemma_xss_exits(rec.block.guest().filter);
    }
    let offset = host.tsc_offset();
    let Some(info) = enter_planned(
        cpu,
        &mut rec.block,
        host,
        plan,
        offset,
        Ghost(planning),
        Ghost(caps),
        Ghost(root),
        Ghost(tag),
        Tracked(check),
        calls,
        regs,
    ) else {
        let redo = match plan.inject {
            Some(e) => Some(e),
            None => held,
        };
        requeue(rec, redo, carried.is_some(), Ghost(entry), Ghost(planned), Ghost(plan.inject));
        proof {
            lemma_child_guest(*rec, caps);
            let to = Point { rec: *rec, left, phase: Phase::Out };
            let now = Switched::of(regs@, *rec);
            runs::lemma_no_more::<P>(cpu.runs_on(), start, was, now, entries);
            steps@ = steps@.add(planned, left, phase, Step::Refused, to);
        }
        return Err(Stop::Invalid);
    };
    // An entry that ran nothing displaces nothing: its injection comes back as interrupted
    // (`Processor::enter`), so the delivery to redo is the entry's, and the PIC's vectors stay.
    let ghost exited = (*cpu, rec.block);
    if let Exit::Gated = info.exit {
        let redo = keep(bus, rec.apic, carried, info.interrupted, held, last, steps);
        requeue(rec, redo, carried.is_some(), Ghost(entry), Ghost(planned), Ghost(plan.inject));
        proof {
            assert(returned(exited.0, exited.1, info));
            let now = Switched::of(regs@, *rec);
            runs::lemma_no_more::<P>(cpu.runs_on(), start, was, now, entries);
            let to = Point { rec: *rec, left, phase: Phase::Out };
            steps@ = steps@.add(
                planned,
                left,
                phase,
                Step::Yield(Stop::Interrupted, Reach::Gated),
                to,
            );
        }
        return Err(Stop::Interrupted);
    }
    host.exited(&info, calls);
    let given = cpu.given_up();
    match given {
        Some(GivenUp::Nmi) => host.nmi(calls),
        Some(GivenUp::MachineCheck) => {
            // hv stops, as after a machine check that the backend reports, so what the record holds
            // no longer matters.
            proof {
                assert(returned(exited.0, exited.1, info));
                let to = Point { rec: *rec, left, phase: Phase::Out };
                steps@ = steps@.add(planned, left, phase, Step::Halt(Stop::MachineCheck, true), to);
            }
            return Err(Stop::MachineCheck);
        },
        None => {},
    }
    if let Exit::MachineCheck { entry: true } = info.exit {
        // A machine check that failed the entry ran nothing either, and it stops hv.
        rec.redo = keep(bus, rec.apic, carried, info.interrupted, held, last, steps);
        rec.redo_pic = carried.is_some();
        proof {
            assert(returned(exited.0, exited.1, info));
            let to = Point { rec: *rec, left, phase: Phase::Out };
            steps@ = steps@.add(planned, left, phase, Step::Halt(Stop::MachineCheck, true), to);
        }
        return Err(Stop::MachineCheck);
    }
    proof {
        lemma_pic_from_block(entry, planned, *rec, carried, left);
        let did = Did::nothing(among(vmms, info.exit));
        let to = Phase::Exited { info, held, carried, did };
        let runs = (cpu.runs().len() - was.0.len()) as nat;
        let made = Made { runs, nmi: given == Some(GivenUp::Nmi), had: was.1.held, has: regs@ };
        let (before, after) = (planned.block.guest(), rec.block.guest());
        let (xcr0, xss) = (planned.xcr0, planned.msrs[6]);
        let e = Entered { made, before, after, exit: info.exit, xcr0, xss };
        runs::lemma_one_more::<P>(cpu.runs_on(), start, was, cpu.runs(), entries, e);
        let step = Step::Ran(made);
        steps@ = steps@.add(planned, left, phase, step, Point { rec: *rec, left, phase: to });
    }
    Ok(info)
}

/// Block `block` is as an entry left it that the gate held back (`Exit::Gated`). Only
/// `Processor::enter` says that it returned an exit with a block (`returned`), so a run that ends with
/// such a block made that entry.
pub open spec fn held_back<P: Processor>(block: P::Block) -> bool {
    exists|cpu: P, info: ExitInfo| info.exit is Gated && #[trigger] returned(cpu, block, info)
}

/// Why hv's checks refused the entry that a run ends at (`Step::Refused`), and that left the VP with
/// record `rec`, on a CPU whose entry capabilities are `caps`: they don't admit its state
/// (`record::spec::admitted`), unless it has a delivery to redo. The checks read what the entry
/// injects, too, which waits as that delivery, so this says nothing of them there: that they refused
/// the entry, and for which of the two, is `enter_planned`'s code.
pub open spec fn turned_away<P: Processor>(caps: P::EntryCaps, rec: Record<P::Block>) -> bool {
    rec.redo is None ==> !admitted::<P>(caps).contains(rec.block.guest().state())
}

/// What an entry of `run` starts from (`before_entry`): hv's own plan for the entry, the VMM's
/// windows that the entry may open with it (`steps::opening`), the witnesses of the plan and of the
/// entry that it leaves (`plan_entry`), and the CPU's check of what it caches under the VP's nested
/// root (`Host::refresh`).
type EntryStart<'a, B> = (
    Plan,
    Windows,
    Ghost<Planning<B>>,
    Ghost<Late<B>>,
    Tracked<Refreshed<'a>>,
);

/// What `run` does before each entry of the VP of record `rec`, on the CPU whose slot for its
/// checks is `checks`: it opens the CPU's entry gate and looks for what ends the run
/// (`Host::reopen`, `HeldBus::is_stale`), makes the CPU's cached translations current
/// (`Host::refresh`), and plans the entry (`plan_entry`). Or the run ends here, as hv's own return,
/// if hv owes the root something on this CPU, another VP's TLB flush marked the VP, or the
/// partition is closing. A stage B VP's plan takes what it injects in its own hold (`plan_b`), and
/// a slot that holds no APIC side, or a VP that isn't active there, ends the run so, too. So does a
/// timer's deadline that hvdrv's timer would miss, so that hvdrv re-arms it at the deadline that
/// the dispatch reports, with what the plan took waiting in the record (`requeue`): the record
/// changes only there. The run's log, `calls`, has the calls that its steps ask for, as before. Its
/// own function, so that `run`'s loop has one path for all of these returns, which took half of its
/// proof (#3034).
#[allow(clippy::too_many_arguments, reason = "`run`'s, with the run's PIC vectors")]
#[verifier::spinoff_prover]
fn before_entry<'a, B: ControlBlock, H: Host<B>>(
    rec: &mut Record<B>,
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<B>, H::Memory, H::Kicks>,
    pic: &mut Pic,
    last: &mut Tracked<Last>,
    checks: &'a mut CheckSlot,
    steps: &mut Ghost<Steps<B>>,
    calls: &mut Tracked<Calls>,
) -> (r: Result<EntryStart<'a, B>, Stop>)
    requires
        old(calls)@.made() == old(steps)@.calls(),
        old(rec).wf(),
        old(rec).block.guest().activity is Active,
        old(rec).rooted(bus@.sender()),
        old(pic).wf(),
        old(pic).carried == spec_pic_of(old(rec).redo, old(rec).redo_pic),
        bus.of_side(old(last)@),
        old(last)@.writes.made() == old(steps)@.writes(),
        old(steps)@.ends(*old(rec), old(pic).left, Phase::Out, None),
    ensures
        *final(checks) == *old(checks),
        final(rec).wf(),
        *final(rec) == (Record {
            redo: final(rec).redo,
            redo_pic: final(rec).redo_pic,
            ..*old(rec)
        }),
        r is Ok ==> *final(rec) == *old(rec),
        r matches Err(stop) ==> stop is Interrupted,
        final(pic).wf(),
        bus.of_side(final(last)@),
        final(last)@.writes.made() == final(steps)@.writes(),
        final(steps)@.first() == old(steps)@.first(),
        final(steps)@.on() == old(steps)@.on(),
        final(steps)@.written == old(steps)@.written,
        final(calls)@.made() == final(steps)@.calls(),
        r is Err ==> !final(steps)@.gated() && !final(steps)@.refused(),
        final(steps)@.entries() == old(steps)@.entries(),
        r matches Err(s) ==> final(steps)@.ends(*final(rec), final(pic).left, Phase::Out, Some(s)),
        r matches Ok((plan, windows, planning, entry, check)) ==> {
            &&& final(steps)@.ends(
                *final(rec),
                final(pic).left,
                Phase::Planned {
                    plan: opening(plan, windows, *final(rec)),
                    vmms: theirs(plan, windows, *final(rec)),
                    carried: final(pic).carried,
                },
                None,
            )
            &&& pic_from(entry@, *final(rec), final(pic).carried, final(pic).left)
            &&& match planning@ {
                Planning::A(a) => !final(rec).apic && a.ok() && a.rec == *final(rec) && a.inject
                    == plan.inject,
                Planning::B(b) => final(rec).apic && b.ok() && b.rec == *final(rec) && b.plan
                    == plan,
            }
            &&& entry@.of(*final(rec), plan.inject, final(pic).carried is Some)
            &&& check@.root() == final(rec).block.guest().nested_root
            &&& check@.cpu() == old(checks).cpu()
        },
{
    // What the run's iteration starts from, which a return before the plan leaves (`unplanned`).
    let ghost start = *rec;
    let ghost left = pic.left;
    // A kick may have closed the CPU's gate, at the last exit or while the dispatch prepared the
    // run. The run opens it before it looks for what ends it, and before the plan, which finds the
    // rest. A VP that another VP's TLB flush marked leaves its run, which the flush waits for, and
    // drops its translations at its next dispatch, which takes the mark.
    if !host.reopen(calls) {
        proof {
            unplanned(start, *rec, left, pic.left);
            steps@ = returned_early(steps@, *rec, pic.left, Reach::Unasked);
        }
        return Err(Stop::Interrupted);
    }
    if bus.is_stale(calls) {
        proof {
            unplanned(start, *rec, left, pic.left);
            steps@ = returned_early(steps@, *rec, pic.left, Reach::Opened);
        }
        return Err(Stop::Interrupted);
    }
    let root = rec.block.nested_root();
    let Some(check) = host.refresh(
        bus.partition(),
        root,
        Ghost(rec.block),
        Tracked(rec.root.borrow().tracked_borrow()),
        checks,
        calls,
    ) else {
        proof {
            unplanned(start, *rec, left, pic.left);
            steps@ = returned_early(steps@, *rec, pic.left, Reach::Looked);
        }
        return Err(Stop::Interrupted);
    };
    let Tracked(check) = check;
    let Some((mine, windows, late, Ghost(planning), Ghost(entry))) = plan_entry(
        host,
        bus,
        rec,
        pic,
        last,
        steps,
        calls,
    ) else {
        proof {
            unplanned(start, *rec, left, pic.left);
            steps@ = returned_early(steps@, *rec, pic.left, Reach::Checked);
            calls.borrow_mut().unused(check);
        }
        return Err(Stop::Interrupted);
    };
    if late {
        let redo = match mine.inject {
            Some(e) => Some(e),
            None => rec.redo,
        };
        requeue(rec, redo, pic.carried.is_some(), Ghost(entry), Ghost(start), Ghost(mine.inject));
        proof {
            let phase = Phase::Planned {
                plan: opening(mine, windows, start),
                vmms: theirs(mine, windows, start),
                carried: pic.carried,
            };
            let to = Point { rec: *rec, left: pic.left, phase: Phase::Out };
            let step = Step::Yield(Stop::Interrupted, Reach::Planned);
            steps@ = steps@.add(start, pic.left, phase, step, to);
            calls.borrow_mut().unused(check);
        }
        return Err(Stop::Interrupted);
    }
    Ok((mine, windows, Ghost(planning), Ghost(entry), Tracked(check)))
}

/// Adds hv's own return out of an entry to `steps`, with the VP as record `rec` and the run page's PIC
/// vector `left` hold it, after hv got as far as `reach` with an entry.
proof fn returned_early<B: ControlBlock>(
    steps: Steps<B>,
    rec: Record<B>,
    left: Option<u8>,
    reach: Reach,
) -> (r: Steps<B>)
    requires
        !(reach is Planned || reach is Gated),
        steps.ends(rec, left, Phase::Out, None),
    ensures
        r.first() == steps.first(),
        r.on() == steps.on(),
        r.written == steps.written,
        r.calls() == Step::<B>::Yield(Stop::Interrupted, reach).calls(steps.calls()),
        r.writes() == steps.writes(),
        !r.gated() && !r.refused(),
        r.entries() == steps.entries(),
        r.ends(rec, left, Phase::Out, Some(Stop::Interrupted)),
{
    let to = Point { rec, left, phase: Phase::Out };
    steps.add(rec, left, Phase::Out, Step::Yield(Stop::Interrupted, reach), to)
}

/// Asks the host what decides where exit `info` of the VP with record `rec` goes, at the exit that
/// `at` places (`Steps::at_exit`), and returns whether the exit is covered, whether hv refuses it,
/// and the registers of a VMCALL that hv serves, as the host's answers say (`Asked`), which the
/// run's log, `calls`, and its steps take (`Asked::calls`, `Step::Asked`):
/// - an MSR is covered as hv-spec's `exit::covers` has it: a stage B VP's vLAPIC takes its MSRs
///   regardless of the policy, and otherwise the partition's MSR policy decides (`Host::covered`).
///   Every other exit is covered. A covered MSR is the vLAPIC's or one that a policy can hold
///   (`spec::handleable`);
/// - a VMCALL that the TLFS refuses is hv's to refuse while hv keeps the partition's hypercall
///   page, which it does where the partition's MSR policy covers both of the page's MSRs (hv-spec's
///   `Exit::VmcallRefused`), by the hypercall MSR's mirror (`Host::page_read`). Otherwise a call
///   that the partition's hypercall policy lists is hv's to serve (hv-spec's `Exit::FastCall`,
///   `fast::served`).
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn ask<B: ControlBlock, H: Host<B>>(
    rec: &Record<B>,
    host: &H,
    info: ExitInfo,
    Ghost(at): Ghost<(Option<u8>, Option<Injection>, Option<u8>)>,
    steps: &mut Ghost<Steps<B>>,
    calls: &mut Tracked<Calls>,
) -> (r: (bool, bool, Option<CallRegs>))
    requires
        old(calls)@.made() == old(steps)@.calls(),
        old(steps)@.at_exit(*rec, at.0, info, at.1, at.2),
        old(steps)@.did() == Did::nothing(old(steps)@.did().vmms),
    ensures
        final(steps)@.first() == old(steps)@.first(),
        final(steps)@.on() == old(steps)@.on(),
        final(steps)@.written == old(steps)@.written,
        final(steps)@.writes() == old(steps)@.writes(),
        final(steps)@.entries() == old(steps)@.entries(),
        final(steps)@.at_exit(*rec, at.0, info, at.1, at.2),
        final(steps)@.did() == (Did { asked: final(steps)@.did().asked, ..old(steps)@.did() }),
        final(steps)@.did().asked matches Some(a) && a.exit == info.exit && a.apic == rec.apic
            && a.covers() == r.0 && a.refused() == r.1 && a.served() == r.2 is Some && a.of(
            rec.block.guest(),
        ),
        final(calls)@.made() == final(steps)@.calls(),
        r.0 ==> (info.exit matches Exit::Msr { msr, .. } ==> (rec.apic && spec_apic_msr(msr))
            || spec::handleable(msr)),
        rec.apic && (info.exit matches Exit::Msr { msr, .. } && spec_apic_msr(msr)) ==> r.0,
        r.2 matches Some(c) ==> fast::of_vmcall(c, rec.block.guest()),
{
    let (block, apic, exit) = (&rec.block, rec.apic, info.exit);
    let ghost none = Asked {
        exit,
        apic,
        covered: true,
        os: false,
        hc: false,
        page: 0,
        refuses: false,
        control: arbitrary(),
        code: 0,
        listed: false,
    };
    let (covered, refused, served, asked) = match exit {
        Exit::Msr { msr, .. } => {
            if apic && apic_msr(msr) {
                (true, false, None, Ghost(none))
            } else {
                let covered = host.covered(msr, calls);
                (covered, false, None, Ghost(Asked { covered, ..none }))
            }
        },
        Exit::Hypercall => {
            let os = host.covered(MSR_GUEST_OS_ID, calls);
            let hc = os && host.covered(MSR_HYPERCALL, calls);
            let page = if hc {
                host.page_read(MSR_HYPERCALL, calls)
            } else {
                0
            };
            let refuses = hc && vmcall_refused(block, page);
            let (served, listing) = fast::served(block, host, hc && !refuses, calls);
            let ghost (control, code, listed) = listing@;
            (
                true,
                refuses,
                served,
                Ghost(Asked { os, hc, page, refuses, control, code, listed, ..none }),
            )
        },
        _ => (true, false, None, Ghost(none)),
    };
    proof {
        steps@ = steps@.ask(asked@, *rec, at.0, info, at.1, at.2);
    }
    (covered, refused, served)
}

/// The last two of `exits` are kicks' exits: the second one came with no other exit in between.
pub open spec fn second_kick(exits: Seq<Exit>) -> bool {
    exits.len() > 1 && exits[exits.len() - 2] is Nmi && exits.last() is Nmi
}

/// Counts a run's exit `exit`, which hv handled itself, and returns whether the run ends there, at
/// one of its two bounds: `HANDLED_LIMIT` such exits, or a second kick's exit in a row
/// (`second_kick`). `before` are the run's exits before it, `handled` is how many they are, and
/// `kicked` tells whether a kick's was the last. An NMI goes before an interrupt, so one of the
/// root's interrupts may still wait after a kick's exit. The next entry lets it in, unless another
/// kick comes by then. That one's exit ends the run, so the interrupt usually waits through two at
/// most. But the entry itself can make another exit in between, before the VP runs any code: a
/// nested fault as hv injects an event, or hv's own interrupt window. That starts the row again, and
/// `HANDLED_LIMIT` bounds the wait.
fn at_bound(
    exit: Exit,
    handled: &mut u32,
    kicked: &mut bool,
    Ghost(before): Ghost<Seq<Exit>>,
) -> (r: bool)
    requires
        *old(handled) == before.len(),
        before.len() < HANDLED_LIMIT,
        *old(kicked) == (before.len() > 0 && before.last() is Nmi),
    ensures
        *final(handled) == before.push(exit).len(),
        *final(kicked) == before.push(exit).last() is Nmi,
        r == (before.push(exit).len() == HANDLED_LIMIT || second_kick(before.push(exit))),
{
    let again = *kicked && matches!(exit, Exit::Nmi);
    *kicked = matches!(exit, Exit::Nmi);
    *handled += 1;
    *handled == HANDLED_LIMIT || again
}

/// Runs the child's VP of record `rec` on `cpu`, where its control block is current, until hv
/// returns the CPU to the root, and says why, how many exits hv handled itself meanwhile, whether
/// an entry ran the VP at all, which something that hv owes the root on this CPU, the mark of
/// another VP's TLB flush, a closing partition, a block that fails the entry checks, a stage B VP's
/// timer deadline that hvdrv's timer would miss, or a first entry that's gated or that a machine
/// check fails prevents, and which of a stage B VP's PIC vectors its run page holds as the run
/// ends. `pic` is the one that the run page holds as the run starts, which the run injects once the
/// vLAPIC accepts the PIC's interrupts and the VP can take it, and which an exit's handling that
/// displaces it gives back. The VP is active as the run starts, and before each entry: an entry
/// leaves it so (`Processor::enter`), and so does each exit after which the run goes on. It enters
/// the VP at most `HANDLED_LIMIT` times, and never after a second kick's exit in a row
/// (`second_kick`), each time after the block passes the entry checks (T8) and only outside 32-bit
/// PAE paging mode, whose page-directory pointers v0 doesn't load. It runs a checkable record, as
/// DispatchVp's are, and keeps it checkable (T7, `record::spec::checkable`), so it plans no
/// injection in a block that it leaves without entering it, and each exit's record has the guest
/// that hv keeps a ready block's (`record::spec::child_guest`). A completed ICR that reaches a
/// sleeping receiver ends the run interrupted, with its exact receipt bitmap; active-only delivery
/// lets it continue. A stage B VP's APIC side, and the bus on which its ICR sends, are `bus`'s, the
/// dispatch's, which hands the run only its held slot's side and its sends, never the `ApicBus`
/// itself (`HeldBus`). The run leaves in `last` the last entry of the side's history that its holds
/// of the side found or wrote, which its dispatch's read of the TPR's class then comes at or after
/// (`Host::shown`), or `last` as it was if it holds the side in none. Its log, `calls`, has exactly
/// the calls of the host that its steps ask for (`Steps::calls`), and `last`'s log of the writes of a
/// stage A VP's slot's event words has exactly the ones that its steps ask for (`Steps::writes`, which
/// start with its dispatch's). Where its last step says that the gate held the entry back
/// (`Steps::gated`), it leaves the block of such an entry (`held_back`), and
/// where it says that hv's checks refused it (`Steps::refused`), a VP whose state they don't admit,
/// unless it has a delivery to redo (`turned_away`). The runs of guests that the CPU made meanwhile
/// are the ones of its steps' entries, and in each the VP ran on its own registers
/// (`runs::all_on_own`, T6), unless a machine check stops hv.
#[allow(clippy::too_many_arguments, reason = "the VP, its dispatch's state, and its steps")]
#[verifier::spinoff_prover]
pub fn run<P: Processor, H: Host<P::Block>>(
    cpu: &mut P,
    rec: &mut Record<P::Block>,
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<P::Block>, H::Memory, H::Kicks>,
    pic: Option<u8>,
    last: &mut Tracked<Last>,
    checks: &mut CheckSlot,
    steps: &mut Ghost<Steps<P::Block>>,
    calls: &mut Tracked<Calls>,
    regs: &mut Tracked<Held>,
) -> (r: (Stop, u32, bool, Option<u8>, Option<WakeSet>))
    requires
        Switched::of(old(regs)@, *old(rec)).current(),
        old(steps)@.ends(*old(rec), pic, Phase::Out, None),
        old(steps)@.first() == (Point { rec: *old(rec), left: pic, phase: Phase::Out }),
        old(steps)@.on() == (old(cpu).cpu(), old(cpu).runs().len()),
        old(calls)@.made() == old(steps)@.calls(),
        old(steps)@.entries() == Seq::<Entered>::empty(),
        old(checks).cpu() == old(cpu).cpu(),
        old(rec).wf(),
        old(rec).areas::<H::Memory>(),
        old(cpu).current() == Some(old(rec).block.placement().id),
        old(rec).block.placement().cpu == Some(old(cpu).cpu()),
        old(cpu).caps().allows(old(rec).block.guest().intercepts),
        spec_ctrl_apart::<P>(old(rec).block.guest().filter, old(cpu).runs_on()),
        pic matches Some(v) ==> 16 <= v,
        bus.of_side(old(last)@),
        old(last)@.writes.made() == old(steps)@.writes(),
        checkable(*old(rec), old(cpu).caps()),
        old(rec).block.guest().activity is Active,
        features_hosted(*old(rec)),
        limits_ok(old(rec).table(), old(rec).limits),
        old(rec).rooted(bus@.sender()),
    ensures
        final(steps)@.first() == old(steps)@.first(),
        final(steps)@.on() == old(steps)@.on(),
        final(steps)@.written == old(steps)@.written,
        final(steps)@.ends(*final(rec), r.3, Phase::Out, Some(r.0)),
        final(calls)@.made() == final(steps)@.calls(),
        final(steps)@.gated() ==> held_back::<P>(final(rec).block),
        final(steps)@.refused() ==> turned_away::<P>(old(cpu).entry_caps(), *final(rec)),
        Switched::of(final(regs)@, *final(rec)).current(),
        r.0 is MachineCheck || ran_own::<P>(
            old(cpu).runs_on(),
            (old(cpu).runs(), Switched::of(old(regs)@, *old(rec))),
            (final(cpu).runs(), Switched::of(final(regs)@, *final(rec))),
            final(steps)@.entries(),
        ),
        r.4 is Some ==> r.0 is Interrupted && r.1 > 0 && r.2,
        r.4 matches Some(w) ==> bits(w).contains(true),
        final(rec).wf(),
        final(cpu).cpu() == old(cpu).cpu(),
        final(cpu).caps() == old(cpu).caps(),
        final(cpu).entry_caps() == old(cpu).entry_caps(),
        final(cpu).runs_on() == old(cpu).runs_on(),
        final(cpu).current() == old(cpu).current(),
        final(rec).block.placement().id == old(rec).block.placement().id,
        final(rec).block.placement().cpu == old(rec).block.placement().cpu,
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        final(rec).keeps_areas(*old(rec)),
        checkable(*final(rec), old(cpu).caps()),
        final(rec).limits == old(rec).limits,
        xcr0_ok(old(rec).xcr0, old(rec).limits.features) ==> xcr0_ok(
            final(rec).xcr0,
            old(rec).limits.features,
        ),
        r.3 matches Some(v) ==> 16 <= v,
        bus.of_side(final(last)@),
        final(last)@.writes.made() == final(steps)@.writes(),
{
    let ghost placement = rec.block.placement();
    let ghost intercepts = rec.block.guest().intercepts;
    let ghost caps = cpu.caps();
    proof {
        runs::lemma_none::<P>(cpu.runs_on(), (cpu.runs(), Switched::of(regs@, *rec)));
    }
    // The run's exits so far, all of which hv handled itself.
    let ghost mut exits: Seq<Exit> = Seq::empty();
    let mut handled: u32 = 0;
    let mut kicked = false;
    let mut entered = false;
    let mut pic = Pic { left: pic, carried: pic_of(rec.redo, rec.redo_pic) };
    loop
        invariant
            steps@.first() == old(steps)@.first(),
            steps@.on() == old(steps)@.on(),
            steps@.written == old(steps)@.written,
            steps@.on() == (old(cpu).cpu(), old(cpu).runs().len()),
            steps@.ends(*rec, pic.left, Phase::Out, None),
            calls@.made() == steps@.calls(),
            cpu.runs_on() == old(cpu).runs_on(),
            Switched::of(regs@, *rec).current(),
            ran_own::<P>(
                cpu.runs_on(),
                (old(cpu).runs(), Switched::of(old(regs)@, *old(rec))),
                (cpu.runs(), Switched::of(regs@, *rec)),
                steps@.entries(),
            ),
            handled < HANDLED_LIMIT,
            !second_kick(exits),
            handled == exits.len(),
            kicked == (exits.len() > 0 && exits.last() is Nmi),
            rec.wf(),
            rec.keeps_areas(*old(rec)),
            spec_ctrl_apart::<P>(old(rec).block.guest().filter, cpu.runs_on()),
            rec.rooted(bus@.sender()),
            checks.cpu() == old(cpu).cpu(),
            rec.areas::<H::Memory>(),
            cpu.cpu() == old(cpu).cpu(),
            cpu.caps() == old(cpu).caps(),
            cpu.entry_caps() == old(cpu).entry_caps(),
            cpu.current() == old(cpu).current(),
            cpu.current() == Some(placement.id),
            rec.block.placement().id == placement.id,
            rec.block.placement().cpu == Some(cpu.cpu()),
            rec.block.placement().child == placement.child,
            rec.block.guest().intercepts == intercepts,
            cpu.caps().allows(intercepts),
            placement == old(rec).block.placement(),
            placement.cpu == Some(old(cpu).cpu()),
            intercepts == old(rec).block.guest().intercepts,
            caps == old(cpu).caps(),
            ready(rec.block, caps),
            rec.block.guest().activity is Active,
            rec.limits == old(rec).limits,
            xcr0_ok(old(rec).xcr0, old(rec).limits.features) ==> xcr0_ok(
                rec.xcr0,
                old(rec).limits.features,
            ),
            features_hosted(*rec),
            limits_ok(rec.table(), rec.limits),
            pic.wf(),
            pic.carried == spec_pic_of(rec.redo, rec.redo_pic),
            bus.of_side(last@),
            last@.writes.made() == steps@.writes(),
        decreases HANDLED_LIMIT - handled,
    {
        let ghost root = rec.block.guest().nested_root;
        // A stage B VP's entry as planned (`entry`), which an exit's handling takes the PIC's
        // vectors from (`pic_from`), and which a run that ends before the entry ran anything leaves.
        let (mine, windows, Ghost(planning), Ghost(entry), Tracked(check)) = match before_entry(
            rec,
            host,
            bus,
            &mut pic,
            last,
            checks,
            steps,
            calls,
        ) {
            Ok(start) => start,
            Err(stop) => return (stop, handled, entered, pic.left, None),
        };
        let held = if mine.inject.is_none() {
            rec.redo
        } else {
            None
        };
        let (plan, vmms) = open_windows(mine, windows, rec);
        // The entry runs under the nested root that `before_entry` handed the protocol, and under
        // the VP tag that the run started with, which the loop keeps (`Record::keeps_areas`).
        let info = match enter_run(
            cpu,
            rec,
            host,
            bus,
            plan,
            Ghost(vmms),
            held,
            pic.carried,
            Ghost(pic.left),
            Ghost(planning),
            Ghost(entry),
            Ghost(caps),
            Ghost(root),
            Ghost(old(rec).block.guest().vp_tag),
            Tracked(check),
            last,
            steps,
            calls,
            regs,
            Ghost((old(cpu).runs(), Switched::of(old(regs)@, *old(rec)))),
        ) {
            Ok(info) => info,
            Err(stop) => return (stop, handled, entered, pic.left, None),
        };
        entered = true;
        let vmm_window = match info.exit {
            Exit::InterruptWindow => vmms.interrupt,
            Exit::NmiWindow => vmms.nmi,
            _ => false,
        };
        proof {
            assert(vmm_window == among(vmms, info.exit)) by {
                reveal(among);
            }
        }
        // Every VMCALL that hv neither refuses nor serves goes to the VMM, which hv-spec's child
        // `Exit::Vmcall` allows, while hv keeps the page, only for a call outside the policy. A
        // policy lists only fast path 1's four flush calls (`fast_path::hypercall_policy_valid`).
        // `route` sends a refused or served VMCALL to hv; hv-virt's `lemma_route` takes the
        // refusal, and a call outside the policy, as its premises, and a served call is `fast`'s
        // (hv-spec's `Exit::FastCall`). The run's log has hv's questions and the host's answers.
        let (covered, refused, served) = ask(
            rec,
            host,
            info,
            Ghost((pic.left, held, pic.carried)),
            steps,
            calls,
        );
        // A stage B VP's HLT is hv's (`halt_exit`); a stage A VP's goes to its VMM.
        let disposition = route(
            info.exit,
            false,
            covered,
            vmm_window,
            refused || served.is_some(),
            rec.apic,
        );
        proof {
            vmm::lemma_handles(
                rec.block.guest(),
                rec.apic,
                info.exit,
                covered,
                vmm_window,
                refused || served is Some,
            );
        }
        proof {
            runs::lemma_runs_of::<P>(
                cpu.runs_on(),
                (old(cpu).runs(), Switched::of(old(regs)@, *old(rec))),
                cpu.runs(),
                steps@.entries(),
            );
        }
        let mut wake = None;
        let (r, settled_pic) = finish_exit(
            cpu,
            rec,
            host,
            bus,
            info,
            disposition,
            held,
            pic,
            Ghost(entry),
            served,
            &mut wake,
            last,
            steps,
            calls,
            regs,
        );
        // What the exit's handling left, which the return at a bound must keep (`unplanned`).
        let ghost (settled, settled_left) = (*rec, settled_pic.left);
        pic = settled_pic;
        if let Some((stop, counted)) = r {
            return (
                stop,
                if counted {
                    handled + 1
                } else {
                    handled
                },
                true,
                pic.left,
                wake,
            );
        }
        if at_bound(info.exit, &mut handled, &mut kicked, Ghost(exits)) {
            proof {
                unplanned(settled, *rec, settled_left, pic.left);
                steps@ = returned_early(steps@, *rec, pic.left, Reach::Unasked);
            }
            return (Stop::Interrupted, handled, true, pic.left, None);
        }
        proof {
            exits = exits.push(info.exit);
        }
    }
}

} // verus!
