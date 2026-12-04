// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's VP's run on a CPU, from DispatchVp's first entry until hv returns the CPU to the root
//! (docs/architecture/partitions-and-world-switch.md, "Ending a dispatch").
//!
//! hv plans each entry's events, checks the control block against the entry checks, enters the
//! child, and handles the exits that it handles itself, reflecting the exceptions that it
//! intercepts, until an exit needs the VMM or hv returns the CPU to the root on its own: at a
//! physical interrupt or an NMI, when its entry gate held the entry back, after it reflects an
//! exception whose exit interrupted another delivery, and after `HANDLED_LIMIT` exits in a row
//! that it handled itself. So a run ends within `HANDLED_LIMIT` entries, whatever the child does.
//! A machine check stops hv instead (`Stop::MachineCheck`).
//! Every event that hv was about to deliver stays pending across the return: a delivery to redo in
//! the record, or an asserted event in the host's set.

use vstd::prelude::*;

use hv_virt::block::ControlBlock;
use hv_virt::event::{Injection, plan};
use hv_virt::exit::{Disposition, Exit, ExitInfo, HANDLED_LIMIT, route};
use hv_virt::guest::{Activity, Reg};
use hv_virt::processor::Processor;
use hv_virt::reflect::{RFLAGS_RF, Recorded, Reflection, reflection};

use crate::record::Record;
use crate::root::complete;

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
    /// The VP's control block fails the entry checks.
    Invalid,
    /// hv can't enter the VP in its activity: it halted, and the backend has no halted state.
    Idle,
    /// The child's nested tables are malformed, which hv's proofs rule out: hv resets the
    /// platform.
    Reset,
    /// A machine check, at an exit or during an entry (`Exit::MachineCheck`), which every child
    /// intercepts: hv stops, through its fatal path (docs/architecture/crash-diagnostics.md,
    /// "Machine checks").
    MachineCheck,
}

/// The events asserted for a VP that wait for it: an NMI, and the highest pending external
/// interrupt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Events {
    pub nmi: bool,
    pub interrupt: Option<u8>,
}

/// What hv did with an exit that it handles itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Handled {
    /// hv completed the exit: the VP continues.
    Done,
    /// hv raises this fault at the instruction, as for a VMX instruction (#UD), with RFLAGS.RF set
    /// as delivering a fault sets it.
    Raise { vector: u8, error_code: Option<u32> },
    /// The exit needs the VMM after all.
    Vmm,
}

/// What a child's run needs from hv besides the processor: the VP's asserted events, the CPU's
/// translations of its partition, hv's cross-CPU requests, and the handlers of the exits that hv
/// handles itself, which follow the partition's and the VP's policies.
pub trait Host<B: ControlBlock> {
    /// The events asserted for the VP that wait for it.
    fn events(&mut self) -> Events;

    /// Takes `e`, an event that `events` reported, which the next entry injects.
    fn take(&mut self, e: Injection);

    /// Asserts `e` again: an NMI or an external interrupt that hv didn't deliver.
    fn assert(&mut self, e: Injection);

    /// Before an entry, makes the CPU's cached translations of the VP's partition current, as the
    /// shootdown protocol requires. False if the partition is closing.
    fn refresh(&mut self) -> bool;

    /// The partition's TSC offset now: what its VPs read as their TSC, less the host's. A call may
    /// set it while the VP runs, through any of the partition's VPs, so the run loads it before
    /// each entry.
    fn tsc_offset(&self) -> u64;

    /// After an NMI exit, serves hv's cross-CPU requests, and pends an NMI that no request explains
    /// for the root.
    fn nmi(&mut self);

    /// The partition's MSR policy covers `msr`: hv handles its accesses, rather than the VMM.
    fn covered(&self, msr: u32) -> bool;

    /// Handles exit `info`, which hv handles itself, other than an exception.
    fn handle(&mut self, rec: &mut Record<B>, info: ExitInfo) -> (h: Handled)
        requires
            old(rec).wf(),
        ensures
            final(rec).wf(),
            final(rec).block.placement() == old(rec).block.placement(),
            final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
    ;
}

/// The delivery to redo after an exit that interrupted `interrupted`, or none, when `held` waited
/// in the record: the interrupted delivery goes first, and a held event that it displaces goes
/// back to the host's set.
fn keep<B: ControlBlock, H: Host<B>>(
    host: &mut H,
    interrupted: Option<Injection>,
    held: Option<Injection>,
) -> Option<Injection> {
    match (interrupted, held) {
        (Some(e), Some(h)) => {
            host.assert(h);
            Some(e)
        },
        (Some(e), None) => Some(e),
        (None, h) => h,
    }
}

/// Asserts `e` again if it's an NMI or an external interrupt: an event that a reflected or raised
/// exception displaced. hv drops an exception or a software event, since its instruction runs
/// again.
fn reassert<B: ControlBlock, H: Host<B>>(host: &mut H, e: Option<Injection>) {
    if let Some(x) = e {
        match x {
            Injection::Nmi | Injection::Interrupt { .. } => host.assert(x),
            _ => {},
        }
    }
}

/// The guest state of `block` that delivering an exception records.
fn recorded_by<B: ControlBlock>(block: &B) -> Recorded {
    Recorded {
        rflags: block.reg(Reg::Rflags),
        dr6: block.reg(Reg::Dr6),
        dr7: block.reg(Reg::Dr7),
        cr2: block.reg(Reg::Cr2),
    }
}

/// Records `r` in `block`, as delivering an exception does.
fn record<B: ControlBlock>(block: &mut B, r: Recorded)
    ensures
        final(block).placement() == old(block).placement(),
        final(block).guest().intercepts == old(block).guest().intercepts,
        final(block).guest().cr0_owned == old(block).guest().cr0_owned,
        final(block).guest().cr4_owned == old(block).guest().cr4_owned,
        final(block).guest().activity == old(block).guest().activity,
{
    block.set_reg(Reg::Rflags, r.rflags);
    block.set_reg(Reg::Dr6, r.dr6);
    block.set_reg(Reg::Dr7, r.dr7);
    block.set_reg(Reg::Cr2, r.cr2);
}

/// Runs the child's VP of record `rec` on `cpu`, where its control block is current, until hv
/// returns the CPU to the root, and says why. It enters the VP at most `HANDLED_LIMIT` times, each
/// time after the block passes the entry checks (T8).
pub fn run<P: Processor, H: Host<P::Block>>(
    cpu: &mut P,
    rec: &mut Record<P::Block>,
    host: &mut H,
) -> (stop: Stop)
    requires
        old(rec).wf(),
        old(cpu).current() == Some(old(rec).block.placement().id),
        old(rec).block.placement().cpu == Some(old(cpu).cpu()),
        old(cpu).caps().allows(old(rec).block.guest().intercepts),
    ensures
        final(rec).wf(),
        final(cpu).cpu() == old(cpu).cpu(),
        final(cpu).caps() == old(cpu).caps(),
        final(cpu).current() == old(cpu).current(),
        final(rec).block.placement().id == old(rec).block.placement().id,
        final(rec).block.placement().cpu == old(rec).block.placement().cpu,
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
{
    let ghost placement = rec.block.placement();
    let ghost intercepts = rec.block.guest().intercepts;
    let mut handled: u32 = 0;
    loop
        invariant
            handled < HANDLED_LIMIT,
            rec.wf(),
            cpu.cpu() == old(cpu).cpu(),
            cpu.caps() == old(cpu).caps(),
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
        decreases HANDLED_LIMIT - handled,
    {
        if !host.refresh() {
            return Stop::Interrupted;
        }
        if !rec.block.activity().enterable(cpu.capabilities()) {
            return Stop::Idle;
        }
        let events = host.events();
        let mine = plan(rec.redo, events.nmi, events.interrupt, rec.block.interruptibility());
        if let (None, Some(e)) = (rec.redo, mine.inject) {
            host.take(e);
        }
        let held = if mine.inject.is_none() {
            rec.redo
        } else {
            None
        };
        rec.block.set_plan(mine);
        rec.block.set_tsc_offset(host.tsc_offset());
        if !cpu.check(&rec.block) {
            rec.redo = match mine.inject {
                Some(e) => Some(e),
                None => held,
            };
            return Stop::Invalid;
        }
        let info = cpu.enter(&mut rec.block);
        if let Exit::Gated = info.exit {
            rec.redo = keep::<P::Block, H>(host, info.interrupted, held);
            return Stop::Interrupted;
        }
        let covered = match info.exit {
            Exit::Msr { msr, .. } => host.covered(msr),
            _ => true,
        };
        let disposition = route(info.exit, false, covered, false);
        if let Disposition::Handle = disposition {
            if let Exit::Exception { .. } = info.exit {
                match reflection(info, recorded_by(&rec.block), false) {
                    Reflection::Inject { now, after, recorded, to_root } => {
                        record(&mut rec.block, recorded);
                        rec.redo = Some(now);
                        reassert::<P::Block, H>(host, after);
                        reassert::<P::Block, H>(host, held);
                        if to_root {
                            return Stop::Interrupted;
                        }
                    },
                    Reflection::Shutdown => {
                        reassert::<P::Block, H>(host, held);
                        rec.redo = None;
                        rec.block.set_activity(Activity::Shutdown);
                        return Stop::Shutdown;
                    },
                }
            } else {
                match host.handle(rec, info) {
                    Handled::Done => rec.redo = keep::<P::Block, H>(host, info.interrupted, held),
                    Handled::Raise { vector, error_code } => {
                        // Delivering a fault pushes RFLAGS with RF set, so that the instruction's
                        // retry skips an instruction breakpoint on it, but an injection pushes
                        // RFLAGS as it is (SDM Vol. 3A §6.12.1), so hv sets RF, as `reflection`
                        // records it for the faults that hv reflects.
                        let rflags = rec.block.reg(Reg::Rflags);
                        rec.block.set_reg(Reg::Rflags, rflags | RFLAGS_RF);
                        reassert::<P::Block, H>(host, info.interrupted);
                        reassert::<P::Block, H>(host, held);
                        rec.redo = Some(Injection::Exception { vector, error_code });
                    },
                    Handled::Vmm => {
                        rec.redo = keep::<P::Block, H>(host, info.interrupted, held);
                        return Stop::Exit(info);
                    },
                }
            }
        } else {
            rec.redo = keep::<P::Block, H>(host, info.interrupted, held);
            match disposition {
                Disposition::ToRoot => match info.exit {
                    Exit::ExternalInterrupt => {
                        return Stop::Interrupted;
                    },
                    Exit::Nmi => {
                        host.nmi();
                        return Stop::Interrupted;
                    },
                    Exit::Hlt => {
                        complete(&mut rec.block, info.insn_len);
                        return Stop::Exit(info);
                    },
                    Exit::TripleFault | Exit::Unsupported { .. } => {
                        rec.block.set_activity(Activity::Shutdown);
                        return Stop::Shutdown;
                    },
                    _ => {
                        return Stop::Exit(info);
                    },
                },
                Disposition::Reset => {
                    if let Exit::MachineCheck { .. } = info.exit {
                        return Stop::MachineCheck;
                    }
                    return Stop::Reset;
                },
                Disposition::Deliver | Disposition::Drop => {},
                _ => {
                    return Stop::Exit(info);
                },
            }
        }
        handled += 1;
        if handled == HANDLED_LIMIT {
            return Stop::Interrupted;
        }
    }
}

} // verus!
