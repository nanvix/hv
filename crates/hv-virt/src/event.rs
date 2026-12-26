// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Events that hv injects as it enters a guest, and the windows that bring the guest back once it
//! can take an event that it blocks (docs/architecture/exits-and-interrupts.md).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// An event that hv injects as it enters a guest (VMX: the VM-entry interruption information;
/// SVM: EVENTINJ).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Injection {
    /// An external interrupt.
    Interrupt { vector: u8 },
    /// A non-maskable interrupt.
    Nmi,
    /// A hardware exception, with its error code if it pushes one.
    Exception { vector: u8, error_code: Option<u32> },
    /// A software interrupt (INT n), or a software exception (INT3, INTO, or INT1) if
    /// `exception`, of an instruction of `insn_len` bytes: redelivered after an exit interrupted
    /// its delivery.
    Software { vector: u8, insn_len: u8, exception: bool },
}

/// What blocks events in a guest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Interruptibility {
    /// RFLAGS.IF.
    pub interrupt_flag: bool,
    /// The guest just executed STI, MOV SS, or POP SS, so interrupts and NMIs wait for one more
    /// instruction.
    pub shadow: bool,
    /// An NMI handler runs and hasn't returned yet (IRET). An exit that interrupts an NMI's
    /// delivery leaves it clear, since the handler hasn't started: a backend drops the blocking
    /// that the processor set for that delivery (VMX, as KVM does), so that hv can deliver the
    /// NMI again.
    pub nmi_blocked: bool,
}

impl Interruptibility {
    /// The guest can take `e` now. VM entry rejects an injection of anything else (VMX), so
    /// hv injects only what passes (T8).
    pub open spec fn spec_can_take(self, e: Injection) -> bool {
        match e {
            Injection::Interrupt { .. } => self.interrupt_flag && !self.shadow,
            Injection::Nmi => !self.nmi_blocked && !self.shadow,
            _ => true,
        }
    }

    #[verifier::when_used_as_spec(spec_can_take)]
    pub fn can_take(self, e: Injection) -> (r: bool)
        ensures
            r == self.can_take(e),
    {
        match e {
            Injection::Interrupt { .. } => self.interrupt_flag && !self.shadow,
            Injection::Nmi => !self.nmi_blocked && !self.shadow,
            _ => true,
        }
    }
}

/// What hv does with a guest's events as it enters the guest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plan {
    /// The event that hv injects.
    pub inject: Option<Injection>,
    pub interrupt_window: bool,
    pub nmi_window: bool,
}

/// The breakpoints that DR7 value `dr7` enables, locally or globally, as B0 to B3 report them
/// (`spec::enabled_breakpoints`).
pub fn enabled_breakpoints(dr7: u64) -> (m: u64)
    ensures
        m == spec::enabled_breakpoints(dr7),
{
    let b0: u64 = if dr7 & 3 != 0 {
        1
    } else {
        0
    };
    let b1: u64 = if dr7 & 0xc != 0 {
        2
    } else {
        0
    };
    let b2: u64 = if dr7 & 0x30 != 0 {
        4
    } else {
        0
    };
    let b3: u64 = if dr7 & 0xc0 != 0 {
        8
    } else {
        0
    };
    b0 | b1 | b2 | b3
}

/// Whether a guest whose pending debug exceptions are `pending` (`Reg::PendingDebug`) and whose
/// DR7 is `dr7` has a debug exception that its next entry delivers before any event
/// (`spec::debug_pending`). Both backends decide it this way: VMX's entry delivers it unless the
/// entry is vectoring (SDM Vol. 3C §29.7.3), and hv-svm, whose VMCB has no such field, injects it
/// itself (V9).
pub fn debug_pending(pending: u64, dr7: u64) -> (r: bool)
    ensures
        r == spec::debug_pending(pending, dr7),
{
    pending & (0x10 | enabled_breakpoints(dr7)) != 0
}

/// The instruction length that an exit reports where it cut the delivery of `i` short and hv
/// completes no instruction (`spec::cut_len`): a software event's, and 0 otherwise.
pub fn cut_len(i: Option<Injection>) -> (l: u8)
    ensures
        l == spec::cut_len(i),
        l <= 15,
{
    match i {
        Some(Injection::Software { insn_len, .. }) => {
            proof {
                assert(insn_len & 0xf <= 15) by (bit_vector);
            }
            insn_len & 0xf
        },
        _ => 0,
    }
}

/// `interrupt` if CR8, `cr8`, doesn't hold it back (`spec::above_cr8`), and `None` otherwise, for a
/// guest whose VMM keeps its APIC (stage A). `plan` takes the result, so hv neither injects an
/// interrupt that CR8 holds back nor opens a window for it: the interrupt window opens whatever CR8
/// is, so it would only bring the guest back to the same plan. The guest's writes of CR8 exit
/// instead, and hv plans again after each.
pub fn above_cr8(interrupt: Option<u8>, cr8: u8) -> (r: Option<u8>)
    ensures
        r == spec::above_cr8(interrupt, cr8),
{
    match interrupt {
        Some(vector) if cr8 < vector / 16 => interrupt,
        _ => None,
    }
}

/// Plans an entry with the delivery that the last exit interrupted, a pending NMI, the pending
/// external interrupt, and whether the entry delivers a debug exception first (`debug_pending`):
/// hv injects what `spec::chosen` says, only ever an event that the guest can take (T8), and
/// requests windows for the events left waiting. While it holds an interrupted delivery back, it
/// requests only that event's window: no other event can go first, so any other window would only
/// bring the guest back to the same plan, again and again if that window is already open.
///
/// A pending debug exception is a trap of the guest's last instruction, which the processor takes
/// before NMIs and interrupts (SDM Vol. 3A, Table 7-2). So while one is pending, hv injects no NMI
/// or interrupt fresh, and requests the windows of both, which bring the guest back once it has
/// taken the trap: a debug trap goes ahead of an NMI window's exit, and its delivery through an
/// interrupt gate clears RFLAGS.IF. A delivery that an exit cut short never waits for it, so
/// neither does the exception that the VMM asked for (pending event 0): that entry is vectoring,
/// and VM entry treats the pending debug exception as VMX does after such an event, keeping it only
/// after a software interrupt or exception under blocking by MOV SS, and otherwise losing it (SDM
/// Vol. 3C §29.7.3).
pub fn plan(
    interrupted: Option<Injection>,
    nmi: bool,
    interrupt: Option<u8>,
    state: Interruptibility,
    debug_pending: bool,
) -> (p: Plan)
    ensures
        p.inject == spec::chosen(interrupted, nmi, interrupt, state, debug_pending),
        p.inject matches Some(e) ==> state.can_take(e),
        debug_pending ==> p.inject == if interrupted matches Some(e) && state.can_take(e) {
            interrupted
        } else {
            None
        },
        debug_pending && interrupted is None ==> p.interrupt_window == (interrupt is Some)
            && p.nmi_window == nmi,
        p.nmi_window == if interrupted is Some && p.inject is None {
            interrupted == Some(Injection::Nmi)
        } else {
            nmi && !(interrupted is None && p.inject == Some(Injection::Nmi))
        },
        p.interrupt_window == if interrupted is Some && p.inject is None {
            interrupted matches Some(Injection::Interrupt { .. })
        } else {
            interrupt is Some && !(interrupted is None && p.inject matches Some(
                Injection::Interrupt { .. },
            ))
        },
{
    let candidate = match (interrupted, interrupt) {
        (Some(e), _) => Some(e),
        (None, _) if debug_pending => None,
        (None, _) if nmi && state.can_take(Injection::Nmi) => Some(Injection::Nmi),
        (None, Some(vector)) => Some(Injection::Interrupt { vector }),
        (None, None) => None,
    };
    let inject = match candidate {
        Some(e) if state.can_take(e) => Some(e),
        _ => None,
    };
    let fresh = interrupted.is_none() && inject.is_some();
    let fresh_nmi = fresh && matches!(inject, Some(Injection::Nmi));
    let fresh_interrupt = fresh && matches!(inject, Some(Injection::Interrupt { .. }));
    if interrupted.is_some() && inject.is_none() {
        Plan {
            inject,
            interrupt_window: matches!(interrupted, Some(Injection::Interrupt { .. })),
            nmi_window: matches!(interrupted, Some(Injection::Nmi)),
        }
    } else {
        Plan {
            inject,
            interrupt_window: interrupt.is_some() && !fresh_interrupt,
            nmi_window: nmi && !fresh_nmi,
        }
    }
}

} // verus!
