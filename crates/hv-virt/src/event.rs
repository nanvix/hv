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

/// Plans an entry with the delivery that the last exit interrupted, a pending NMI, and the
/// pending external interrupt: hv injects what `spec::chosen` says, only ever an event that the
/// guest can take (T8), and requests windows for the events left waiting. While it holds an
/// interrupted delivery back, it requests only that event's window: no other event can go first,
/// so any other window would only bring the guest back to the same plan, again and again if that
/// window is already open.
pub fn plan(
    interrupted: Option<Injection>,
    nmi: bool,
    interrupt: Option<u8>,
    state: Interruptibility,
) -> (p: Plan)
    ensures
        p.inject == spec::chosen(interrupted, nmi, interrupt, state),
        p.inject matches Some(e) ==> state.can_take(e),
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
