// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Reflecting an exception that hv intercepted, such as a child's #DB or #AC, back into the guest
//! as the CPU would have delivered it (docs/architecture/exits-and-interrupts.md). The exit comes
//! before the delivery, and an injected exception doesn't record what a delivery records, so hv
//! records it from the exit, as KVM does: DR6 and DR7.GD for #DB, CR2 for #PF, and RFLAGS.RF for
//! a fault. INT1, INT3, and INTO exit on the instruction itself, so hv injects them as software
//! exceptions, which return past it. An exception that arose while the guest took another event
//! combines with that event as on hardware (`combine`): the CVE-2015-5307 and CVE-2015-8104 loops
//! are such exceptions, each raised by the delivery of the one before. So once hv reflects such an
//! exception into a child, it returns the CPU to the root before it enters the child again
//! (`reflection`; owner decision, 2026-12-02): a loop then costs the child a dispatch per
//! exception, and never keeps the CPU in hv.

use vstd::prelude::*;

use crate::event::Injection;
use crate::exit::{Exit, ExitInfo};

#[cfg(test)]
mod tests;

verus! {

/// The DR6 bits that read as 1 unless a #DB reports their condition: the reserved bits fixed to
/// 1, and BLD (bit 11) and RTM (bit 16), which are active low.
pub const DR6_ACTIVE_LOW: u64 = 0xffff_0ff0;

/// The DR6 bits that every #DB sets unless it reports their condition: `DR6_ACTIVE_LOW` but BLD,
/// which other debug exceptions leave as it was, so that a bus lock's report stays until software
/// sets the bit again (SDM Vol. 3B, "Debug Status Register (DR6)").
pub const DR6_SET: u64 = 0xffff_07f0;

/// The conditions that a #DB's payload can report, active high: B0 to B3 (bits 3:0), BLD (11),
/// BD (13), BS (14), BT (15), and RTM (16).
pub const DEBUG_CONDITIONS: u64 = 0x1_e80f;

/// DR7.GD, which delivering a #DB clears.
pub const DR7_GD: u64 = 1 << 13;

/// RFLAGS.RF, which delivering a fault sets in the RFLAGS image that it pushes.
pub const RFLAGS_RF: u64 = 1 << 16;

/// The guest state that delivering an exception records, besides the stack and RIP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Recorded {
    pub rflags: u64,
    pub dr6: u64,
    pub dr7: u64,
    pub cr2: u64,
}

/// How an exception that arose while the CPU delivered another event combines with that event
/// (`combine`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Combined {
    /// The new exception goes first, and then `after`, an NMI or an external interrupt whose
    /// delivery it cut short or came before (`preempt`), once the guest can take it.
    First { after: Option<Injection> },
    /// A double fault replaces both.
    Double,
    /// The guest shuts down, as on a triple fault.
    Shutdown,
}

/// What hv does once it intercepts an exception (`reflection`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reflection {
    /// hv records `recorded` in the VP's state, and injects `now` at the next entry and then
    /// `after` once the VP can take it. If `to_root`, it first returns the CPU to the root, with
    /// DispatchVp's interrupted outcome, and enters the VP again only when the root dispatches
    /// it.
    Inject { now: Injection, after: Option<Injection>, recorded: Recorded, to_root: bool },
    /// The VP shuts down, as on a triple fault: the exception arose while it took a double fault,
    /// or a machine check came while it took or awaited another one.
    Shutdown,
}

/// DR6 once the CPU delivers a #DB with conditions `payload` to a guest whose DR6 is `dr6`: B0 to
/// B3 report this #DB's breakpoints only, BLD stays as it was unless this #DB reports a bus lock,
/// the other conditions accumulate, and the bits that no condition sets read as fixed (bit 12 as
/// 0).
pub open spec fn spec_debug_status(dr6: u64, payload: u64) -> u64 {
    (((dr6 & !0xfu64) | DR6_SET | payload) ^ (payload & DR6_ACTIVE_LOW)) & !0x1000u64
}

#[verifier::when_used_as_spec(spec_debug_status)]
pub fn debug_status(dr6: u64, payload: u64) -> (r: u64)
    ensures
        r == debug_status(dr6, payload),
{
    (((dr6 & !0xfu64) | DR6_SET | payload) ^ (payload & DR6_ACTIVE_LOW)) & !0x1000u64
}

/// Delivering exception `vector` sets RF in the RFLAGS image that it pushes: every fault does,
/// but not the traps (#BP, #OF, and #DB, whose instruction breakpoints the handler resumes from
/// itself) or the aborts (#DF, #MC).
pub open spec fn spec_sets_rf(vector: u8) -> bool {
    !(vector == 1 || vector == 3 || vector == 4 || vector == 8 || vector == 18)
}

#[verifier::when_used_as_spec(spec_sets_rf)]
pub fn sets_rf(vector: u8) -> (r: bool)
    ensures
        r == sets_rf(vector),
{
    !(vector == 1 || vector == 3 || vector == 4 || vector == 8 || vector == 18)
}

/// What hv injects to reflect intercepted exception `e`, whose instruction is `insn_len` bytes
/// long, and the guest state that the delivery records, from the state `before`. The root's
/// machine check is #MC, an abort with no error code, whose delivery records nothing.
pub open spec fn spec_reflect(e: Exit, insn_len: u8, before: Recorded) -> (Injection, Recorded) {
    match e {
        Exit::Exception { vector, error_code, payload, software } => {
            let dr7 = if vector == 1 {
                before.dr7 & !DR7_GD
            } else {
                before.dr7
            };
            if software {
                (
                    Injection::Software { vector, insn_len, exception: true },
                    Recorded { dr7, ..before },
                )
            } else {
                let rflags = if sets_rf(vector) {
                    before.rflags | RFLAGS_RF
                } else {
                    before.rflags
                };
                let dr6 = if vector == 1 {
                    debug_status(before.dr6, payload)
                } else {
                    before.dr6
                };
                let cr2 = if vector == 14 {
                    payload
                } else {
                    before.cr2
                };
                (Injection::Exception { vector, error_code }, Recorded { rflags, dr6, dr7, cr2 })
            }
        },
        Exit::MachineCheck { .. } => (
            Injection::Exception { vector: 18, error_code: None },
            before,
        ),
        _ => (Injection::Nmi, before),
    }
}

#[verifier::when_used_as_spec(spec_reflect)]
pub fn reflect(e: Exit, insn_len: u8, before: Recorded) -> (r: (Injection, Recorded))
    requires
        e is Exception || e is MachineCheck,
    ensures
        r == reflect(e, insn_len, before),
{
    match e {
        Exit::Exception { vector, error_code, payload, software } => {
            let dr7 = if vector == 1 {
                before.dr7 & !DR7_GD
            } else {
                before.dr7
            };
            if software {
                (
                    Injection::Software { vector, insn_len, exception: true },
                    Recorded { dr7, ..before },
                )
            } else {
                let rflags = if sets_rf(vector) {
                    before.rflags | RFLAGS_RF
                } else {
                    before.rflags
                };
                let dr6 = if vector == 1 {
                    debug_status(before.dr6, payload)
                } else {
                    before.dr6
                };
                let cr2 = if vector == 14 {
                    payload
                } else {
                    before.cr2
                };
                (Injection::Exception { vector, error_code }, Recorded { rflags, dr6, dr7, cr2 })
            }
        },
        Exit::MachineCheck { .. } => (
            Injection::Exception { vector: 18, error_code: None },
            before,
        ),
        _ => (Injection::Nmi, before),
    }
}

/// Exception `vector` is contributory: #DE, #TS, #NP, #SS, #GP, or #CP.
pub open spec fn spec_contributory(vector: u8) -> bool {
    vector == 0 || vector == 10 || vector == 11 || vector == 12 || vector == 13 || vector == 21
}

#[verifier::when_used_as_spec(spec_contributory)]
pub fn contributory(vector: u8) -> (r: bool)
    ensures
        r == contributory(vector),
{
    vector == 0 || vector == 10 || vector == 11 || vector == 12 || vector == 13 || vector == 21
}

/// Exception `second`, raised while the CPU delivers exception `first`, makes a double fault:
/// both are contributory, or `first` is a page fault and `second` a contributory exception or
/// another page fault.
pub open spec fn spec_doubles(first: u8, second: u8) -> bool {
    (contributory(first) || first == 14) && (contributory(second) || first == 14 && second == 14)
}

#[verifier::when_used_as_spec(spec_doubles)]
pub fn doubles(first: u8, second: u8) -> (r: bool)
    ensures
        r == doubles(first, second),
{
    (contributory(first) || first == 14) && (contributory(second) || first == 14 && second == 14)
}

/// Exception `second`, raised while the CPU delivers exception `first`, shuts the guest down:
/// `first` is a double fault, or both are machine checks (SDM Vol. 3B, IA32_MCG_STATUS.MCIP).
pub open spec fn spec_shuts_down(first: u8, second: u8) -> bool {
    first == 8 || first == 18 && second == 18
}

#[verifier::when_used_as_spec(spec_shuts_down)]
pub fn shuts_down(first: u8, second: u8) -> (r: bool)
    ensures
        r == shuts_down(first, second),
{
    first == 8 || first == 18 && second == 18
}

/// How exception `vector`, which hv reflects, combines with `interrupted`, the delivery that its
/// exit interrupted, as the CPU handles an exception that arises while it delivers another event
/// (SDM Vol. 3A, "Conditions for Generating a Double Fault"). A pair that `shuts_down` shuts the
/// guest down; a pair that `doubles` gives a double fault; otherwise the new exception goes
/// first. Then an interrupted exception or software event is dropped, as KVM does, since its
/// instruction runs again, and an NMI or external interrupt is delivered after the new exception.
pub open spec fn spec_combine(interrupted: Option<Injection>, vector: u8) -> Combined {
    match interrupted {
        Some(Injection::Exception { vector: first, .. }) => if shuts_down(first, vector) {
            Combined::Shutdown
        } else if doubles(first, vector) {
            Combined::Double
        } else {
            Combined::First { after: None }
        },
        Some(Injection::Nmi) | Some(Injection::Interrupt { .. }) => Combined::First {
            after: interrupted,
        },
        _ => Combined::First { after: None },
    }
}

#[verifier::when_used_as_spec(spec_combine)]
pub fn combine(interrupted: Option<Injection>, vector: u8) -> (c: Combined)
    ensures
        c == combine(interrupted, vector),
{
    match interrupted {
        Some(Injection::Exception { vector: first, .. }) => if shuts_down(first, vector) {
            Combined::Shutdown
        } else if doubles(first, vector) {
            Combined::Double
        } else {
            Combined::First { after: None }
        },
        Some(Injection::Nmi) | Some(Injection::Interrupt { .. }) => Combined::First {
            after: interrupted,
        },
        _ => Combined::First { after: None },
    }
}

/// How a machine check that failed the VM entry combines with `planned`, the injection that the
/// entry would have made, whose delivery never began. The machine check outranks every other
/// event, so it goes first, and the CPU's rule for concurrent events applies (SDM Vol. 3A,
/// "Priority Among Concurrent Exceptions and Interrupts"): a planned NMI or external interrupt
/// stays pending, to be delivered after it, and a planned exception or software event is
/// discarded. A fault or a software event arises again when its instruction runs again, and a
/// trap is lost, as on the CPU. A planned machine check, which the entry was to inject for an
/// earlier one, shuts the guest down, as one during another's delivery does (`shuts_down`).
pub open spec fn spec_preempt(planned: Option<Injection>) -> Combined {
    match planned {
        Some(Injection::Exception { vector, .. }) => if vector == 18 {
            Combined::Shutdown
        } else {
            Combined::First { after: None }
        },
        Some(Injection::Nmi) | Some(Injection::Interrupt { .. }) => Combined::First {
            after: planned,
        },
        _ => Combined::First { after: None },
    }
}

#[verifier::when_used_as_spec(spec_preempt)]
pub fn preempt(planned: Option<Injection>) -> (c: Combined)
    ensures
        c == preempt(planned),
{
    match planned {
        Some(Injection::Exception { vector, .. }) => if vector == 18 {
            Combined::Shutdown
        } else {
            Combined::First { after: None }
        },
        Some(Injection::Nmi) | Some(Injection::Interrupt { .. }) => Combined::First {
            after: planned,
        },
        _ => Combined::First { after: None },
    }
}

/// What hv does once it intercepts exception exit `info` of a VP of the root (`root`) or a
/// child, or takes the root's machine check, whose state that a delivery records is `before`: the
/// exception's reflection (`reflect`), combined with the delivery that the exit interrupted
/// (`combine`), or with the injection that the entry planned, after a machine check that failed
/// the entry (`preempt`). A double fault records nothing else of the exceptions that it replaces,
/// but a page fault's CR2 stays: the CPU loads CR2 whenever it detects a page fault, even one that
/// becomes a double fault (SDM Vol. 3A, "Interrupt 14—Page-Fault Exception (#PF)"). After an exit
/// that interrupted a delivery, as every exit of an exception-delivery loop does, hv returns a
/// child's CPU to the root (`to_root`); at the root, it enters the root again, which only delays
/// the root itself.
pub open spec fn spec_reflection(info: ExitInfo, before: Recorded, root: bool) -> Reflection {
    let reflected = reflect(info.exit, info.insn_len, before);
    let (vector, failed_entry) = match info.exit {
        Exit::Exception { vector, .. } => (vector, false),
        Exit::MachineCheck { entry } => (18, entry),
        _ => (0, false),
    };
    let to_root = !root && info.interrupted is Some;
    let combined = if failed_entry {
        preempt(info.interrupted)
    } else {
        combine(info.interrupted, vector)
    };
    match combined {
        Combined::First { after } => Reflection::Inject {
            now: reflected.0,
            after,
            recorded: reflected.1,
            to_root,
        },
        Combined::Double => Reflection::Inject {
            now: Injection::Exception { vector: 8, error_code: Some(0) },
            after: None,
            recorded: Recorded { cr2: reflected.1.cr2, ..before },
            to_root,
        },
        Combined::Shutdown => Reflection::Shutdown,
    }
}

#[verifier::when_used_as_spec(spec_reflection)]
pub fn reflection(info: ExitInfo, before: Recorded, root: bool) -> (r: Reflection)
    requires
        info.exit is Exception || info.exit is MachineCheck,
    ensures
        r == reflection(info, before, root),
{
    let reflected = reflect(info.exit, info.insn_len, before);
    let (vector, failed_entry) = match info.exit {
        Exit::Exception { vector, .. } => (vector, false),
        Exit::MachineCheck { entry } => (18, entry),
        _ => (0, false),
    };
    let to_root = !root && info.interrupted.is_some();
    let combined = if failed_entry {
        preempt(info.interrupted)
    } else {
        combine(info.interrupted, vector)
    };
    match combined {
        Combined::First { after } => Reflection::Inject {
            now: reflected.0,
            after,
            recorded: reflected.1,
            to_root,
        },
        Combined::Double => Reflection::Inject {
            now: Injection::Exception { vector: 8, error_code: Some(0) },
            after: None,
            recorded: Recorded { cr2: reflected.1.cr2, ..before },
            to_root,
        },
        Combined::Shutdown => Reflection::Shutdown,
    }
}

} // verus!
