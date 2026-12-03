// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Reflecting an exception that hv intercepted, such as a child's #DB or #AC, back into the guest
//! as the CPU would have delivered it (docs/architecture/exits-and-interrupts.md). The exit comes
//! before the delivery, and an injected exception doesn't record what a delivery records, so hv
//! records it from the exit, as KVM does: DR6 and DR7.GD for #DB, CR2 for #PF, and RFLAGS.RF for
//! a fault. INT1, INT3, and INTO exit on the instruction itself, so hv injects them as software
//! exceptions, which return past it.

use vstd::prelude::*;

use crate::event::Injection;
use crate::exit::Exit;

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
/// long, and the guest state that the delivery records, from the state `before`.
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
        _ => (Injection::Nmi, before),
    }
}

#[verifier::when_used_as_spec(spec_reflect)]
pub fn reflect(e: Exit, insn_len: u8, before: Recorded) -> (r: (Injection, Recorded))
    requires
        e is Exception,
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
        _ => (Injection::Nmi, before),
    }
}

} // verus!
