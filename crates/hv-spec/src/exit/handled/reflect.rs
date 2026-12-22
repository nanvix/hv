// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The effect of an exception that hv intercepts in a child and reflects back into it
//! (`reflected`), as hv-virt's `reflect::reflection` decides it, restated over the VP's registers
//! and the exit's report, since hv-spec doesn't depend on hv-virt. The exit comes before the
//! delivery, so hv records what the delivery would have recorded: DR6 and DR7.GD for #DB, CR2 for
//! #PF, and RFLAGS.RF for a fault. INT1, INT3, and INTO exit on the instruction itself, so hv
//! injects them as software exceptions, which return past it. An exception that arose while the
//! VP took another event combines with that event as on hardware (Intel SDM Vol. 3A, "Conditions
//! for Generating a Double Fault"): into a shutdown, a double fault, or the new exception first.

use vstd::prelude::*;

use hv_abi_verus::register::pending_interruption as kind;
use hv_abi_verus::register::register_name;
use vstd::arithmetic::power2::pow2;

use crate::abi::{field, reg, reg_value};
use crate::exit::ExitInfo;
use crate::prim::*;

pub mod proofs;

verus! {

/// The vector of #DB, the debug exception.
pub spec const DB_VECTOR: nat = 1;

/// The vector of #DF, the double fault.
pub spec const DF_VECTOR: nat = 8;

/// The vector of #PF, the page fault.
pub spec const PF_VECTOR: nat = 14;

/// The vector of #MC, the machine check.
pub spec const MC_VECTOR: nat = 18;

/// The DR6 bits that read as 1 unless a #DB reports their condition: the reserved bits fixed to
/// 1, and BLD (bit 11) and RTM (bit 16), which are active low.
pub spec const DR6_ACTIVE_LOW: u64 = 0xffff_0ff0;

/// The DR6 bits that every #DB sets unless it reports their condition: `DR6_ACTIVE_LOW` but BLD,
/// which other debug exceptions leave as it was.
pub spec const DR6_SET: u64 = 0xffff_07f0;

/// The conditions that a #DB's exit qualification reports, active high: B0 to B3 (bits 3:0), BLD
/// (11), BD (13), BS (14), BT (15), and RTM (16) (hv-hwspec's `vmx::exit_info::debug_qualification`).
pub spec const DEBUG_CONDITIONS: u64 = 0x1_e80f;

/// DR7.GD, bit 13, which delivering a #DB clears.
pub spec const DR7_GD: u64 = 0x2000;

/// RFLAGS.RF, bit 16, which delivering a fault sets in the RFLAGS image that it pushes.
pub spec const RFLAGS_RF: u64 = 0x1_0000;

/// DR6 once the processor delivers a #DB with conditions `payload` to a VP whose DR6 is `dr6`: B0
/// to B3 report this #DB's breakpoints only, BLD stays as it was unless this #DB reports a bus
/// lock, the other conditions accumulate, and the bits that no condition sets read as fixed (bit
/// 12 as 0).
pub open spec fn debug_status(dr6: u64, payload: u64) -> u64 {
    (((dr6 & !0xfu64) | DR6_SET | payload) ^ (payload & DR6_ACTIVE_LOW)) & !0x1000u64
}

/// Delivering exception `vector` sets RF in the RFLAGS image that it pushes: every fault does, but
/// not the traps (#BP, #OF, and #DB, whose instruction breakpoints the handler resumes from
/// itself) or the aborts (#DF, #MC).
pub open spec fn sets_rf(vector: nat) -> bool {
    !(vector == 1 || vector == 3 || vector == 4 || vector == 8 || vector == 18)
}

/// Exception `vector` is contributory: #DE, #TS, #NP, #SS, #GP, or #CP.
pub open spec fn contributory(vector: nat) -> bool {
    vector == 0 || 10 <= vector <= 13 || vector == 21
}

/// Exception `second`, raised while the processor delivers exception `first`, makes a double
/// fault: both are contributory, or `first` is a page fault and `second` a contributory exception
/// or another page fault.
pub open spec fn doubles(first: nat, second: nat) -> bool {
    (contributory(first) || first == PF_VECTOR) && (contributory(second) || first == PF_VECTOR
        && second == PF_VECTOR)
}

/// Exception `second`, raised while the processor delivers exception `first`, shuts the VP down:
/// `first` is a double fault, or both are machine checks.
pub open spec fn shuts_down(first: nat, second: nat) -> bool {
    first == DF_VECTOR || first == MC_VECTOR && second == MC_VECTOR
}

/// The vector of the exception that the exit that `info` reports intercepted: the vector in bits
/// 7:0 of its interruption information.
pub open spec fn vector(info: ExitInfo) -> nat {
    field(info.interruption_info, 0, 0x100)
}

/// The intercepted exception is a software exception, INT1 (type 5) or INT3 and INTO (type 6),
/// which exits on the instruction itself, rather than a hardware exception (type 3): the type in
/// bits 10:8 of its interruption information.
pub open spec fn software(info: ExitInfo) -> bool {
    let k = field(info.interruption_info, 8, 8);
    k == kind::PRIVILEGED_SOFTWARE_EXCEPTION as nat || k == kind::SOFTWARE_EXCEPTION as nat
}

/// The hardware exception whose delivery the exit that `info` reports cut short, if any: its
/// IDT-vectoring information valid (bit 31), of type 3, with its vector in bits 7:0. A cut-short
/// NMI or external interrupt goes back outside the registers (hv-spec's `Untake`), and a software
/// event is dropped, since its instruction runs again.
pub open spec fn first(info: ExitInfo) -> Option<nat> {
    let v = info.idt_vectoring_info;
    if field(v, 31, 2) == 1 && field(v, 8, 8) == kind::EXCEPTION as nat {
        Some(field(v, 0, 0x100))
    } else {
        None
    }
}

/// The reflection of the exception that `info` reports shuts the VP down: it arose while the VP
/// took a double fault, or it's a machine check that arose while the VP took another one.
pub open spec fn shutdown(info: ExitInfo) -> bool {
    first(info) matches Some(f) && shuts_down(f, vector(info))
}

/// The reflection of the exception that `info` reports makes a double fault, which replaces both.
pub open spec fn double(info: ExitInfo) -> bool {
    first(info) matches Some(f) && !shuts_down(f, vector(info)) && doubles(f, vector(info))
}

/// The TLFS pending-interruption value of the exception that `info` reports, as hv injects it: a
/// hardware exception (type 3) with its vector and the error code that its interruption
/// information says it has (bit 11), or a software exception, privileged (type 5) for vector 1,
/// with its vector and the instruction's length in bits 8:5, as hv-virt's `event::interruption`
/// encodes them.
pub open spec fn injected(info: ExitInfo) -> int {
    let x = vector(info);
    if software(info) {
        let k = if x == DB_VECTOR {
            kind::PRIVILEGED_SOFTWARE_EXCEPTION
        } else {
            kind::SOFTWARE_EXCEPTION
        };
        1 + 2 * k as int + 0x20 * field(info.instruction_length, 0, 0x10) as int + 0x1_0000 * x
    } else {
        let error = if field(info.interruption_info, 11, 2) == 1 {
            0x10 + 0x1_0000_0000 * field(info.interruption_error_code, 0, 0x1_0000_0000) as int
        } else {
            0
        };
        1 + 2 * kind::EXCEPTION as int + 0x1_0000 * x + error
    }
}

/// The TLFS pending-interruption value of the double fault that hv injects in place of both
/// exceptions: #DF, a hardware exception, with error code 0.
pub open spec fn double_fault() -> int {
    1 + 2 * kind::EXCEPTION as int + 0x1_0000 * DF_VECTOR as int + 0x10
}

/// Registers `regs` with pending interruption `value`, which displaces the one that waited, and
/// with no PIC origin, since `value` is an exception or nothing.
pub open spec fn pending(regs: Regs, value: int) -> Regs {
    let origin = reg(register_name::PENDING_INTERRUPTION_ORIGIN);
    let set = regs.insert(reg(register_name::PENDING_INTERRUPTION), value);
    if regs.contains_key(origin) {
        set.insert(origin, 0)
    } else {
        set
    }
}

/// CR2 once the processor detects the exception that `info` reports, in a VP whose CR2 is `cr2`:
/// a hardware #PF loads the faulting address, which the exit's qualification holds, even one that
/// becomes a double fault (SDM Vol. 3A, "Interrupt 14—Page-Fault Exception (#PF)").
pub open spec fn cr2_after(info: ExitInfo, cr2: int) -> int {
    if !software(info) && vector(info) == PF_VECTOR {
        field(info.qualification, 0, pow2(64)) as int
    } else {
        cr2
    }
}

/// Registers `regs` once the processor delivers the exception that `info` reports, alone: the
/// pending interruption that `injected` gives; RFLAGS.RF set for a hardware fault (`sets_rf`);
/// DR6 with the conditions of a hardware #DB, which the exit's qualification reports
/// (`debug_status`); DR7.GD clear for a #DB, INT1's included; and CR2 for a hardware #PF
/// (`cr2_after`).
pub open spec fn delivered(info: ExitInfo, regs: Regs) -> Regs {
    let (rflags, dr6, dr7, cr2) = (
        reg(register_name::RFLAGS),
        reg(register_name::DR6),
        reg(register_name::DR7),
        reg(register_name::CR2),
    );
    let x = vector(info);
    let hardware = !software(info);
    let flags = reg_value(regs, rflags) as u64;
    let status = reg_value(regs, dr6) as u64;
    let control = reg_value(regs, dr7) as u64;
    let payload = field(info.qualification, 0, pow2(64)) as u64 & DEBUG_CONDITIONS;
    pending(
        regs.insert(
            rflags,
            if hardware && sets_rf(x) {
                (flags | RFLAGS_RF) as int
            } else {
                flags as int
            },
        ).insert(
            dr6,
            if hardware && x == DB_VECTOR {
                debug_status(status, payload) as int
            } else {
                status as int
            },
        ).insert(
            dr7,
            if x == DB_VECTOR {
                (control & !DR7_GD) as int
            } else {
                control as int
            },
        ).insert(cr2, cr2_after(info, reg_value(regs, cr2))),
        injected(info),
    )
}

/// The effect of an exception that hv intercepts in a child and reflects, which the exit that
/// `info` reports, on a VP with registers `regs`, as hv-virt's `reflect::reflection` decides it
/// for a child:
/// - if it arose while the VP took a double fault, or it's a machine check that arose while the
///   VP took another one (`shutdown`), the VP shuts down (hv-spec's `Exit::TripleFault` step
///   follows), with no pending interruption: hv clears the delivery that it would redo, and
///   records nothing;
/// - if it makes a double fault with the exception whose delivery it cut short (`double`), #DF
///   with error code 0 waits, and the delivery records nothing but a #PF's CR2;
/// - otherwise it waits as the delivery records it (`delivered`).
///
/// In each case the delivery that the exit cut short gives way: an NMI or an external interrupt
/// goes back outside the registers (hv-spec's `Untake`), and an exception or a software event is
/// dropped, since its instruction runs again. A child's machine check resets the platform instead
/// (hv-virt's `Disposition::Reset`), so hv reflects none, but the definition follows
/// `reflection` for it too.
#[verifier::opaque]
pub open spec fn reflected(info: ExitInfo, regs: Regs) -> Regs {
    let cr2 = reg(register_name::CR2);
    if shutdown(info) {
        pending(regs, 0)
    } else if double(info) {
        pending(regs.insert(cr2, cr2_after(info, reg_value(regs, cr2))), double_fault())
    } else {
        delivered(info, regs)
    }
}

} // verus!
