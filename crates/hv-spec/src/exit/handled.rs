// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The effect of an exit that hv handles itself (`super::handled_effect`, #2232), for a child's VP,
//! decoded from what the VMCS reports about the exit (`ExitInfo`), in VMX's format: its basic exit
//! reason (Intel SDM Vol. 3C, Appendix C, as hv-hwspec's `vmx::exit_info` names them), its
//! qualification, and its interruption information. The backend reports SVM's exits in the same
//! format (#2787). hv handles each exit in one of three ways, which hv-vp's `child::Handled` names:
//! - it completes the instruction (`completed`), as it completes every instruction that it emulates
//!   (`abi::past_vmcall`);
//! - it raises an exception in the VP (`raised`), which the VP takes at its next entry with RIP
//!   still at the instruction;
//! - for the exits that only interrupt the VP, it leaves the registers as they were.
//!
//! In each case the delivery that the exit cut short, if any, waits first (`redo`), as it does
//! after an exit that hv forwards (`super::saved`), and a raised exception displaces it: hv puts
//! an NMI or an interrupt back as hv-spec's `Untake` step, outside the registers. The effects of
//! the CR accesses, the MSRs that `handled` covers, XSETBV and the exceptions that hv reflects are
//! their own functions, which this file leaves opaque for now (#2232). The root's exits all are
//! (`root_effect`, #2788).

use vstd::prelude::*;

use hv_abi_verus::register::register_name;
use hv_hwspec::vmx::exit_info::{
    EXIT_EXCEPTION_OR_NMI, EXIT_GETSEC, EXIT_INVD, EXIT_MACHINE_CHECK, EXIT_MONITOR, EXIT_MWAIT,
    EXIT_PAUSE, EXIT_RDPMC, EXIT_WBINVD,
};
use vstd::arithmetic::power2::pow2;

use super::{Exit, ExitInfo, cut_short};
use crate::abi::{field, past_vmcall, reg, reg_value};
use crate::prim::*;
use crate::state::*;

pub mod proofs;

verus! {

/// The vector of #UD, the invalid-opcode exception.
pub spec const UD_VECTOR: nat = 6;

/// The vector of #GP, the general-protection exception.
pub spec const GP_VECTOR: nat = 13;

/// RFLAGS.RF, bit 16, the resume flag.
pub spec const RFLAGS_RF_BIT: nat = 16;

/// Registers `regs` once the exit that `info` reports ends, before hv's handling of it: the event
/// whose delivery the exit cut short, if any (`cut_short`), becomes the VP's pending interruption,
/// which hv delivers again at the VP's next entry; otherwise the pending interruption stays. Its
/// PIC origin, hv's own register, which a child's VP holds (`child_init_state`), stays the PIC's
/// only if the pending interruption was the PIC's, and the exit cut that same interruption short;
/// otherwise it's clear (hv-vp's `child::keep` and `child::Pic`).
pub open spec fn redo(regs: Regs, info: ExitInfo) -> Regs {
    let pending = reg(register_name::PENDING_INTERRUPTION);
    let origin = reg(register_name::PENDING_INTERRUPTION_ORIGIN);
    let c = cut_short(info);
    if c == 0 {
        regs
    } else if regs.contains_key(origin) {
        regs.insert(pending, c).insert(
            origin,
            if reg_value(regs, origin) == 1 && reg_value(regs, pending) == c {
                1
            } else {
                0
            },
        )
    } else {
        regs.insert(pending, c)
    }
}

/// Registers `regs` once hv completes the instruction that exited, as `info` reports it: the
/// delivery to redo first (`redo`), and then RIP past the instruction, whose length `info`
/// reports, as hv completes every instruction that it emulates (`abi::past_vmcall`).
pub open spec fn completed(regs: Regs, info: ExitInfo) -> Regs {
    past_vmcall(redo(regs, info), info.instruction_length)
}

/// Registers `regs` once hv raises exception `vector`, with error code `error_code` if it has
/// one, in the VP: the exception becomes the VP's pending interruption, which its next entry
/// delivers, with no PIC origin, and RIP stays at the instruction. RFLAGS.RF is set, as delivering
/// a fault sets it in the RFLAGS image that it pushes (SDM Vol. 3A §6.12.1), since an injection
/// pushes RFLAGS as it is. In real mode (CR0.PE, bit 0, clear) the exception pushes no error code,
/// and VM entry refuses to deliver one there (SDM Vol. 3C §27.2.1.3), so hv drops it. The delivery
/// that the exit cut short, or the one that waited, gives way to it (hv-spec's `Untake`).
pub open spec fn raised(regs: Regs, vector: nat, error_code: Option<nat>) -> Regs {
    use hv_abi_verus::register::pending_interruption as kind;
    let pending = reg(register_name::PENDING_INTERRUPTION);
    let origin = reg(register_name::PENDING_INTERRUPTION_ORIGIN);
    let rflags = reg(register_name::RFLAGS);
    let flags = reg_value(regs, rflags) as nat;
    let protected = field(reg_value(regs, reg(register_name::CR0)) as nat, 0, 2) == 1;
    let error = match error_code {
        Some(code) if protected => 0x10 + 0x1_0000_0000 * field(code, 0, 0x1_0000_0000) as int,
        _ => 0,
    };
    let value = 1 + 2 * kind::EXCEPTION as int + 0x1_0000 * field(vector, 0, 0x100) as int + error;
    let set = regs.insert(
        rflags,
        flags + (1 - field(flags, RFLAGS_RF_BIT, 2)) * pow2(RFLAGS_RF_BIT),
    ).insert(pending, value);
    if regs.contains_key(origin) {
        set.insert(origin, 0)
    } else {
        set
    }
}

/// The effect of a child's access to control register `CrAccess`, which the exit's qualification
/// details (hv-hwspec's `vmx::exit_info::cr_access`). Opaque until #2232 defines it.
#[verifier::opaque]
pub open spec fn cr_effect(
    info: ExitInfo,
    regs: Regs,
    cpuid: spec_fn(nat, nat) -> (nat, nat, nat, nat),
) -> Regs {
    arbitrary::<spec_fn(nat, ExitInfo, Regs, spec_fn(nat, nat) -> (nat, nat, nat, nat)) -> Regs>()(
        0,
        info,
        regs,
        cpuid,
    )
}

/// The effect of a child's XSETBV. Opaque until #2232 defines it.
#[verifier::opaque]
pub open spec fn xsetbv_effect(
    info: ExitInfo,
    regs: Regs,
    cpuid: spec_fn(nat, nat) -> (nat, nat, nat, nat),
) -> Regs {
    arbitrary::<spec_fn(nat, ExitInfo, Regs, spec_fn(nat, nat) -> (nat, nat, nat, nat)) -> Regs>()(
        1,
        info,
        regs,
        cpuid,
    )
}

/// The effect of a child's RDMSR, or WRMSR if `write`, of `msr`, which its partition's policy
/// covers, on a platform with `backend`. Opaque until #2232 defines it.
#[verifier::opaque]
pub open spec fn msr_effect(
    msr: nat,
    write: bool,
    info: ExitInfo,
    regs: Regs,
    cpuid: spec_fn(nat, nat) -> (nat, nat, nat, nat),
    policy: Policy,
    backend: Backend,
) -> Regs {
    arbitrary::<
        spec_fn(
            nat,
            bool,
            ExitInfo,
            Regs,
            spec_fn(nat, nat) -> (nat, nat, nat, nat),
            Policy,
            Backend,
        ) -> Regs,
    >()(msr, write, info, regs, cpuid, policy, backend)
}

/// The effect of an exception that hv intercepts in a child and reflects (#AC, #DB, and #MC),
/// which the exit's interruption information and qualification detail. Opaque until #2232
/// defines it.
#[verifier::opaque]
pub open spec fn reflected(info: ExitInfo, regs: Regs) -> Regs {
    arbitrary::<spec_fn(ExitInfo, Regs) -> Regs>()(info, regs)
}

/// The effect of an exit of the root's VP that hv handles itself. Opaque: #2788 defines each case
/// together with its proof against hv-vp's `root::spec::step`.
#[verifier::opaque]
pub open spec fn root_effect(
    exit: Exit,
    info: ExitInfo,
    regs: Regs,
    cpuid: spec_fn(nat, nat) -> (nat, nat, nat, nat),
    policy: Policy,
    backend: Backend,
) -> Regs {
    arbitrary::<
        spec_fn(
            Exit,
            ExitInfo,
            Regs,
            spec_fn(nat, nat) -> (nat, nat, nat, nat),
            Policy,
            Backend,
        ) -> Regs,
    >()(exit, info, regs, cpuid, policy, backend)
}

/// The effect of exit `exit` of a child's VP, which `info` reports, with registers `regs`, CPUID
/// view `cpuid`, MSR policy `policy`, on a platform with `backend`:
/// - a VMX instruction (or, under SVM, an SVM instruction, INVLPGB, or RDPRU) and a VMCALL that
///   the TLFS refuses raise #UD, and so do MONITOR, MWAIT, and GETSEC, which the child's CPUID
///   hides;
/// - RDPMC raises #GP(0), since a child has no PMU;
/// - INVD, WBINVD, and PAUSE complete with no other effect: the VP's memory is write-back and
///   coherent, so the caches hold nothing to write back or drop for it;
/// - the preemption timer only bounds the run, so it keeps the registers but for the delivery to
///   redo;
/// - the CR accesses, the MSRs, XSETBV, and the exceptions that hv reflects are their own
///   functions (`cr_effect`, `msr_effect`, `xsetbv_effect`, `reflected`).
///
/// The model sends a child no other exit to `handled` (`super::exit`), and the backend reports no
/// other reason for `Local` (#2787), so the rest keep the registers but for the delivery to redo.
pub open spec fn child_effect(
    exit: Exit,
    info: ExitInfo,
    regs: Regs,
    cpuid: spec_fn(nat, nat) -> (nat, nat, nat, nat),
    policy: Policy,
    backend: Backend,
) -> Regs {
    match exit {
        Exit::VmxInstruction | Exit::VmcallRefused => raised(regs, UD_VECTOR, None),
        Exit::Local => {
            let reason = info.reason;
            if reason == EXIT_MONITOR as nat || reason == EXIT_MWAIT as nat || reason
                == EXIT_GETSEC as nat {
                raised(regs, UD_VECTOR, None)
            } else if reason == EXIT_RDPMC as nat {
                raised(regs, GP_VECTOR, Some(0))
            } else if reason == EXIT_INVD as nat || reason == EXIT_WBINVD as nat || reason
                == EXIT_PAUSE as nat {
                completed(regs, info)
            } else if reason == EXIT_EXCEPTION_OR_NMI as nat || reason
                == EXIT_MACHINE_CHECK as nat {
                reflected(info, regs)
            } else {
                redo(regs, info)
            }
        },
        Exit::PreemptionTimer => redo(regs, info),
        Exit::CrAccess { .. } => cr_effect(info, regs, cpuid),
        Exit::Xsetbv => xsetbv_effect(info, regs, cpuid),
        Exit::Msr { msr, write, .. } => msr_effect(msr, write, info, regs, cpuid, policy, backend),
        _ => redo(regs, info),
    }
}

} // verus!
