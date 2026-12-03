// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a VM exit reports in the VM-exit information fields (SDM Vol. 3C §27.9, §30.2): its
//! basic exit reason (Appendix C), the exit qualification of the exits that hv handles, and the
//! event that caused the VM exit or that it interrupted.
//!
//! A VM exit that an instruction causes, unconditionally or through the VM-execution controls
//! (§28.1), saves the address of that instruction as the guest RIP: the instruction hasn't
//! executed (§30.3.3). The VM-exit instruction length field then holds its length in bytes, 1 to
//! 15 (§27.9.4, §30.2.5), so that software that emulates the instruction resumes the guest after
//! it. A VM exit for a bus lock (`EXIT_BUS_LOCK`, with "VMM bus-lock detection") is trap-like
//! instead: it comes after the instruction that asserted the bus lock has completed, so the
//! guest RIP already addresses the next instruction (§28.2).
//!
//! The decoders name only the bits that the SDM defines for the exits in question, within the
//! VMCS configurations of `vmx::controls::controls_modeled`; the SDM leaves the other bits
//! undefined or clear.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;

verus! {

// The basic exit reasons that VMCS configurations within `controls_modeled` allow
// (Appendix C).
/// An exception or an NMI: the VM-exit interruption information says which.
pub const EXIT_EXCEPTION_OR_NMI: u16 = 0;

pub const EXIT_EXTERNAL_INTERRUPT: u16 = 1;

pub const EXIT_TRIPLE_FAULT: u16 = 2;

pub const EXIT_INIT: u16 = 3;

pub const EXIT_SIPI: u16 = 4;

pub const EXIT_INTERRUPT_WINDOW: u16 = 7;

pub const EXIT_NMI_WINDOW: u16 = 8;

pub const EXIT_TASK_SWITCH: u16 = 9;

pub const EXIT_CPUID: u16 = 10;

pub const EXIT_GETSEC: u16 = 11;

pub const EXIT_HLT: u16 = 12;

pub const EXIT_INVD: u16 = 13;

pub const EXIT_INVLPG: u16 = 14;

pub const EXIT_RDPMC: u16 = 15;

pub const EXIT_RDTSC: u16 = 16;

pub const EXIT_VMCALL: u16 = 18;

pub const EXIT_VMCLEAR: u16 = 19;

pub const EXIT_VMLAUNCH: u16 = 20;

pub const EXIT_VMPTRLD: u16 = 21;

pub const EXIT_VMPTRST: u16 = 22;

pub const EXIT_VMREAD: u16 = 23;

pub const EXIT_VMRESUME: u16 = 24;

pub const EXIT_VMWRITE: u16 = 25;

pub const EXIT_VMXOFF: u16 = 26;

pub const EXIT_VMXON: u16 = 27;

/// A control-register access: see `cr_access`.
pub const EXIT_CR_ACCESS: u16 = 28;

/// MOV DR: see `dr_access`.
pub const EXIT_MOV_DR: u16 = 29;

/// An I/O instruction: see `io_access`.
pub const EXIT_IO_INSTRUCTION: u16 = 30;

pub const EXIT_RDMSR: u16 = 31;

pub const EXIT_WRMSR: u16 = 32;

/// A VM-entry failure due to invalid guest state.
pub const EXIT_INVALID_GUEST_STATE: u16 = 33;

/// A VM-entry failure due to MSR loading.
pub const EXIT_MSR_LOADING: u16 = 34;

pub const EXIT_MWAIT: u16 = 36;

pub const EXIT_MONITOR_TRAP_FLAG: u16 = 37;

pub const EXIT_MONITOR: u16 = 39;

pub const EXIT_PAUSE: u16 = 40;

/// A VM-entry failure due to a machine-check event.
pub const EXIT_MACHINE_CHECK: u16 = 41;

/// LGDT, LIDT, SGDT, or SIDT.
pub const EXIT_GDTR_IDTR: u16 = 46;

/// LLDT, LTR, SLDT, or STR.
pub const EXIT_LDTR_TR: u16 = 47;

/// An EPT violation: see `ept_violation`.
pub const EXIT_EPT_VIOLATION: u16 = 48;

pub const EXIT_EPT_MISCONFIG: u16 = 49;

pub const EXIT_INVEPT: u16 = 50;

pub const EXIT_RDTSCP: u16 = 51;

/// The VMX-preemption timer counted down to zero.
pub const EXIT_PREEMPTION_TIMER: u16 = 52;

pub const EXIT_INVVPID: u16 = 53;

/// WBINVD or WBNOINVD.
pub const EXIT_WBINVD: u16 = 54;

pub const EXIT_XSETBV: u16 = 55;

pub const EXIT_RDRAND: u16 = 57;

pub const EXIT_INVPCID: u16 = 58;

pub const EXIT_ENCLS: u16 = 60;

pub const EXIT_RDSEED: u16 = 61;

pub const EXIT_XSAVES: u16 = 63;

pub const EXIT_XRSTORS: u16 = 64;

pub const EXIT_UMWAIT: u16 = 67;

pub const EXIT_TPAUSE: u16 = 68;

/// A bus lock with "VMM bus-lock detection": a trap-like VM exit after the instruction that
/// asserted it (§28.2).
pub const EXIT_BUS_LOCK: u16 = 74;

/// The basic exit reason: bits 15:0 of the exit-reason field (§27.9.1).
pub open spec fn basic_reason(reason: u32) -> u16 {
    bits(reason as u64, 15, 0) as u16
}

/// Whether the exit-reason field reports a VM-entry failure, with basic exit reason 33, 34, or
/// 41, rather than a VM exit: bit 31 (§27.9.1, §29.8).
pub open spec fn entry_failure(reason: u32) -> bool {
    bit(reason as u64, 31)
}

/// The exit qualification of a VM exit due to a debug exception (§30.2.1). Such a VM exit
/// doesn't update DR6 (§30.1): the qualification holds the bits that the exception would have
/// set in DR6, with `bus_lock` and `rtm` set where the active-low DR6.BLD and DR6.RTM would be
/// clear.
pub struct DebugQualification {
    /// B0 to B3, bits 3:0: the breakpoint conditions met, including those that DR7 doesn't
    /// enable.
    pub breakpoints: u64,
    /// BLD, bit 11: a bus lock was asserted with OS bus-lock detection on, at CPL > 0.
    pub bus_lock: bool,
    /// BD, bit 13: a debug-register access was detected.
    pub debug_register_access: bool,
    /// BS, bit 14: a single step, or a taken branch with IA32_DEBUGCTL.BTF.
    pub single_step: bool,
    /// RTM, bit 16: the exception occurred in an RTM region with advanced RTM debugging on.
    pub rtm: bool,
}

/// Decodes the exit qualification of a VM exit due to a debug exception.
pub open spec fn debug_qualification(q: u64) -> DebugQualification {
    DebugQualification {
        breakpoints: bits(q, 3, 0),
        bus_lock: bit(q, 11),
        debug_register_access: bit(q, 13),
        single_step: bit(q, 14),
        rtm: bit(q, 16),
    }
}

/// The kind of a control-register access: bits 5:4 of its exit qualification (§30.2.1).
pub enum CrAccessKind {
    MovTo,
    MovFrom,
    Clts,
    Lmsw,
}

/// The exit qualification of a VM exit due to a control-register access (§30.2.1).
pub struct CrAccess {
    /// Bits 3:0: the control register, 0 for CLTS and LMSW.
    pub cr: u64,
    pub kind: CrAccessKind,
    /// Bit 6: for LMSW, whether the source operand is in memory, at the address in the guest
    /// linear-address field; false otherwise.
    pub lmsw_memory: bool,
    /// Bits 11:8: for MOV CR, the general-purpose register, encoded as in `regs::Reg::Gpr`; 0
    /// otherwise.
    pub gpr: u8,
    /// Bits 31:16: for LMSW, the source operand; 0 otherwise.
    pub lmsw_source: u16,
}

/// Decodes the exit qualification of a VM exit due to a control-register access.
pub open spec fn cr_access(q: u64) -> CrAccess {
    let kind = bits(q, 5, 4);
    CrAccess {
        cr: bits(q, 3, 0),
        kind: if kind == 0 {
            CrAccessKind::MovTo
        } else if kind == 1 {
            CrAccessKind::MovFrom
        } else if kind == 2 {
            CrAccessKind::Clts
        } else {
            CrAccessKind::Lmsw
        },
        lmsw_memory: bit(q, 6),
        gpr: bits(q, 11, 8) as u8,
        lmsw_source: bits(q, 31, 16) as u16,
    }
}

/// The exit qualification of a VM exit due to MOV DR (§30.2.1).
pub struct DrAccess {
    /// Bits 2:0: the debug register.
    pub dr: u64,
    /// Bit 4: MOV from DR rather than MOV to DR.
    pub from: bool,
    /// Bits 11:8: the general-purpose register, encoded as in `regs::Reg::Gpr`.
    pub gpr: u8,
}

/// Decodes the exit qualification of a VM exit due to MOV DR.
pub open spec fn dr_access(q: u64) -> DrAccess {
    DrAccess { dr: bits(q, 2, 0), from: bit(q, 4), gpr: bits(q, 11, 8) as u8 }
}

/// The exit qualification of a VM exit due to an I/O instruction (§30.2.1).
pub struct IoAccess {
    /// Bits 2:0 plus 1: the access size in bytes, 1, 2, or 4.
    pub size: u64,
    /// Bit 3: IN or INS rather than OUT or OUTS.
    pub input: bool,
    /// Bit 4: INS or OUTS.
    pub string: bool,
    /// Bit 5: a REP prefix.
    pub rep: bool,
    /// Bit 6: the port is an immediate operand rather than DX.
    pub immediate: bool,
    /// Bits 31:16: the port.
    pub port: u16,
}

/// Decodes the exit qualification of a VM exit due to an I/O instruction.
pub open spec fn io_access(q: u64) -> IoAccess {
    IoAccess {
        size: (bits(q, 2, 0) + 1) as u64,
        input: bit(q, 3),
        string: bit(q, 4),
        rep: bit(q, 5),
        immediate: bit(q, 6),
        port: bits(q, 31, 16) as u16,
    }
}

/// The exit qualification of an EPT violation (§30.2.1), whose guest-physical address is in
/// the guest-physical-address field.
pub struct EptViolation {
    /// Bits 2:0: the access was a data read, a data write, or an instruction fetch. A
    /// read-modify-write sets `write`, and may or may not set `read`.
    pub read: bool,
    pub write: bool,
    pub fetch: bool,
    /// Bits 5:3: bits 0, 1, and 2 of the EPT entries that translated the guest-physical
    /// address, each ANDed across the entries: whether it was readable, writable, and
    /// executable.
    pub readable: bool,
    pub writable: bool,
    pub executable: bool,
    /// Bit 7: the guest linear-address field is valid. It isn't for an access that loads the
    /// PDPTEs during MOV to CR.
    pub linear_valid: bool,
    /// Bit 8, with `linear_valid`: the access was to the translation of the linear address,
    /// rather than to a paging-structure entry during a walk or an accessed or dirty update.
    pub linear_translation: bool,
    /// Bit 12: NMI unblocking due to IRET (§30.2.3).
    pub nmi_unblocking: bool,
}

/// Decodes the exit qualification of an EPT violation.
pub open spec fn ept_violation(q: u64) -> EptViolation {
    EptViolation {
        read: bit(q, 0),
        write: bit(q, 1),
        fetch: bit(q, 2),
        readable: bit(q, 3),
        writable: bit(q, 4),
        executable: bit(q, 5),
        linear_valid: bit(q, 7),
        linear_translation: bit(q, 7) && bit(q, 8),
        nmi_unblocking: bit(q, 12),
    }
}

/// An event in the VM-exit interruption-information field, which describes the event that
/// caused a VM exit (§27.9.2, §30.2.2), or in the IDT-vectoring-information field, which
/// describes the event whose delivery a VM exit interrupted (§27.9.3, §30.2.4).
pub struct EventInfo {
    /// Bit 31: the field is valid.
    pub valid: bool,
    /// Bits 7:0.
    pub vector: u8,
    /// Bits 10:8: 0 for an external interrupt, 2 for an NMI, 3 for a hardware exception, 4 for
    /// a software interrupt (in the IDT-vectoring information only), 5 for a privileged
    /// software exception (INT1), and 6 for a software exception (INT3 or INTO).
    pub kind: u64,
    /// Bit 11: the matching error-code field holds the event's error code.
    pub error_code_valid: bool,
    /// Bit 12, in the VM-exit interruption information only: NMI unblocking due to IRET
    /// (§30.2.3).
    pub nmi_unblocking: bool,
}

/// Decodes the VM-exit interruption-information or IDT-vectoring-information field.
pub open spec fn event_info(field: u32) -> EventInfo {
    let f = field as u64;
    EventInfo {
        valid: bit(f, 31),
        vector: bits(f, 7, 0) as u8,
        kind: bits(f, 10, 8),
        error_code_valid: bit(f, 11),
        nmi_unblocking: bit(f, 12),
    }
}

} // verus!
