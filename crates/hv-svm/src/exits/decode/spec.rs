// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the exits that aren't intercepted instructions are to hv's interface (`decode`).

use hv_hwspec::svm::exit::{
    VMEXIT_CPUID, VMEXIT_CR0_READ, VMEXIT_CR0_SEL_WRITE, VMEXIT_CR0_WRITE, VMEXIT_CR4_READ,
    VMEXIT_CR4_WRITE, VMEXIT_CR8_READ, VMEXIT_CR8_WRITE, VMEXIT_EXCP0, VMEXIT_HLT, VMEXIT_ICEBP,
    VMEXIT_INIT, VMEXIT_INTR, VMEXIT_INVD, VMEXIT_INVLPGA, VMEXIT_INVLPGB, VMEXIT_IOIO,
    VMEXIT_IRET, VMEXIT_MSR, VMEXIT_NMI, VMEXIT_NPF, VMEXIT_RDPMC, VMEXIT_RDPRU, VMEXIT_SHUTDOWN,
    VMEXIT_SKINIT, VMEXIT_SMI, VMEXIT_VINTR, VMEXIT_VMLOAD, VMEXIT_VMMCALL, VMEXIT_VMRUN,
    VMEXIT_XSETBV, exception_exit, exception_reports_error_code,
};
use hv_virt::exit::Exit;
use hv_virt::nested::Rights;
use vstd::prelude::*;

use super::Decoded;
use crate::block::events::spec::window_exit;

verus! {

/// The conditions of a #DB whose handler would see DR6 `dr6`, active high in hv-virt's payload
/// (`reflect::DEBUG_CONDITIONS`): B0 to B3, BD, BS, and BT as DR6 holds them, and BLD and RTM,
/// which DR6 holds active low, inverted. An intercepted #DB has already updated DR6 (§15.12.2), so
/// hv-virt's `debug_status` of DR6 and these conditions is DR6 itself.
pub open spec fn debug_conditions(dr6: u64) -> u64 {
    (dr6 & 0xe00f) | (!dr6 & 0x1_0800)
}

/// The exit of exception `vector`, below 32, with EXITINFO1 `info1` and EXITINFO2 `info2`, for a
/// guest whose DR6 is `dr6` after the exit (§15.12):
/// - a machine check is the interface's, after an entry;
/// - #BP and #OF exit on INT3 and INTO themselves, which are instructions;
/// - #TS's exit leaves its error code undefined, and no block intercepts it;
/// - #DF's exit leaves its saved RIP undefined (§15.12.9, hv-hwspec's `exit::rip_defined`), so it's
///   unsupported, as the run path reports it once it puts back the state from before the entry;
/// - the others report their error codes in EXITINFO1 (`exception_reports_error_code`), #PF its
///   address in EXITINFO2, and #DB its conditions in DR6.
pub open spec fn exception(vector: u64, info1: u64, info2: u64, dr6: u64) -> Decoded {
    if vector == 18 {
        Decoded::Exit(Exit::MachineCheck { entry: false })
    } else if vector == 3 || vector == 4 {
        Decoded::Instruction
    } else if vector == 8 || vector == 10 {
        Decoded::Exit(Exit::Unsupported { reason: (VMEXIT_EXCP0 + vector) as u32 })
    } else {
        let error_code = if exception_reports_error_code(vector) {
            Some(info1 as u32)
        } else {
            None
        };
        let payload = if vector == 1 {
            debug_conditions(dr6)
        } else if vector == 14 {
            info2
        } else {
            0
        };
        Decoded::Exit(
            Exit::Exception { vector: vector as u8, error_code, payload, software: false },
        )
    }
}

/// The exit of a nested page fault with EXITINFO1 `info1` at guest-physical address `gpa`
/// (§15.25.7, hv-hwspec's `npt::npf_exit_info1`): a fault of a write (RW), an instruction fetch
/// (ID), or a read. NPF reports no guest-linear address. Bit 32 says that the fault hit the
/// access's final guest-physical address, and bit 33 that it hit a guest page table's, during the
/// guest's walk. RSV says that a reserved bit is set: in an entry of the nested tables, or in the
/// address itself, as AMD's processors report one that they refuse in a guest's page fault.
pub open spec fn nested_fault(info1: u64, gpa: u64) -> Decoded {
    let (write, execute) = (info1 & 2 != 0, info1 & 0x10 != 0);
    Decoded::Exit(
        Exit::NestedFault {
            gpa,
            access: Rights { read: !write && !execute, write, execute },
            linear: None,
            final_translation: info1 & 0x1_0000_0000 != 0,
            reserved: info1 & 8 != 0,
        },
    )
}

/// The SVM instructions, and RDPRU and INVLPGB, which hv hides from every guest: their intercepts
/// come before any check of theirs (Table 15-7), and hv injects #UD (`Exit::VirtInstruction`),
/// which needs no length. VMMCALL isn't one: it's the hypercall.
pub open spec fn hidden(code: u64) -> bool {
    ||| code == VMEXIT_INVLPGA || code == VMEXIT_VMRUN
    ||| VMEXIT_VMLOAD <= code <= VMEXIT_SKINIT
    ||| code == VMEXIT_RDPRU || code == VMEXIT_INVLPGB
}

/// The intercepted instructions that hv's blocks may set, whose bytes the run path fetches at the
/// guest's RIP to decode them (V8e): reads and writes of CR0, CR4, and CR8, with the selective CR0
/// write; RDPMC, CPUID, INVD, PAUSE, and HLT; IN and OUT; RDMSR and WRMSR; VMMCALL; and ICEBP,
/// WBINVD, MONITOR, MWAIT, and XSETBV.
pub open spec fn fetched(code: u64) -> bool {
    ||| code == VMEXIT_CR0_READ || code == VMEXIT_CR4_READ || code == VMEXIT_CR8_READ
    ||| code == VMEXIT_CR0_WRITE || code == VMEXIT_CR4_WRITE || code == VMEXIT_CR8_WRITE
    ||| code == VMEXIT_CR0_SEL_WRITE || code == VMEXIT_RDPMC || code == VMEXIT_CPUID
    ||| VMEXIT_INVD <= code <= VMEXIT_HLT
    ||| code == VMEXIT_IOIO || code == VMEXIT_MSR || code == VMEXIT_VMMCALL
    ||| VMEXIT_ICEBP <= code <= VMEXIT_XSETBV
}

/// What the run path does with SVM exit `code`, with EXITINFO1 `info1` and EXITINFO2 `info2`, for a
/// guest whose DR6 is `dr6` after the exit: the interface's exit of an exception (`exception`), a
/// physical interrupt, NMI, or INIT, a window that the events report (`events::window_exit`), a
/// shutdown, which is a triple fault, a nested page fault (`nested_fault`), or an instruction that
/// hv hides (`hidden`); the decoding of the other intercepted instructions (`fetched`); another
/// entry after an SMI, a child's; and otherwise an unsupported exit, of an intercept that hv never
/// sets or of VMEXIT_INVALID.
pub open spec fn decode(code: u64, info1: u64, info2: u64, dr6: u64) -> Decoded {
    if exception_exit(code) {
        exception((code - VMEXIT_EXCP0) as u64, info1, info2, dr6)
    } else if code == VMEXIT_INTR {
        Decoded::Exit(Exit::ExternalInterrupt)
    } else if code == VMEXIT_NMI {
        Decoded::Exit(Exit::Nmi)
    } else if code == VMEXIT_SMI {
        Decoded::Again
    } else if code == VMEXIT_INIT {
        Decoded::Exit(Exit::Init)
    } else if code == VMEXIT_VINTR || code == VMEXIT_IRET {
        match window_exit(code) {
            Some(e) => Decoded::Exit(e),
            None => Decoded::Exit(Exit::Unsupported { reason: code as u32 }),
        }
    } else if code == VMEXIT_SHUTDOWN {
        Decoded::Exit(Exit::TripleFault)
    } else if code == VMEXIT_NPF {
        nested_fault(info1, info2)
    } else if hidden(code) {
        Decoded::Exit(Exit::VirtInstruction)
    } else if fetched(code) {
        Decoded::Instruction
    } else {
        Decoded::Exit(Exit::Unsupported { reason: code as u32 })
    }
}

} // verus!
