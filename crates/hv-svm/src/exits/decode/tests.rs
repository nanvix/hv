// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_hwspec::svm::exit::{
    VMEXIT_CPUID, VMEXIT_EXCP0, VMEXIT_INIT, VMEXIT_INTR, VMEXIT_INVALID, VMEXIT_IOIO, VMEXIT_MSR,
    VMEXIT_NMI, VMEXIT_NPF, VMEXIT_SHUTDOWN, VMEXIT_SMI,
};
use hv_virt::exit::Exit;
use hv_virt::nested::Rights;
use hv_virt::reflect::debug_status;

use super::{Decoded, debug_conditions, decode};

/// The exit of exception `vector` with EXITINFO1 `info1`, EXITINFO2 `info2`, and DR6 `dr6`.
fn exception(vector: u64, info1: u64, info2: u64, dr6: u64) -> Decoded {
    decode(VMEXIT_EXCP0 + vector, info1, info2, dr6)
}

/// Exception `vector`'s interface exit, which no software instruction raised.
fn hardware(vector: u8, error_code: Option<u32>, payload: u64) -> Decoded {
    Decoded::Exit(Exit::Exception {
        vector,
        error_code,
        payload,
        software: false,
    })
}

#[test]
fn signals_and_shutdown_are_the_interfaces_exits() {
    let plain = |code| decode(code, 0, 0, 0);
    assert_eq!(plain(VMEXIT_INTR), Decoded::Exit(Exit::ExternalInterrupt));
    assert_eq!(plain(VMEXIT_NMI), Decoded::Exit(Exit::Nmi));
    assert_eq!(plain(VMEXIT_INIT), Decoded::Exit(Exit::Init));
    assert_eq!(plain(VMEXIT_SHUTDOWN), Decoded::Exit(Exit::TripleFault));
    // SMM took the SMI in hv's context, so the guest enters again.
    assert_eq!(plain(VMEXIT_SMI), Decoded::Again);
    assert_eq!(
        plain(VMEXIT_INVALID),
        Decoded::Exit(Exit::Unsupported { reason: u32::MAX })
    );
}

#[test]
fn exceptions_report_their_error_codes_and_payloads() {
    // #GP's and #PF's error codes are in EXITINFO1, and #PF's address in EXITINFO2.
    assert_eq!(exception(13, 0x18, 7, 0), hardware(13, Some(0x18), 0));
    assert_eq!(
        exception(14, 0x1_0000_0002, 0xdead_b000, 0),
        hardware(14, Some(2), 0xdead_b000)
    );
    // #UD pushes nothing.
    assert_eq!(exception(6, 5, 0, 0), hardware(6, None, 0));
    // A machine check is the interface's; INT3's and INTO's exits are instructions; #DF's exit
    // leaves its saved RIP undefined, and #TS's its error code, so both are unsupported.
    assert_eq!(
        exception(18, 0, 0, 0),
        Decoded::Exit(Exit::MachineCheck { entry: false })
    );
    assert_eq!(exception(3, 0, 0, 0), Decoded::Instruction);
    assert_eq!(exception(4, 0, 0, 0), Decoded::Instruction);
    assert_eq!(
        exception(8, 5, 0, 0),
        Decoded::Exit(Exit::Unsupported { reason: 0x48 })
    );
    assert_eq!(
        exception(10, 0, 0, 0),
        Decoded::Exit(Exit::Unsupported { reason: 0x4a })
    );
}

#[test]
fn a_debug_exception_reports_the_conditions_that_dr6_already_holds() {
    // B0 and BS; BD; and a bus lock, which DR6 reports active low.
    for (dr6, conditions) in [
        (0xffff_4ff1, 0x4001),
        (0xffff_2ff0, 0x2000),
        (0xffff_07f0, 0x800),
    ] {
        assert_eq!(debug_conditions(dr6), conditions, "{dr6:#x}");
        assert_eq!(exception(1, 0, 0, dr6), hardware(1, None, conditions));
        // hv-virt's reflection writes DR6 from the conditions, which leaves it as it is.
        assert_eq!(debug_status(dr6, conditions), dr6, "{dr6:#x}");
    }
}

#[test]
fn a_nested_page_fault_reports_its_access() {
    let fault = |info1| decode(VMEXIT_NPF, info1, 0x12_3000, 0);
    let exit = |read, write, execute, final_translation, reserved| {
        Decoded::Exit(Exit::NestedFault {
            gpa: 0x12_3000,
            access: Rights {
                read,
                write,
                execute,
            },
            linear: None,
            final_translation,
            reserved,
        })
    };
    let access = |read, write, execute, last| exit(read, write, execute, last, false);
    // A read of a page that isn't present, a write, and an instruction fetch, each of a final
    // guest-physical address (bit 32).
    assert_eq!(fault(0x1_0000_0004), access(true, false, false, true));
    assert_eq!(fault(0x1_0000_0007), access(false, true, false, true));
    assert_eq!(fault(0x1_0000_0015), access(false, false, true, true));
    // A guest page-table entry's read and its accessed-bit write, during the guest's walk (bit 33).
    assert_eq!(fault(0x2_0000_0004), access(true, false, false, false));
    assert_eq!(fault(0x2_0000_0007), access(false, true, false, false));
    // With RSV, the fault keeps its access: a table or the address may set the bit.
    assert_eq!(fault(0x2_0000_000d), exit(true, false, false, false, true));
    assert_eq!(fault(0x1_0000_000f), exit(false, true, false, true, true));
}

#[test]
fn intercepted_instructions_need_their_bytes() {
    // MOV from CR0, MOV to CR4, CPUID, OUT, WRMSR, VMMCALL, and XSETBV.
    for code in [
        0x00,
        0x14,
        VMEXIT_CPUID,
        VMEXIT_IOIO,
        VMEXIT_MSR,
        0x81,
        0x8d,
    ] {
        assert_eq!(decode(code, 0, 0, 0), Decoded::Instruction, "{code:#x}");
    }
}

#[test]
fn hidden_instructions_get_ud_and_others_are_unsupported() {
    // VMRUN, RDPRU, and INVLPGB need no length for their #UD.
    for code in [0x80, 0x8e, 0xa0] {
        assert_eq!(
            decode(code, 0, 0, 0),
            Decoded::Exit(Exit::VirtInstruction),
            "{code:#x}"
        );
    }
    // RDTSC, a DR access, and a code that no intercept raises: hv sets none of them.
    for code in [0x6e, 0x21, 0x90] {
        assert_eq!(
            decode(code, 0, 0, 0),
            Decoded::Exit(Exit::Unsupported {
                reason: code as u32
            }),
            "{code:#x}"
        );
    }
}
