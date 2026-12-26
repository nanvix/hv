// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::diag::EXIT_OTHER;
use hv_virt::exit::{CrOp, Exit};
use hv_virt::nested::Rights;

use super::{VMEXIT_INVALID, svm_reason};

#[test]
fn each_kind_counts_at_vmx_s_basic_reason_for_it() {
    // SDM Vol. 3D, Appendix C.
    let exception = Exit::Exception {
        vector: 14,
        error_code: Some(2),
        payload: 0x1000,
        software: false,
    };
    let rights = Rights {
        read: true,
        write: false,
        execute: false,
    };
    let cases = [
        (exception, 0),
        (Exit::Nmi, 0),
        (Exit::MachineCheck { entry: false }, 0),
        (Exit::ExternalInterrupt, 1),
        (Exit::TripleFault, 2),
        (Exit::Init, 3),
        (Exit::InterruptWindow, 7),
        (Exit::NmiWindow, 8),
        (Exit::Cpuid, 10),
        (Exit::Getsec, 11),
        (Exit::Hlt, 12),
        (Exit::Invd, 13),
        (Exit::Rdpmc, 15),
        (Exit::Hypercall, 18),
        (
            Exit::CrAccess {
                cr: 0,
                op: CrOp::Clts,
            },
            28,
        ),
        (
            Exit::PortIo {
                port: 0x3f8,
                size: 1,
                write: true,
                string: false,
                rep: false,
            },
            30,
        ),
        (
            Exit::Msr {
                msr: 0xc001_0010,
                write: false,
            },
            31,
        ),
        (
            Exit::Msr {
                msr: 0xc001_0010,
                write: true,
            },
            32,
        ),
        (Exit::Mwait, 36),
        (Exit::Monitor, 39),
        (Exit::Pause, 40),
        (Exit::MachineCheck { entry: true }, 41),
        (
            Exit::NestedFault {
                gpa: 0x1000,
                access: rights,
                linear: None,
                final_translation: true,
                reserved: false,
            },
            48,
        ),
        (Exit::NestedMisconfig { gpa: 0x1000 }, 49),
        (Exit::TimerExpired, 52),
        (Exit::Wbinvd, 54),
        (Exit::Xsetbv, 55),
    ];
    for (exit, reason) in cases {
        assert_eq!(svm_reason(exit), Some(reason), "{exit:?}");
    }
}

#[test]
fn kinds_that_vmx_has_no_reason_for_count_apart() {
    assert_eq!(svm_reason(Exit::VirtInstruction), Some(EXIT_OTHER));
    // VMEXIT_VMLOAD, an intercept that hv never sets, as the backend reports it.
    let vmload = Exit::Unsupported { reason: 0x84 };
    assert_eq!(svm_reason(vmload), Some(EXIT_OTHER));
    // A VMRUN that the consistency checks refused counts as VMX's failed entry, invalid guest
    // state.
    let invalid = Exit::Unsupported {
        reason: VMEXIT_INVALID,
    };
    assert_eq!(svm_reason(invalid), Some(33));
}

#[test]
fn an_entry_that_the_gate_held_back_counts_nowhere() {
    assert_eq!(svm_reason(Exit::Gated), None);
}
