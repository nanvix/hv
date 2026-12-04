// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn locate_finds_each_kind_of_place() {
    assert!(matches!(locate(name::CR0.0), Loc::Cr0));
    assert!(matches!(locate(name::CR4.0), Loc::Cr4));
    assert!(matches!(locate(name::R15.0), Loc::Block(Reg::Gpr(15))));
    assert!(matches!(locate(name::DR3.0), Loc::Block(Reg::Dr(3))));
    assert!(matches!(
        locate(name::SYSENTER_ESP.0),
        Loc::Block(Reg::SysenterEsp)
    ));
    assert!(matches!(locate(name::GS.0), Loc::Segment(Segment::Gs)));
    assert!(matches!(locate(name::GDTR.0), Loc::Table(true)));
    assert!(matches!(locate(name::IDTR.0), Loc::Table(false)));
    assert!(matches!(locate(name::INTERRUPT_STATE.0), Loc::Interrupt));
    assert!(matches!(locate(name::XSS.0), Loc::Msr(6)));
    assert!(matches!(locate(name::MTRR_PHYS_MASK0.0 + 7), Loc::Mtrr(16)));
    assert!(matches!(
        locate(name::MTRR_FIX64K_00000.0 + 10),
        Loc::Mtrr(27)
    ));
    assert!(matches!(locate(name::XMM0.0 + 15), Loc::Xmm(15)));
    assert!(matches!(locate(name::XFEM.0), Loc::Xcr0));
    assert!(matches!(locate(name::PENDING_EVENT0.0), Loc::Event));
}

#[test]
fn locate_puts_zero_only_registers_and_unknown_names_nowhere() {
    assert!(matches!(locate(name::TSC_DEADLINE.0), Loc::Zero));
    assert!(matches!(locate(name::PENDING_EVENT1.0), Loc::Zero));
    assert!(matches!(locate(name::S_CET.0), Loc::Zero));
    assert!(matches!(locate(0x9999), Loc::Zero));
}

#[test]
fn pending_values_are_the_tlfs_encodings() {
    let software = |vector, insn_len, exception| {
        pending_value(Some(Injection::Software {
            vector,
            insn_len,
            exception,
        }))
    };
    assert_eq!(pending_value(None), 0);
    assert_eq!(
        pending_value(Some(Injection::Interrupt { vector: 0x30 })),
        0x30_0001
    );
    assert_eq!(pending_value(Some(Injection::Nmi)), 0x2_0005);
    let fault = Injection::Exception {
        vector: 14,
        error_code: Some(2),
    };
    assert_eq!(pending_value(Some(fault)), 0x2_000e_0017);
    assert_eq!(software(3, 1, true), 0x3_002d);
    assert_eq!(software(1, 1, true), 0x1_002b);
    assert_eq!(software(0x80, 2, false), 0x80_0049);
}

#[test]
fn interrupt_values_are_the_tlfs_encodings() {
    assert_eq!(interrupt_value(false, false), 0);
    assert_eq!(interrupt_value(true, false), 1);
    assert_eq!(interrupt_value(false, true), 2);
    assert_eq!(interrupt_value(true, true), 3);
}
