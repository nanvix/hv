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
