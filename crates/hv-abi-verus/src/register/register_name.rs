// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`RegisterName`]'s associated constants.
use vstd::prelude::*;

use super::RegisterName;

verus! {

pub const INTERNAL_ACTIVITY_STATE: RegisterName = RegisterName(0x0000_0004);

pub const PENDING_INTERRUPTION: RegisterName = RegisterName(0x0001_0002);

pub const INTERRUPT_STATE: RegisterName = RegisterName(0x0001_0003);

pub const PENDING_EVENT0: RegisterName = RegisterName(0x0001_0004);

pub const PENDING_EVENT1: RegisterName = RegisterName(0x0001_0005);

pub const PENDING_DEBUG_EXCEPTION: RegisterName = RegisterName(0x0001_0007);

pub const RAX: RegisterName = RegisterName(0x0002_0000);

pub const RCX: RegisterName = RegisterName(0x0002_0001);

pub const RDX: RegisterName = RegisterName(0x0002_0002);

pub const RBX: RegisterName = RegisterName(0x0002_0003);

pub const RSP: RegisterName = RegisterName(0x0002_0004);

pub const RBP: RegisterName = RegisterName(0x0002_0005);

pub const RSI: RegisterName = RegisterName(0x0002_0006);

pub const RDI: RegisterName = RegisterName(0x0002_0007);

pub const R8: RegisterName = RegisterName(0x0002_0008);

pub const R9: RegisterName = RegisterName(0x0002_0009);

pub const R10: RegisterName = RegisterName(0x0002_000a);

pub const R11: RegisterName = RegisterName(0x0002_000b);

pub const R12: RegisterName = RegisterName(0x0002_000c);

pub const R13: RegisterName = RegisterName(0x0002_000d);

pub const R14: RegisterName = RegisterName(0x0002_000e);

pub const R15: RegisterName = RegisterName(0x0002_000f);

pub const RIP: RegisterName = RegisterName(0x0002_0010);

pub const RFLAGS: RegisterName = RegisterName(0x0002_0011);

pub const XMM0: RegisterName = RegisterName(0x0003_0000);

pub const CR0: RegisterName = RegisterName(0x0004_0000);

pub const CR2: RegisterName = RegisterName(0x0004_0001);

pub const CR3: RegisterName = RegisterName(0x0004_0002);

pub const CR4: RegisterName = RegisterName(0x0004_0003);

pub const CR8: RegisterName = RegisterName(0x0004_0004);

pub const XFEM: RegisterName = RegisterName(0x0004_0005);

pub const DR0: RegisterName = RegisterName(0x0005_0000);

pub const DR1: RegisterName = RegisterName(0x0005_0001);

pub const DR2: RegisterName = RegisterName(0x0005_0002);

pub const DR3: RegisterName = RegisterName(0x0005_0003);

pub const DR6: RegisterName = RegisterName(0x0005_0004);

pub const DR7: RegisterName = RegisterName(0x0005_0005);

pub const ES: RegisterName = RegisterName(0x0006_0000);

pub const CS: RegisterName = RegisterName(0x0006_0001);

pub const SS: RegisterName = RegisterName(0x0006_0002);

pub const DS: RegisterName = RegisterName(0x0006_0003);

pub const FS: RegisterName = RegisterName(0x0006_0004);

pub const GS: RegisterName = RegisterName(0x0006_0005);

pub const LDTR: RegisterName = RegisterName(0x0006_0006);

pub const TR: RegisterName = RegisterName(0x0006_0007);

pub const IDTR: RegisterName = RegisterName(0x0007_0000);

pub const GDTR: RegisterName = RegisterName(0x0007_0001);

pub const TSC: RegisterName = RegisterName(0x0008_0000);

pub const EFER: RegisterName = RegisterName(0x0008_0001);

pub const KERNEL_GS_BASE: RegisterName = RegisterName(0x0008_0002);

pub const APIC_BASE: RegisterName = RegisterName(0x0008_0003);

pub const PAT: RegisterName = RegisterName(0x0008_0004);

pub const SYSENTER_CS: RegisterName = RegisterName(0x0008_0005);

pub const SYSENTER_EIP: RegisterName = RegisterName(0x0008_0006);

pub const SYSENTER_ESP: RegisterName = RegisterName(0x0008_0007);

pub const STAR: RegisterName = RegisterName(0x0008_0008);

pub const LSTAR: RegisterName = RegisterName(0x0008_0009);

pub const CSTAR: RegisterName = RegisterName(0x0008_000a);

pub const SFMASK: RegisterName = RegisterName(0x0008_000b);

pub const INITIAL_APIC_ID: RegisterName = RegisterName(0x0008_000c);

pub const MTRR_DEF_TYPE: RegisterName = RegisterName(0x0008_000e);

pub const MTRR_PHYS_BASE0: RegisterName = RegisterName(0x0008_0010);

pub const MTRR_PHYS_MASK0: RegisterName = RegisterName(0x0008_0040);

pub const MTRR_FIX64K_00000: RegisterName = RegisterName(0x0008_0070);

pub const TSC_AUX: RegisterName = RegisterName(0x0008_007b);

pub const XSS: RegisterName = RegisterName(0x0008_008b);

pub const S_CET: RegisterName = RegisterName(0x0008_008d);

pub const SSP: RegisterName = RegisterName(0x0008_008e);

pub const INTERRUPT_SSP_TABLE_ADDR: RegisterName = RegisterName(0x0008_0093);

pub const TSC_DEADLINE: RegisterName = RegisterName(0x0008_0095);

pub const HYPERCALL: RegisterName = RegisterName(0x0009_0001);

pub const GUEST_OS_ID: RegisterName = RegisterName(0x0009_0002);

pub const REFERENCE_TSC: RegisterName = RegisterName(0x0009_0017);

pub const PENDING_INTERRUPTION_ORIGIN: RegisterName = RegisterName(0x8001_0002);

pub const HELD_EVENTS0: RegisterName = RegisterName(0x8001_0004);

pub const HELD_EVENTS1: RegisterName = RegisterName(0x8001_0005);

pub const LATCHED_INIT_SIPI: RegisterName = RegisterName(0x8001_0006);

} // verus!

const _: () = {
    assert!(INTERNAL_ACTIVITY_STATE.0 == RegisterName::INTERNAL_ACTIVITY_STATE.0);
    assert!(PENDING_INTERRUPTION.0 == RegisterName::PENDING_INTERRUPTION.0);
    assert!(INTERRUPT_STATE.0 == RegisterName::INTERRUPT_STATE.0);
    assert!(PENDING_EVENT0.0 == RegisterName::PENDING_EVENT0.0);
    assert!(PENDING_EVENT1.0 == RegisterName::PENDING_EVENT1.0);
    assert!(PENDING_DEBUG_EXCEPTION.0 == RegisterName::PENDING_DEBUG_EXCEPTION.0);
    assert!(RAX.0 == RegisterName::RAX.0);
    assert!(RCX.0 == RegisterName::RCX.0);
    assert!(RDX.0 == RegisterName::RDX.0);
    assert!(RBX.0 == RegisterName::RBX.0);
    assert!(RSP.0 == RegisterName::RSP.0);
    assert!(RBP.0 == RegisterName::RBP.0);
    assert!(RSI.0 == RegisterName::RSI.0);
    assert!(RDI.0 == RegisterName::RDI.0);
    assert!(R8.0 == RegisterName::R8.0);
    assert!(R9.0 == RegisterName::R9.0);
    assert!(R10.0 == RegisterName::R10.0);
    assert!(R11.0 == RegisterName::R11.0);
    assert!(R12.0 == RegisterName::R12.0);
    assert!(R13.0 == RegisterName::R13.0);
    assert!(R14.0 == RegisterName::R14.0);
    assert!(R15.0 == RegisterName::R15.0);
    assert!(RIP.0 == RegisterName::RIP.0);
    assert!(RFLAGS.0 == RegisterName::RFLAGS.0);
    assert!(XMM0.0 == RegisterName::XMM0.0);
    assert!(CR0.0 == RegisterName::CR0.0);
    assert!(CR2.0 == RegisterName::CR2.0);
    assert!(CR3.0 == RegisterName::CR3.0);
    assert!(CR4.0 == RegisterName::CR4.0);
    assert!(CR8.0 == RegisterName::CR8.0);
    assert!(XFEM.0 == RegisterName::XFEM.0);
    assert!(DR0.0 == RegisterName::DR0.0);
    assert!(DR1.0 == RegisterName::DR1.0);
    assert!(DR2.0 == RegisterName::DR2.0);
    assert!(DR3.0 == RegisterName::DR3.0);
    assert!(DR6.0 == RegisterName::DR6.0);
    assert!(DR7.0 == RegisterName::DR7.0);
    assert!(ES.0 == RegisterName::ES.0);
    assert!(CS.0 == RegisterName::CS.0);
    assert!(SS.0 == RegisterName::SS.0);
    assert!(DS.0 == RegisterName::DS.0);
    assert!(FS.0 == RegisterName::FS.0);
    assert!(GS.0 == RegisterName::GS.0);
    assert!(LDTR.0 == RegisterName::LDTR.0);
    assert!(TR.0 == RegisterName::TR.0);
    assert!(IDTR.0 == RegisterName::IDTR.0);
    assert!(GDTR.0 == RegisterName::GDTR.0);
    assert!(TSC.0 == RegisterName::TSC.0);
    assert!(EFER.0 == RegisterName::EFER.0);
    assert!(KERNEL_GS_BASE.0 == RegisterName::KERNEL_GS_BASE.0);
    assert!(APIC_BASE.0 == RegisterName::APIC_BASE.0);
    assert!(PAT.0 == RegisterName::PAT.0);
    assert!(SYSENTER_CS.0 == RegisterName::SYSENTER_CS.0);
    assert!(SYSENTER_EIP.0 == RegisterName::SYSENTER_EIP.0);
    assert!(SYSENTER_ESP.0 == RegisterName::SYSENTER_ESP.0);
    assert!(STAR.0 == RegisterName::STAR.0);
    assert!(LSTAR.0 == RegisterName::LSTAR.0);
    assert!(CSTAR.0 == RegisterName::CSTAR.0);
    assert!(SFMASK.0 == RegisterName::SFMASK.0);
    assert!(INITIAL_APIC_ID.0 == RegisterName::INITIAL_APIC_ID.0);
    assert!(MTRR_DEF_TYPE.0 == RegisterName::MTRR_DEF_TYPE.0);
    assert!(MTRR_PHYS_BASE0.0 == RegisterName::MTRR_PHYS_BASE0.0);
    assert!(MTRR_PHYS_MASK0.0 == RegisterName::MTRR_PHYS_MASK0.0);
    assert!(MTRR_FIX64K_00000.0 == RegisterName::MTRR_FIX64K_00000.0);
    assert!(TSC_AUX.0 == RegisterName::TSC_AUX.0);
    assert!(XSS.0 == RegisterName::XSS.0);
    assert!(S_CET.0 == RegisterName::S_CET.0);
    assert!(SSP.0 == RegisterName::SSP.0);
    assert!(INTERRUPT_SSP_TABLE_ADDR.0 == RegisterName::INTERRUPT_SSP_TABLE_ADDR.0);
    assert!(TSC_DEADLINE.0 == RegisterName::TSC_DEADLINE.0);
    assert!(HYPERCALL.0 == RegisterName::HYPERCALL.0);
    assert!(GUEST_OS_ID.0 == RegisterName::GUEST_OS_ID.0);
    assert!(REFERENCE_TSC.0 == RegisterName::REFERENCE_TSC.0);
    assert!(PENDING_INTERRUPTION_ORIGIN.0 == RegisterName::PENDING_INTERRUPTION_ORIGIN.0);
    assert!(HELD_EVENTS0.0 == RegisterName::HELD_EVENTS0.0);
    assert!(HELD_EVENTS1.0 == RegisterName::HELD_EVENTS1.0);
    assert!(LATCHED_INIT_SIPI.0 == RegisterName::LATCHED_INIT_SIPI.0);
};
