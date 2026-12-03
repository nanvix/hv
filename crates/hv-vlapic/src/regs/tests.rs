// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Lvt, Reg};

#[test]
fn offsets_and_msrs_name_registers() {
    assert_eq!(Reg::xapic(0x13), Some(Reg::Isr(3)));
    assert_eq!(Reg::xapic(0x33), Some(Reg::Lvt(Lvt::Thermal)));
    // The arbitration-priority register and the CMCI entry are reserved.
    assert_eq!(Reg::xapic(0x9), None);
    assert_eq!(Reg::xapic(0x2f), None);
    assert_eq!(Reg::x2apic(0x83f), Some(Reg::SelfIpi));
    // The DFR and ICR bits 63:32 have no MSR.
    assert_eq!(Reg::x2apic(0x80e), None);
    assert_eq!(Reg::x2apic(0x831), None);
    assert_eq!(Reg::x2apic(0x900), None);
}

#[test]
fn msr_accesses_fault() {
    assert_eq!(Reg::rdmsr(0x80d), Some(Reg::Ldr));
    assert_eq!(Reg::rdmsr(0x80b), None);
    assert_eq!(Reg::wrmsr(0x80b, 0), Some(Reg::Eoi));
    assert_eq!(Reg::wrmsr(0x80b, 1), None);
    // Read-only registers, and the LDR in x2APIC mode.
    assert_eq!(Reg::wrmsr(0x802, 0), None);
    assert_eq!(Reg::wrmsr(0x80d, 0), None);
    // Reserved bits, which include bits 63:32 of all but the ICR.
    assert_eq!(Reg::wrmsr(0x808, 0x100), None);
    assert_eq!(Reg::wrmsr(0x838, 1 << 32), None);
    assert_eq!(Reg::wrmsr(0x836, 0x1_a7ff), Some(Reg::Lvt(Lvt::Lint1)));
    assert_eq!(Reg::wrmsr(0x836, 0x2_0000), None);
    // The ICR ignores bit 12 and takes bits 63:32, but bit 13 is reserved.
    assert_eq!(Reg::wrmsr(0x830, 0x0000_0001_0000_10fe), Some(Reg::Icr));
    assert_eq!(Reg::wrmsr(0x830, 0x20fe), None);
    // SVR bit 12 is reserved without EOI-broadcast suppression.
    assert_eq!(Reg::wrmsr(0x80f, 0x11ff), None);
}
