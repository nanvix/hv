// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Effect, Registers, logical_id};
use crate::regs::{Lvt, Reg, VERSION};

#[test]
fn power_up_reads() {
    let r = Registers::power_up(0x123);
    assert_eq!(r.read(Reg::Id, true), 0x123);
    assert_eq!(r.read(Reg::Id, false), 0x23 << 24);
    assert_eq!(r.read(Reg::Version, false), VERSION as u64);
    assert_eq!(r.read(Reg::Ldr, false), 0);
    assert_eq!(r.read(Reg::Dfr, false), 0xffff_ffff);
    assert_eq!(r.read(Reg::Svr, true), 0xff);
    assert_eq!(r.read(Reg::Ppr, true), 0);
    assert_eq!(r.read(Reg::Irr(7), true), 0);
    assert_eq!(r.read(Reg::Lvt(Lvt::Lint0), true), 0x1_0000);
    assert_eq!(r.read(Reg::Icr, false), 0);
}

#[test]
fn logical_ids_hold_cluster_and_bit() {
    assert_eq!(logical_id(0), 1);
    assert_eq!(logical_id(0x123), 0x0012_0008);
    assert_eq!(logical_id(0xf_ffff), 0xffff_8000);
}

#[test]
fn x2apic_writes() {
    let mut r = Registers::power_up(1);
    assert_eq!(r.write(Reg::Svr, true, 0x1ff), Effect::None);
    assert_eq!(r.write(Reg::Tpr, true, 0x45), Effect::None);
    assert_eq!(r.read(Reg::Tpr, true), 0x45);
    // A SELF IPI requests its vector; an illegal one records both errors, which an ESR write
    // latches.
    assert_eq!(r.write(Reg::SelfIpi, true, 0x40), Effect::None);
    assert_eq!(r.read(Reg::Irr(2), true), 1);
    assert_eq!(r.write(Reg::SelfIpi, true, 0x5), Effect::None);
    assert_eq!(r.write(Reg::Esr, true, 0), Effect::None);
    assert_eq!(r.read(Reg::Esr, true), 0x60);
    // An ICR write sends its IPI; the DCR goes to the timer.
    assert_eq!(
        r.write(Reg::Icr, true, 0x2_0000_10fe),
        Effect::Ipi(0x2_0000_10fe)
    );
    assert_eq!(r.read(Reg::Icr, true), 0x2_0000_10fe);
    assert_eq!(r.write(Reg::Dcr, true, 0xb), Effect::Timer(Reg::Dcr, 0xb));
}

#[test]
fn xapic_writes() {
    let mut r = Registers::power_up(3);
    let lint0 = Reg::Lvt(Lvt::Lint0);
    // While software-disabled, LVT writes keep the mask; disabling masks every entry again.
    assert_eq!(r.write(lint0, false, 0x700), Effect::None);
    assert_eq!(r.read(lint0, false), 0x1_0700);
    assert_eq!(r.write(Reg::Svr, false, 0x1ff), Effect::None);
    assert_eq!(r.write(lint0, false, 0x700), Effect::None);
    assert_eq!(r.read(lint0, false), 0x700);
    assert_eq!(r.write(Reg::Svr, false, 0xff), Effect::None);
    assert_eq!(r.read(lint0, false), 0x1_0700);
    // The ICR's high half, then its low half, which sends the IPI.
    assert_eq!(r.write(Reg::IcrHigh, false, 0x0300_0000), Effect::None);
    assert_eq!(
        r.write(Reg::Icr, false, 0x10fe),
        Effect::Ipi(0x0300_0000_0000_00fe)
    );
    assert_eq!(r.read(Reg::Icr, false), 0xfe);
    // ID writes are ignored, and the LDR and DFR keep their writable bits.
    assert_eq!(r.write(Reg::Id, false, 0x0700_0000), Effect::None);
    assert_eq!(r.read(Reg::Id, false), 0x0300_0000);
    assert_eq!(r.write(Reg::Ldr, false, 0x01ff_ffff), Effect::None);
    assert_eq!(r.read(Reg::Ldr, false), 0x0100_0000);
    assert_eq!(r.write(Reg::Dfr, false, 0x0fff_ffff), Effect::None);
    assert_eq!(r.read(Reg::Dfr, false), 0x0fff_ffff);
}

#[test]
fn msr_accesses() {
    let mut r = Registers::power_up(1);
    assert_eq!(r.wrmsr(0x80f, 0x1ff), Some(Effect::None));
    assert_eq!(r.wrmsr(0x808, 0x45), Some(Effect::None));
    // A fault changes nothing.
    assert_eq!(r.wrmsr(0x808, 0x100), None);
    assert_eq!(r.rdmsr(0x808), Some(0x45));
    assert_eq!(r.rdmsr(0x80b), None);
    // The ICR reads back all 64 bits, and the LDR the logical ID: cluster 0, bit 1.
    assert_eq!(
        r.wrmsr(0x830, 0x2_0000_10fe),
        Some(Effect::Ipi(0x2_0000_10fe))
    );
    assert_eq!(r.rdmsr(0x830), Some(0x2_0000_10fe));
    assert_eq!(r.rdmsr(0x80d), Some(2));
}

#[test]
fn xapic_page_accesses() {
    let mut r = Registers::power_up(3);
    assert_eq!(r.xapic_write(0x31, 0x0300_0000), Effect::None);
    assert_eq!(
        r.xapic_write(0x30, 0x10fe),
        Effect::Ipi(0x0300_0000_0000_00fe)
    );
    assert_eq!(r.xapic_read(0x30), 0xfe);
    assert_eq!(r.xapic_read(0x31), 0x0300_0000);
    // Reserved offsets ignore writes and read 0, and so does the write-only EOI register.
    assert_eq!(r.xapic_write(0x9, 0xffff_ffff), Effect::None);
    assert_eq!(r.xapic_read(0x9), 0);
    assert_eq!(r.xapic_read(0xb), 0);
}

#[test]
fn sends_and_accepts_ipis() {
    let mut r = Registers::power_up(2);
    assert_eq!(r.write(Reg::Svr, true, 0x1ff), Effect::None);
    let d = r.dest();
    assert!(d.enabled && d.x2apic_id == 2 && d.xapic_id == 2);
    // Sending a fixed IPI with vector 5 records a send-illegal-vector error; an NMI's vector
    // doesn't count.
    r.send(0x405, true);
    r.send(0x5, true);
    assert_eq!(r.write(Reg::Esr, true, 0), Effect::None);
    assert_eq!(r.read(Reg::Esr, true), 0x20);
    // A receiver takes a fixed IPI, even a level-triggered one, as edge-triggered; an NMI leaves
    // its registers alone.
    r.accept(0xc041, true);
    r.accept(0x442, true);
    assert_eq!(r.read(Reg::Irr(2), true), 0b10);
    assert_eq!(r.read(Reg::Tmr(2), true), 0);
}

#[test]
fn x2apic_switch_and_init() {
    let mut r = Registers::power_up(0x21);
    assert_eq!(r.write(Reg::Svr, false, 0x1ff), Effect::None);
    assert_eq!(r.write(Reg::Ldr, false, 0x0100_0000), Effect::None);
    assert_eq!(r.write(Reg::IcrHigh, false, 0x0200_0000), Effect::None);
    // The switch to x2APIC mode resets the LDR and ICR bits 63:32, and keeps the SVR.
    r.to_x2apic();
    assert_eq!(r.read(Reg::Ldr, false), 0);
    assert_eq!(r.read(Reg::IcrHigh, false), 0);
    assert_eq!(r.read(Reg::Svr, true), 0x1ff);
    // An INIT keeps the IDs and resets every other register.
    r.init();
    assert_eq!(r.read(Reg::Svr, true), 0xff);
    assert_eq!(r.read(Reg::Id, true), 0x21);
    assert_eq!(r.read(Reg::Id, false), 0x21 << 24);
}
