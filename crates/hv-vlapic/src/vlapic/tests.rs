// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Destination, Vlapic};
use crate::local::{Pin, Signal};
use crate::registers::Effect;

#[test]
fn modes_choose_the_interface() {
    let mut v = Vlapic::power_up(5, true);
    assert_eq!(v.apic_base(), 0xfee0_0900);
    // xAPIC mode takes the page, not the MSRs.
    assert_eq!(v.rdmsr(0x802), None);
    assert_eq!(v.xapic_read(0x2), Some(5 << 24));
    assert_eq!(v.xapic_write(0x8, 0x20), Some(Effect::None));
    // x2APIC mode keeps the TPR and takes the MSRs, not the page.
    assert!(v.set_apic_base(0xfee0_0d00, 39));
    assert_eq!(v.rdmsr(0x802), Some(5));
    assert_eq!(v.rdmsr(0x808), Some(0x20));
    assert_eq!(v.wrmsr(0x808, 0x30), Some(Effect::None));
    assert_eq!(v.xapic_read(0x8), None);
    // Leaving x2APIC mode for xAPIC mode faults. Disabling the APIC resets every register but the
    // IDs, and only xAPIC mode follows the disabled state.
    assert!(!v.set_apic_base(0xfee0_0900, 39));
    assert!(v.set_apic_base(0xfee0_0100, 39));
    assert_eq!(v.rdmsr(0x802), None);
    assert!(!v.set_apic_base(0xfee0_0d00, 39));
    assert!(v.set_apic_base(0xfee0_0900, 39));
    assert_eq!(v.xapic_read(0x8), Some(0));
    assert_eq!(v.xapic_read(0x2), Some(5 << 24));
}

#[test]
fn reserved_bits_relocation_and_init() {
    let mut v = Vlapic::power_up(1, false);
    // Reserved bit 9, and an address bit at MAXPHYADDR.
    assert!(!v.set_apic_base(0xfee0_0a00, 39));
    assert!(!v.set_apic_base(1 << 39 | 0xfee0_0800, 39));
    // Moving the page keeps the registers; an INIT keeps the base and resets the rest.
    assert_eq!(v.xapic_write(0x8, 0x30), Some(Effect::None));
    assert!(v.set_apic_base(0xfed0_0800, 39));
    assert_eq!(v.xapic_read(0x8), Some(0x30));
    v.init();
    assert_eq!(v.xapic_read(0x8), Some(0));
    assert_eq!(v.apic_base(), 0xfed0_0800);
}

#[test]
fn the_initial_apic_id_sets_both_ids() {
    let mut v = Vlapic::power_up(1, false);
    v.set_id(0x1234);
    assert_eq!(v.id(), 0x1234);
    // xAPIC mode reads the xAPIC ID, the x2APIC ID's bits 7:0.
    assert_eq!(v.xapic_read(0x2), Some(0x34 << 24));
    // x2APIC mode reads the x2APIC ID, and derives the logical ID from it.
    assert!(v.set_apic_base(0xfee0_0c00, 39));
    assert_eq!(v.rdmsr(0x802), Some(0x1234));
    assert_eq!(v.rdmsr(0x80d), Some(0x0123_0010));
}

#[test]
fn vmm_destinations_use_each_receivers_mode_without_truncating() {
    use Destination::{Logical, Physical, Pin};
    let narrow = Vlapic::power_up(0x134, false);
    let mut wide = Vlapic::power_up(0x234, false);
    assert!(wide.set_apic_base(0xfee0_0c00, 39));
    let hits = |d| (narrow.is_destination(d), wide.is_destination(d));
    assert_eq!(hits(Physical(0x34)), (true, false));
    assert_eq!(hits(Physical(0x234)), (false, true));
    assert_eq!(hits(Physical(0xff)), (true, false));
    assert_eq!(hits(Physical(0xffff_ffff)), (false, true));
    assert_eq!(hits(Logical(0x23_0010)), (false, true));
    assert_eq!(hits(Logical(0x1_0023_0010)), (false, false));
    assert_eq!(hits(Pin(0x134)), (true, false));
    assert_eq!(hits(Pin(0x34)), (false, false));

    assert!(wide.set_apic_base(0xfee0_0000, 39));
    assert!(!wide.is_destination(Physical(0x234)));
    assert!(!wide.is_destination(Logical(0xffff_ffff)));
    assert!(wide.is_destination(Pin(0x234)));
}

#[test]
fn vmm_logical_xapic_matches_flat_cluster_and_broadcast() {
    let mut v = Vlapic::power_up(1, false);
    let hits = |v: &Vlapic, d| v.is_destination(Destination::Logical(d));
    assert!(hits(&v, 0xff)); // Broadcast includes an APIC with an empty LDR.
    assert_eq!(v.xapic_write(0xd, 0x4200_0000), Some(Effect::None));
    assert!(hits(&v, 0x02));
    assert_eq!(v.xapic_write(0xe, 0), Some(Effect::None));
    assert!(hits(&v, 0x42));
    assert!(!hits(&v, 0x12));
    assert!(!hits(&v, 0x41));
    assert_eq!(v.xapic_write(0xe, 0x1000_0000), Some(Effect::None));
    assert!(!hits(&v, 0x42));
    assert!(hits(&v, 0xff));
}

#[test]
fn tsc_deadline_timer() {
    let mut v = Vlapic::power_up(0, true);
    assert_eq!(v.xapic_write(0xf, 0x1ff), Some(Effect::None));
    // In one-shot mode, IA32_TSC_DEADLINE reads 0 and ignores writes.
    v.set_tsc_deadline(1000);
    assert_eq!(v.tsc_deadline(), 0);
    // In TSC-deadline mode with vector 40H, the timer arms, expires at its deadline, disarms, and
    // requests its vector.
    assert_eq!(v.xapic_write(0x32, 0x4_0040), Some(Effect::None));
    v.set_tsc_deadline(1000);
    assert_eq!((v.tsc_deadline(), v.armed_deadline()), (1000, Some(1000)));
    assert!(!v.expire(999));
    assert!(v.expire(1000));
    assert_eq!((v.tsc_deadline(), v.armed_deadline()), (0, None));
    assert_eq!(v.xapic_read(0x22), Some(1));
    // A change of timer mode disarms the timer.
    v.set_tsc_deadline(5);
    assert_eq!(v.xapic_write(0x32, 0x40), Some(Effect::None));
    assert_eq!(v.xapic_write(0x32, 0x4_0040), Some(Effect::None));
    assert_eq!(v.tsc_deadline(), 0);
    // A masked entry delivers nothing, and the timer still disarms.
    v.set_tsc_deadline(5);
    assert_eq!(v.xapic_write(0x32, 0x5_0041), Some(Effect::None));
    assert!(v.expire(10));
    assert_eq!(v.xapic_read(0x22), Some(1));
    assert_eq!(v.armed_deadline(), None);
    // The reserved mode (bits 18:17 = 11b) ignores a write, as one-shot mode does, and reads 0.
    assert_eq!(v.xapic_write(0x32, 0x6_0040), Some(Effect::None));
    v.set_tsc_deadline(1000);
    assert_eq!((v.tsc_deadline(), v.armed_deadline()), (0, None));
}

#[test]
fn disarming_clears_the_deadline_and_keeps_the_registers() {
    let mut v = Vlapic::power_up(0, true);
    assert_eq!(v.xapic_write(0xf, 0x1ff), Some(Effect::None));
    assert_eq!(v.xapic_write(0x32, 0x4_0040), Some(Effect::None));
    v.set_tsc_deadline(1000);
    v.disarm();
    assert_eq!((v.deadline(), v.armed_deadline()), (0, None));
    assert_eq!(v.xapic_read(0x32), Some(0x4_0040));
    assert_eq!(v.apic_base(), 0xfee0_0900);
}

#[test]
fn local_interrupts() {
    let mut v = Vlapic::power_up(0, true);
    assert_eq!(v.xapic_write(0xf, 0x1ff), Some(Effect::None));
    // LINT0 in ExtINT mode and LINT1 in NMI mode, and vector FEH for the error interrupt.
    assert_eq!(v.xapic_write(0x35, 0x700), Some(Effect::None));
    assert_eq!(v.xapic_write(0x36, 0x400), Some(Effect::None));
    assert_eq!(v.xapic_write(0x37, 0xfe), Some(Effect::None));
    assert_eq!(v.lint(Pin::Lint0), Some(Signal::ExtInt));
    assert_eq!(v.lint(Pin::Lint1), Some(Signal::Nmi));
    // A fixed LINT0 entry with an illegal vector raises the error interrupt.
    assert_eq!(v.xapic_write(0x35, 0x5), Some(Effect::None));
    assert_eq!(v.lint(Pin::Lint0), None);
    assert_eq!(v.xapic_read(0x27), Some(1 << 30));
    // With the APIC globally disabled, LINT0 is the INTR input and LINT1 the NMI input.
    assert!(v.set_apic_base(0xfee0_0100, 39));
    assert_eq!(v.lint(Pin::Lint0), Some(Signal::ExtInt));
    assert_eq!(v.lint(Pin::Lint1), Some(Signal::Nmi));
}

#[test]
fn a_fixed_lint1_overwrites_level_but_a_software_disabled_receipt_does_not() {
    let mut v = Vlapic::power_up(0, true);
    assert_eq!(v.xapic_write(0xf, 0x1ff), Some(Effect::None));
    v.assert_fixed(0x41, true);
    assert_eq!(v.xapic_read(0x1a), Some(2));
    assert_eq!(v.xapic_write(0x36, 0x8041), Some(Effect::None));
    assert_eq!(v.lint(Pin::Lint1), None);
    assert_eq!(v.xapic_read(0x22), Some(2));
    assert_eq!(v.xapic_read(0x1a), Some(0));

    assert_eq!(v.xapic_write(0xf, 0xff), Some(Effect::None));
    let before = v.state(false);
    v.assert_fixed(0x41, true);
    assert_eq!(v.state(false), before);
}

#[test]
fn the_pic_needs_lint0_in_ext_int_mode() {
    let mut v = Vlapic::power_up(0, true);
    // A software-disabled APIC masks LINT0, whatever its delivery mode.
    assert_eq!(v.xapic_write(0x35, 0x700), Some(Effect::None));
    assert!(!v.accepts_pic());
    assert_eq!(v.xapic_write(0xf, 0x1ff), Some(Effect::None));
    assert!(!v.accepts_pic());
    // Unmasked in ExtINT mode, LINT0 takes the PIC's interrupts; masked, or in another mode, not.
    assert_eq!(v.xapic_write(0x35, 0x700), Some(Effect::None));
    assert!(v.accepts_pic());
    for entry in [0x1_0700, 0x30, 0x400, 0x600] {
        assert_eq!(v.xapic_write(0x35, entry), Some(Effect::None));
        assert!(!v.accepts_pic());
    }
    // With the APIC globally disabled, LINT0 is the INTR input, so it takes them.
    assert!(v.set_apic_base(0xfee0_0100, 39));
    assert!(v.accepts_pic());
}

#[test]
fn ipi_errors_raise_the_error_interrupt() {
    let mut v = Vlapic::power_up(1, false);
    assert!(v.set_apic_base(0xfee0_0c00, 39));
    assert_eq!(v.wrmsr(0x80f, 0x1ff), Some(Effect::None));
    assert_eq!(v.wrmsr(0x837, 0xfe), Some(Effect::None));
    // Sending a fixed IPI with an illegal vector detects the first error, which raises the error
    // interrupt with vector FEH.
    v.send(0x5);
    assert_eq!(v.rdmsr(0x827), Some(1 << 30));
    // Receiving one detects another error, which raises none, whatever the vector now is.
    assert_eq!(v.wrmsr(0x837, 0xfd), Some(Effect::None));
    v.accept(0x5, true);
    assert_eq!(v.rdmsr(0x827), Some(1 << 30));
    // The ESR write rearms it, and a SELF IPI with an illegal vector raises it with vector FDH.
    assert_eq!(v.wrmsr(0x828, 0), Some(Effect::None));
    assert_eq!(v.rdmsr(0x828), Some(0x60));
    assert_eq!(v.wrmsr(0x83f, 0x5), Some(Effect::None));
    assert_eq!(v.rdmsr(0x827), Some(0b11 << 29));
}

#[test]
fn injection_cr8_and_vmm_interrupts() {
    let mut v = Vlapic::power_up(0, true);
    assert_eq!(v.xapic_write(0xf, 0x1ff), Some(Effect::None));
    // The VMM asserts a level-triggered and an edge-triggered interrupt; the higher one goes
    // first, and holds the lower one back while it's in service.
    v.assert_fixed(0x51, true);
    v.assert_fixed(0x40, false);
    assert_eq!(v.pending(), Some(0x51));
    v.dispatch(0x51);
    assert_eq!(v.pending(), None);
    // The EOI of the level-triggered vector is broadcast, and the lower one is next.
    assert_eq!(v.xapic_write(0xb, 0), Some(Effect::EoiBroadcast(0x51)));
    assert_eq!(v.pending(), Some(0x40));
    // CR8 is the TPR's class, which now masks 40H; CR8's reserved bits fault.
    assert!(v.set_cr8(4));
    assert_eq!((v.cr8(), v.xapic_read(0x8)), (4, Some(0x40)));
    assert_eq!(v.pending(), None);
    assert!(!v.set_cr8(0x10));
    assert_eq!(v.cr8(), 4);
    // An illegal vector raises the error interrupt, which is above the TPR's class.
    assert_eq!(v.xapic_write(0x37, 0xfe), Some(Effect::None));
    v.assert_fixed(0x5, false);
    assert_eq!(v.pending(), Some(0xfe));
}

#[test]
fn the_apic_state_reports_each_register_as_the_mode_reads_it() {
    let mut v = Vlapic::power_up(5, true);
    // After power-up, in xAPIC mode: the ID in bits 31:24, the version, the DFR all ones, the SVR
    // FFH, every LVT entry masked, and no CMCI entry, counts, or remote read.
    let s = v.state(false);
    assert_eq!(
        (s[0], s[1], s[3], s[4]),
        (5 << 24, 0x0005_0014, 0xffff_ffff, 0xff)
    );
    assert!(s[32..38].iter().all(|&entry| entry == 0x1_0000));
    assert!(s[38..].iter().all(|&word| word == 0));
    // A level-triggered 51H sets bit 17 of IRR and TMR word 2, and a pending NMI IRR bit 2.
    assert_eq!(v.xapic_write(0xf, 0x1ff), Some(Effect::None));
    v.assert_fixed(0x51, true);
    let s = v.state(true);
    assert_eq!((s[21], s[23], s[15]), (4, 1 << 17, 1 << 17));
    // x2APIC mode reads the x2APIC ID, the LDR that it derives, no DFR, and a 64-bit ICR.
    assert!(v.set_apic_base(0xfee0_0d00, 39));
    assert!(v.wrmsr(0x830, 0x7_0000_00fd).is_some());
    let s = v.state(false);
    assert_eq!((s[0], s[2], s[3], s[30], s[31]), (5, 0x20, 0, 7, 0xfd));
}

#[test]
fn a_saved_apic_state_restores_and_a_bad_one_changes_nothing() {
    let mut v = Vlapic::power_up(5, true);
    assert_eq!(v.xapic_write(0xf, 0x1ff), Some(Effect::None));
    assert_eq!(v.xapic_write(0x35, 0x700), Some(Effect::None));
    v.assert_fixed(0x51, true);
    let saved = v.state(true);
    // Another VP with the same ID takes the state, which a check alone leaves untaken, and then
    // reports it.
    let mut w = Vlapic::power_up(5, true);
    let fresh = w.state(true);
    assert!(w.takes_state(&saved));
    assert_eq!(w.state(true), fresh);
    assert_eq!(w.set_state(&saved), Some(true));
    assert_eq!(w.state(true), saved);
    // A wrong ID, a vector below 16, a reserved SVR bit, an unmasked entry while software
    // disabled, a CMCI entry, and a reserved ESR bit are refused, and change nothing.
    let mut bad = [saved; 6];
    bad[0][0] = 6 << 24;
    bad[1][5] = 1 << 3;
    bad[2][4] |= 1 << 12;
    bad[3][4] = 0xff;
    bad[4][38] = 0x1_0000;
    bad[5][29] = 1 << 8;
    for state in &bad {
        assert!(!w.takes_state(state));
        assert_eq!(w.set_state(state), None);
        assert_eq!(w.state(true), saved);
    }
    // A globally disabled APIC takes no IPI or VMM interrupt, so it keeps the INIT state, and takes
    // only that state.
    assert!(w.set_apic_base(0xfee0_0100, 39));
    let init = w.state(false);
    w.accept(0x5, false);
    w.assert_fixed(0x40, false);
    assert_eq!(w.state(false), init);
    assert!(w.takes_state(&init) && !w.takes_state(&saved));
    assert_eq!(w.set_state(&init), Some(false));
    assert_eq!(w.set_state(&saved), None);
}
