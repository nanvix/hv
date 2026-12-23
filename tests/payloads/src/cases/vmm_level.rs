// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! EOIs of a level-triggered interrupt from a child's VMM: OpenVMM's ACPI power button, which the
//! scenario's driver presses with its console's `shutdown --acpi` (#2805). The button holds its
//! line high until the payload releases it. OpenVMM's IOAPIC sends an interrupt for that line, and
//! another one only once the EOI of the last has reached it, or once the line's redirection entry
//! is written again. The payload leaves the entry alone, so each interrupt after a press's first
//! shows that the EOI before it got there. A Linux child can't show that: Linux masks and unmasks
//! the entry around each interrupt of an ACPI event, so it takes the next one even after an EOI
//! that was lost.
//!
//! In stage B, hv takes the child's EOI, from an MSR in x2APIC mode and from the APIC's page in
//! xAPIC mode, and passes it to OpenVMM (docs/architecture/vlapic.md). The case runs in both modes.

use crate::apic::{self, Mode};
use crate::harness::Harness;
use crate::{button, irq, time, x86};

/// The IOAPIC's index and data registers.
const IOREGSEL: *mut u32 = 0xfec0_0000 as *mut u32;
const IOWIN: *mut u32 = 0xfec0_0010 as *mut u32;
/// The index of the first redirection entry's low half, and an entry's level trigger mode and mask.
const REDIRECTION: u32 = 0x10;
const LEVEL: u32 = 1 << 15;
const MASKED: u32 = 1 << 16;
/// How many interrupts the first press brings: the case releases the button before the last EOI.
const TIMES: u32 = 3;
/// How long an interrupt gets to follow an EOI, or to come when it mustn't, in microseconds.
const SOON_US: u64 = 100_000;

pub fn run(h: &mut Harness) {
    presses(h, "x2APIC", Mode::X2apic);
    let left = apic::leave_x2apic().is_ok();
    h.check("the APIC goes from x2APIC mode to xAPIC mode", left);
    if left {
        presses(h, "xAPIC", Mode::Xapic);
    }
    h.check("the APIC is in x2APIC mode again", apic::init().is_ok());
}

/// Has the button pressed twice, and takes its interrupts, with the APIC in `mode`, called `name`.
fn presses(h: &mut Harness, name: &str, mode: Mode) {
    route(irq::LEVEL as u32 | LEVEL);
    button::ask_press();
    h.check(
        format_args!("in {name} mode, a press brings a level-triggered interrupt"),
        take(mode, button::PRESS_US, false),
    );
    h.check(
        format_args!("in {name} mode, only the EOI brings the next one, each time"),
        (2..=TIMES).all(|n| take(mode, SOON_US, n == TIMES)),
    );
    h.check(
        format_args!("in {name} mode, no other one comes once the button is released"),
        !came(SOON_US),
    );
    button::ask_press();
    h.check(
        format_args!("in {name} mode, another press brings one more"),
        take(mode, button::PRESS_US, true),
    );
    route(MASKED);
}

/// Takes the button's interrupt, which has `us` microseconds to come, and signals its EOI, after
/// releasing the button if `release`. Returns whether it came once, level-triggered, and with no
/// other one before the EOI.
fn take(mode: Mode, us: u64, release: bool) -> bool {
    let before = irq::levels();
    if !came(us) {
        return false;
    }
    // The interrupt is in service until the EOI, so another one would wait in the IRR. OpenVMM logs
    // a press on the console that the payload prints to, so this wait also keeps the log's line
    // apart from the payload's next one.
    let early = time::wait_for(SOON_US, || mode.pending(irq::LEVEL));
    let once = irq::levels() == before + 1 && !early;
    let level = mode.level(irq::LEVEL);
    if release {
        button::release();
    }
    mode.eoi();
    once && level
}

/// Whether the button's interrupt comes within `us` microseconds, with interrupts on. With them off,
/// the IRR needn't show it: in stage A, OpenVMM's hv backend has an interrupt in service as soon as
/// only RFLAGS.IF holds it back.
fn came(us: u64) -> bool {
    let before = irq::levels();
    x86::sti();
    let came = time::wait_for(us, || irq::levels() != before);
    x86::cli();
    came
}

/// Writes the redirection entry of the button's line, for VP 0's APIC: `low` is its low half.
fn route(low: u32) {
    let index = REDIRECTION + 2 * button::LINE;
    for (index, value) in [(index + 1, 0), (index, low)] {
        // SAFETY: the boot page tables map the IOAPIC's registers, and the entry sends only the
        // interrupt that the IDT handles, or none.
        unsafe {
            IOREGSEL.write_volatile(index);
            IOWIN.write_volatile(value);
        }
    }
}
