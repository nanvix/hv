// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! NMIs from a child's VMM, which OpenVMM sends for its console's `nmi` command (#2805). The payload
//! asks for each one on its own console, on a line `payloads: console: nmi`, and the scenario's
//! driver types the command a second later (tests/scenarios/child-events/driver.sh). The payload
//! waits by then: in a loop, or halted, with nothing else that could wake it. The address that the
//! NMI interrupted shows that it found the payload waiting there. An NMI that never comes leaves
//! the payload waiting, which the driver's deadline reports.
//!
//! The last NMI comes while the payload is in its NMI handler, so it must wait for the handler's
//! IRET. The handler asks for it, and returns only once OpenVMM has sent it ([`button`]).

use core::arch::asm;
use core::ops::Range;
use core::sync::atomic::AtomicU32;

use crate::acpi::{self, Acpi};
use crate::console::println;
use crate::harness::Harness;
use crate::{apic, button, nmi, time, x86};

/// How long a second NMI for the same command gets to come, in microseconds.
const AGAIN_US: u64 = 100_000;

/// A way to wait for an NMI, given the CPU's count of them and its value before this one. It
/// returns the addresses at which the NMI interrupts the wait.
type Wait = fn(&AtomicU32, u32) -> Range<u64>;

pub fn run(h: &mut Harness) {
    // SAFETY: the RSDP leads to tables in RAM.
    let acpi = unsafe { Acpi::new(acpi::rsdp(h.boot().rsdp)) };
    let clock = acpi.and_then(|acpi| time::init(&acpi));
    // The 8259's interrupts could wake a halted VP too.
    let quiet = apic::mask_lint0().is_ok();
    h.check(
        "the child has a PM timer, and masks LINT0",
        clock.is_ok() && quiet,
    );
    let id = apic::id();
    let waits: [(&str, Wait); 3] = [
        ("while it runs", spin),
        ("halted with interrupts off", halt),
        ("halted with interrupts on", |count, before| {
            x86::sti();
            let at = halt(count, before);
            x86::cli();
            at
        }),
    ];
    for (how, wait) in waits {
        let before = nmi::taken(id);
        println!("payloads: console: nmi");
        let waited = wait(nmi::counter(id), before);
        let once = !time::wait_for(AGAIN_US, || nmi::taken(id) != before + 1);
        h.check(
            format_args!("the VMM's NMI reaches the VP {how}, once"),
            once && waited.contains(&nmi::interrupted(id)),
        );
    }
    let before = nmi::taken(id);
    nmi::ask(id);
    println!("payloads: console: nmi");
    spin(nmi::counter(id), before);
    let both = time::wait_for(AGAIN_US, || nmi::taken(id) == before + 2);
    let once = both && !time::wait_for(AGAIN_US, || nmi::taken(id) != before + 2);
    h.check(
        "the VMM's NMI to a VP in its NMI handler waits for the IRET, and comes once",
        button::nmi_sent() && once && nmi::nested(id) == 0,
    );
    println!("payloads: took {} NMIs", nmi::taken(id));
}

/// Loops until `count` isn't `before`. The loop makes no exit of its own, so only what the VMM sends
/// ends the VP's run early.
fn spin(count: &AtomicU32, before: u32) -> Range<u64> {
    let (start, end): (u64, u64);
    // SAFETY: the loop only reads the count.
    unsafe {
        asm!(
            "lea {start}, [rip + 2f]",
            "lea {end}, [rip + 3f]",
            "2:",
            "cmp [{count}], {before:e}",
            "je 2b",
            "3:",
            start = out(reg) start,
            end = out(reg) end,
            count = in(reg) count.as_ptr(),
            before = in(reg) before,
            options(readonly, nostack),
        );
    }
    start..end
}

/// Halts the VP once. An event that wakes it interrupts the address after the HLT.
fn halt(_: &AtomicU32, _: u32) -> Range<u64> {
    let after: u64;
    // SAFETY: `hlt` touches no memory; the IDT handles every event that can wake the VP.
    unsafe {
        asm!(
            "lea {after}, [rip + 2f]",
            "hlt",
            "2:",
            after = out(reg) after,
            options(nomem, nostack, preserves_flags),
        );
    }
    after..after + 1
}
