// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Fixed IPIs, which hv delivers between the root's CPUs through its x2APIC ICR intercept
//! (docs/PLAN.md section 4.3, `root-sipi`). With each destination mode and shorthand, each CPU
//! that the IPI targets takes it once, and the others don't. The APs that the sipi case parked
//! halt with interrupts on, and the BSP turns them on as it waits.

use core::fmt::Display;

use crate::acpi::{self, Acpi, Cpus};
use crate::harness::Harness;
use crate::{apic, irq, smp, time, x86};

/// How long the APs may take to halt with interrupts on, and the IPIs to arrive, in microseconds.
const READY_US: u64 = 1_000_000;
/// How long the payload waits for IPIs that shouldn't arrive, in microseconds.
const QUIET_US: u64 = 10_000;
/// The 8259s' interrupt-mask registers.
const PIC_MASKS: [u16; 2] = [0x21, 0xa1];

pub fn run(h: &mut Harness) {
    // SAFETY: the RSDP leads to tables in RAM.
    let Ok(acpi) = (unsafe { Acpi::new(acpi::rsdp(h.boot().rsdp)) }) else {
        h.skip("fixed IPIs", "the ACPI tables are invalid");
        return;
    };
    let (Some(madt), Ok(())) = (acpi.find(b"APIC"), time::init(&acpi)) else {
        h.skip("fixed IPIs", "there's no MADT, or no PM timer");
        return;
    };
    let bsp = apic::id();
    let mut cpus = [bsp; smp::APS + 1];
    let mut len = 1;
    let madt = Cpus::new(madt);
    if madt.ids().iter().any(|&id| id >= irq::IDS) {
        h.skip(
            "fixed IPIs",
            "a CPU's x2APIC ID is past the interrupt counters' 256",
        );
        return;
    }
    let aps = madt.ids().iter().filter(|&&id| id != bsp).take(smp::APS);
    for (index, &id) in aps.enumerate() {
        if smp::reached(index, smp::DONE, 0) {
            let listens = smp::listen(index, id, READY_US);
            h.check(format_args!("cpu {id} halts with interrupts on"), listens);
            if listens {
                cpus[len] = id;
                len += 1;
            }
        }
    }
    let cpus = &cpus[..len];
    if len == 1 {
        h.skip("fixed IPIs", "no AP listens");
        return;
    }
    // The BSP takes its IPIs with interrupts on, with the firmware's legacy interrupts kept away.
    for port in PIC_MASKS {
        // SAFETY: masking the 8259's inputs only keeps their interrupts away.
        unsafe { x86::outb(port, 0xff) };
    }
    h.check("the BSP masks LINT0", apic::mask_lint0().is_ok());
    for &id in &cpus[1..] {
        let what = format_args!("a physical IPI reaches cpu {id} only");
        deliver(h, what, cpus, id, 0, |cpu| cpu == id);
        let what = format_args!("a logical IPI reaches cpu {id} only");
        deliver(h, what, cpus, apic::logical(id), apic::LOGICAL, |cpu| {
            cpu == id
        });
    }
    deliver(
        h,
        "a self IPI reaches the BSP only",
        cpus,
        0,
        apic::SELF,
        |cpu| cpu == bsp,
    );
    let what = "an IPI to all including self reaches every CPU";
    deliver(h, what, cpus, 0, apic::ALL, |_| true);
    let what = "an IPI to all excluding self reaches every AP";
    deliver(h, what, cpus, 0, apic::OTHERS, |cpu| cpu != bsp);
    let what = "an IPI to destination FFFFFFFFh reaches every CPU";
    deliver(h, what, cpus, u32::MAX, 0, |_| true);
}

/// Sends a fixed IPI on [`irq::VECTOR`] to `destination`, with `mode`'s destination mode and
/// shorthand, and checks that each CPU in `cpus` for which `targets` holds takes it once, and the
/// others don't.
fn deliver(
    h: &mut Harness,
    what: impl Display,
    cpus: &[u32],
    destination: u32,
    mode: u32,
    targets: impl Fn(u32) -> bool,
) {
    let mut before = [0; smp::APS + 1];
    for (count, &id) in before.iter_mut().zip(cpus) {
        *count = irq::taken(id);
    }
    let taken = |exact: bool| {
        cpus.iter().zip(before).all(|(&id, before)| {
            let taken = irq::taken(id) - before;
            let expected = u32::from(targets(id));
            if exact {
                taken == expected
            } else {
                taken >= expected
            }
        })
    };
    // SAFETY: the IPI only runs the CPUs' interrupt handler, which counts it.
    let sent = unsafe { apic::send(destination, mode | irq::VECTOR as u32) }.is_ok();
    x86::sti();
    let arrived = time::wait_for(READY_US, || taken(false));
    // An interrupt beyond the expected ones would show by the end of the wait.
    let quiet = time::delay(QUIET_US).is_ok();
    x86::cli();
    h.check(what, sent && arrived && quiet && taken(true));
}
