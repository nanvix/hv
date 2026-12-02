// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The APs. Under hv, the root's APs start parked, as if INIT had reset them, and the root starts
//! them with INIT-SIPI-SIPI through hv's x2APIC ICR intercept (docs/PLAN.md section 4.3). The BSP
//! starts the MADT's APs one at a time, and each AP runs every CPU's cases.

use crate::acpi::{self, Acpi, Cpus};
use crate::harness::Harness;
use crate::smp::{self, Sequence, Trampoline};
use crate::{apic, time};

/// How long an AP may take to come online, and then to run the cases, in microseconds.
const ONLINE_US: u64 = 1_000_000;
const DONE_US: u64 = 30_000_000;

pub fn run(h: &mut Harness) {
    // SAFETY: the RSDP leads to tables in RAM.
    let Ok(acpi) = (unsafe { Acpi::new(acpi::rsdp(h.boot().rsdp)) }) else {
        h.skip("the APs", "the ACPI tables are invalid");
        return;
    };
    let (Some(madt), Ok(())) = (acpi.find(b"APIC"), time::init(&acpi)) else {
        h.skip("the APs", "there's no MADT, or no PM timer");
        return;
    };
    let bsp = apic::id();
    let cpus = Cpus::new(madt);
    let mut aps = cpus.ids().iter().filter(|&&id| id != bsp).peekable();
    if aps.peek().is_none() {
        h.skip("the APs", "the MADT lists none");
        return;
    }
    let Some(trampoline) = Trampoline::new(h.env(), h.boot()) else {
        h.check(
            "the AP trampoline gets a page below 1 MiB, and the page tables lie below 4 GiB",
            false,
        );
        return;
    };
    for (index, &id) in aps.by_ref().take(smp::APS).enumerate() {
        trampoline.prepare(index, id);
        let online =
            trampoline.signal(Sequence::Sdm) && smp::reached(index, smp::ONLINE, ONLINE_US);
        h.check(format_args!("INIT-SIPI-SIPI starts cpu {id}"), online);
        if !online {
            // The AP may still enter the trampoline, which the next one would share.
            h.skip("the remaining APs", "an AP didn't come online");
            return;
        }
        h.check(
            format_args!("cpu {id} has the x2APIC ID that the MADT lists"),
            smp::id(index) == id,
        );
        smp::release(index);
        let done = smp::reached(index, smp::DONE, DONE_US);
        h.check(format_args!("cpu {id} runs the cases"), done);
        if !done {
            // The AP may still be running them, which the next one's would overlap.
            h.skip("the remaining APs", "an AP didn't finish the cases");
            return;
        }
        h.absorb(smp::outcomes(index));
        h.check(
            format_args!("the second SIPI doesn't restart cpu {id}"),
            trampoline.starts() == 1,
        );
    }
    let rest = aps.count();
    if rest > 0 {
        h.skip(
            format_args!("{rest} more APs"),
            "the payload starts 31 at most",
        );
    }
}
