// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! ACPI: the root's tables. hv gives the root copies of the firmware's tables without the DMAR, so
//! that the root doesn't take over the IOMMU, with their checksums fixed, and its root loader
//! passes their RSDP in the zero page (docs/PLAN.md section 4.2, `acpi-root-view`). The root owns
//! the chipset, so the FADT's PM timer counts as it does natively.

use crate::acpi::{self, Acpi, Cpus};
use crate::harness::Harness;
use crate::{time, x86};

/// CPUID.0BH:EDX: this CPU's x2APIC ID.
const LEAF_TOPOLOGY: u32 = 0xb;

pub fn run(h: &mut Harness) {
    let given = h.boot().rsdp;
    h.check_under_hv("the loader passed the RSDP", || given != 0);
    // SAFETY: the RSDP leads to tables in RAM.
    let acpi = unsafe { Acpi::new(acpi::rsdp(given)) };
    h.check("the RSDP and its root table are valid", acpi.is_ok());
    let Ok(acpi) = acpi else {
        return;
    };
    let tables = acpi
        .tables()
        .all(|table| table.is_some_and(acpi::sums_to_zero));
    h.check(
        "every table that the root table lists has a valid checksum",
        tables,
    );
    h.check("the FADT's PM timer counts", time::init(&acpi).is_ok());
    let id = x86::cpuid(LEAF_TOPOLOGY, 0).edx;
    let listed = acpi
        .find(b"APIC")
        .is_some_and(|madt| Cpus::new(madt).ids().contains(&id));
    h.check("the MADT lists this CPU", listed);
    h.check_under_hv("the root's tables have no DMAR", || {
        acpi.find(b"DMAR").is_none()
    });
}
