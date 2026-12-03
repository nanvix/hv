// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! ACPI: the root's tables. hv gives the root copies of the firmware's tables without the DMAR, so
//! that the root doesn't take over the IOMMU, with their checksums fixed, and its root loader
//! passes their RSDP in the zero page (docs/PLAN.md section 4.2, `acpi-root-view`). The root's
//! memory map keeps every structure that the RSDP leads to, hv's copies and the firmware's tables,
//! out of its RAM. The root owns the chipset, so the FADT's PM timer counts as it does natively.
//! Its MADT lists only its own CPUs, without the SMT siblings that hv parks, and CPUID's topology
//! leaves count the same CPUs.

use crate::acpi::{self, Acpi, Cpus};
use crate::boot::Region;
use crate::cmdline::Env;
use crate::harness::Harness;
use crate::{time, x86};

/// CPUID.0BH: the topology, with this CPU's x2APIC ID in EDX, and a level's logical processors in
/// EBX[15:0], which a valid subleaf 0 has. Each subleaf is a level, with its type in ECX[15:8], 0
/// past the last one, and in EAX[4:0], how far to shift an x2APIC ID right to number the level's
/// domains. CPUID.1FH, where it's valid, lists the same way levels that may include more types.
const LEAF_TOPOLOGY: u32 = 0xb;
const LEAF_TOPOLOGY_V2: u32 = 0x1f;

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
    h.check(
        "the DSDT that the FADT points at has a valid checksum",
        acpi.dsdt().is_some_and(acpi::sums_to_zero),
    );
    let memory = h.boot().memory.regions();
    h.check(
        "the memory map gives none of the ACPI structures' memory as RAM",
        acpi.structures().all(|bytes| !in_ram(memory, bytes)),
    );
    h.check("the FADT's PM timer counts", time::init(&acpi).is_ok());
    let id = initial_id();
    let cpus = acpi.find(b"APIC").map(Cpus::new);
    let listed = cpus.as_ref().is_some_and(|cpus| cpus.ids().contains(&id));
    h.check("the MADT lists this CPU", listed);
    match cpus.filter(Cpus::complete) {
        Some(cpus) => check_topology(h, cpus.ids(), id),
        None => h.skip(
            topology(h.env()),
            "there's no MADT, or the payload keeps only part of it",
        ),
    }
    h.check_under_hv("the root's tables have no DMAR", || {
        acpi.find(b"DMAR").is_none()
    });
}

/// Whether a RAM region of `memory` overlaps `bytes`, which the boot page tables identity-map.
fn in_ram(memory: &[Region], bytes: &[u8]) -> bool {
    let start = bytes.as_ptr() as u64;
    let end = start + bytes.len() as u64;
    memory
        .iter()
        .any(|region| region.is_ram() && region.base < end && start < region.end())
}

/// Checks that each level of leaf 0BH, and of leaf 1FH where it's valid, counts the CPUs in `ids`
/// that share this CPU's domain at that level: those whose x2APIC IDs agree with this CPU's, `id`,
/// above the level's shift. Under hv, the counts are exact, and the SMT siblings that it parks are
/// in neither (the CPUID section of docs/architecture/root-partition.md).
fn check_topology(h: &mut Harness, ids: &[u32], id: u32) {
    let (env, max) = (h.env(), x86::cpuid(0, 0).eax);
    let mut leaves = [LEAF_TOPOLOGY, LEAF_TOPOLOGY_V2]
        .into_iter()
        .filter(|&leaf| max >= leaf && x86::cpuid(leaf, 0).ebx & 0xffff != 0)
        .peekable();
    if leaves.peek().is_none() {
        h.skip(topology(env), "CPUID enumerates no topology leaf");
        return;
    }
    let counted = leaves
        .flat_map(|leaf| {
            (0..=u8::MAX.into())
                .map(move |subleaf| x86::cpuid(leaf, subleaf))
                .take_while(|level| (level.ecx >> 8) & 0xff != 0)
        })
        .all(|level| {
            let shift = level.eax & 0x1f;
            let peers = ids.iter().filter(|&&other| other >> shift == id >> shift);
            let (count, peers) = (level.ebx & 0xffff, peers.count() as u32);
            match env {
                Env::Hv => count == peers,
                Env::Native => count >= peers,
            }
        });
    h.check(topology(env), counted);
}

/// The topology check in `env`. Natively, the counts only have to cover the MADT's CPUs: a count
/// may include processors that the firmware doesn't enable (SDM Vol. 2A, CPUID, leaf 0BH).
fn topology(env: Env) -> &'static str {
    match env {
        Env::Hv => "CPUID's topology leaves count the CPUs that the MADT lists, at each level",
        Env::Native => {
            "CPUID's topology leaves count at least the CPUs that the MADT lists, at each level"
        }
    }
}

/// This CPU's initial x2APIC ID: CPUID.0BH:EDX if leaf 0BH enumerates the topology, and else its
/// initial APIC ID, CPUID.1:EBX[31:24].
fn initial_id() -> u32 {
    let topology = x86::cpuid(LEAF_TOPOLOGY, 0);
    if x86::cpuid(0, 0).eax >= LEAF_TOPOLOGY && topology.ebx & 0xffff != 0 {
        topology.edx
    } else {
        x86::cpuid(1, 0).ebx >> 24
    }
}
