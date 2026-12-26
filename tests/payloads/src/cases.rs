// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The test cases. Each one checks a part of the root's contract (docs/PLAN.md section 4.3), or
//! of the hypercalls that the root makes (docs/abi.md), with expectations that depend on where the
//! payload runs.

mod acpi;
mod boot;
mod child_mtrr;
mod control;
mod cpuid;
mod dispatch;
mod dma;
mod encls;
mod exceptions;
mod held;
mod hypercall_page;
mod ipi;
mod isolation;
mod machine_check;
mod memory;
mod msr;
mod mtrr;
mod nmi;
mod partitions;
mod pio;
mod reference_time;
mod sipi;
mod sleep;
mod smi;
mod smp;
mod stage_b;
mod supported;
mod translate;
mod translate_long;
mod tsc_offset;
mod vmm_level;
mod vmm_nmi;
mod vmm_smp;
mod world;
mod zeroing;

pub use self::sleep::power_off;
use crate::harness::Case;

/// The cases that every CPU runs, in order.
pub const EVERY_CPU: &[Case] = &[
    ("acpi", acpi::run),
    ("cpuid", cpuid::run),
    ("control", control::run),
    ("exceptions", exceptions::run),
    ("msr", msr::run),
    ("pio", pio::run),
    ("mtrr", mtrr::run),
    ("nmi", nmi::run),
];

/// The BSP's cases: the boot checks, every CPU's cases, then the APs, which run them too, INIT and
/// SIPI on the APs, fixed IPIs between all the CPUs, the hypercalls, a device's DMA, and last the
/// sleep requests, which suspend the machine if they get through.
pub const BSP: [&[Case]; 3] = [
    &[("boot", boot::run)],
    EVERY_CPU,
    &[
        ("smp", smp::run),
        ("sipi", sipi::run),
        ("ipi", ipi::run),
        ("partitions", partitions::run),
        ("supported", supported::run),
        ("memory", memory::run),
        ("dispatch", dispatch::run),
        ("encls", encls::run),
        ("translate", translate::run),
        ("translate_long", translate_long::run),
        ("zeroing", zeroing::run),
        ("isolation", isolation::run),
        ("world", world::run),
        ("hypercall_page", hypercall_page::run),
        ("reference_time", reference_time::run),
        ("child_mtrr", child_mtrr::run),
        ("tsc_offset", tsc_offset::run),
        ("held", held::run),
        ("stage_b", stage_b::run),
        ("dma", dma::run),
        ("sleep", sleep::run),
    ],
];

/// The case that takes SMM over, in place of the root's (tests/scenarios/smi-native.toml).
pub const SMI: &[Case] = &[("smi", smi::run)];
/// The case that ends with hv's report of a machine check, in place of the root's
/// (tests/scenarios/child-machine-check.toml).
pub const MACHINE_CHECK: &[Case] = &[("machine_check", machine_check::run)];

/// The cases of a child under OpenVMM, on its only VP, in place of the root's: what its VMM sends it
/// (tests/scenarios/child-events.toml).
pub const CHILD: &[Case] = &[("vmm_nmi", vmm_nmi::run), ("vmm_level", vmm_level::run)];
/// The cases of a child on two VPs or more (tests/scenarios/child-snapshots.toml): one that resets the
/// first AP, and one that restarts them all until its VMM stops it.
pub const RESETS: &[Case] = &[("vmm_resets", vmm_smp::resets)];
pub const ROUNDS: &[Case] = &[("vmm_rounds", vmm_smp::rounds)];
