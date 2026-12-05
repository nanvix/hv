// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The checks that hv makes of the CPUs, run by hv's own code over each CPU's CPUID and MSRs:
//! - whether the bootstrap processor has an x2APIC (`x2apic`, hv-boot's `check_x2apic`);
//! - whether each CPU that hv starts has the SMRR that hv recorded on the bootstrap processor
//!   (`locks-smrr-cpus`, hv's `locks::check_cpu`, with hv-boot's `check_known` and `check_smrr`
//!   deciding whether it recorded one);
//! - which CPUs enumerate the bootstrap processor's controls of IA32_SPEC_CTRL (hv-vp's
//!   `Enumerated::same_controls`), which hv requires of a CPU that runs children.
//!
//! Linux's CPU 0 is the bootstrap processor: the one that firmware started, which runs hvloader,
//! and then hv.

#[cfg(test)]
mod tests;

use std::collections::BTreeMap;

use anyhow::{Context, Result, anyhow};
use hv_acpi::madt::Madt;
use hv_boot::apic;
use hv_boot::locks::table::{BGSM, TSEGMB};
use hv_boot::locks::{self, IA32_SMRR_PHYSBASE, IA32_SMRR_PHYSMASK, Refusal, Refused};
use hv_smp::topology;
use hv_vp::mitigation::Enumerated;

use super::{Prediction, STOPPED, cpus_of};
use crate::cpu::{self, EAX, EBX, ECX, EDX, Leaves};
use crate::{Ctx, acpi, sys};

/// The checks that this area predicts, in hv's order.
pub const IDS: [&str; 2] = ["x2apic", "locks-smrr-cpus"];

/// Linux's number for the bootstrap processor.
const BSP: u32 = 0;

/// The predictions of `IDS`. A failure to read what `locks-smrr-cpus` needs leaves it `unknown`,
/// with why, rather than `x2apic` too.
pub fn checks(ctx: &Ctx) -> Result<Vec<Prediction>> {
    let leaves = leaves(ctx, BSP)?;
    let x2apic = match apic::check_x2apic(cpu::register(&leaves, 1, 0, ECX)) {
        Ok(()) => Prediction::pass(IDS[0], "the bootstrap processor's CPUID.01H:ECX[21] is set"),
        Err(refusal) => Prediction::refuse(IDS[0], refusal.to_string()),
    };
    let smrr = if x2apic.stops_hv() {
        Prediction::unknown(IDS[1], STOPPED)
    } else {
        smrr(ctx).unwrap_or_else(|error| {
            Prediction::unknown(IDS[1], format!("the probe can't tell: {error:#}"))
        })
    };
    Ok(vec![x2apic, smrr])
}

/// `locks-smrr-cpus`: each AP that hv starts, in hv's order, has the SMRR that hv recorded on the
/// bootstrap processor, base and mask alike, and hv refuses to start over the first that doesn't.
/// hv records it on a host bridge that its lock table knows, once it covers TSEG; otherwise hv
/// stops at an earlier lock check, unless hv.toml's development-only override lets it go on.
fn smrr(ctx: &Ctx) -> Result<Prediction> {
    let config = crate::locks::config(ctx)?;
    let ids = crate::locks::doubleword(&config, 0)?;
    if locks::check_known(ids as u16, (ids >> 16) as u16).is_err() {
        let unknown_bridge = format!("{STOPPED}: its lock table doesn't know the host bridge");
        return Ok(Prediction::unknown(IDS[1], unknown_bridge));
    }
    let tsegmb = crate::locks::doubleword(&config, TSEGMB)?;
    let bgsm = crate::locks::doubleword(&config, BGSM)?;
    let (base, mask) = smrr_of(ctx, BSP)?;
    let Ok((base, mask)) = locks::check_smrr(base, mask, tsegmb, bgsm) else {
        let uncovered = format!("{STOPPED}: the bootstrap processor's SMRR doesn't cover TSEG");
        return Ok(Prediction::unknown(IDS[1], uncovered));
    };
    let madt = acpi::table(ctx, b"APIC")?.context("Linux lists no MADT")?;
    let madt =
        Madt::parse(&madt).map_err(|error| anyhow!("hv-acpi refuses the MADT: {error:?}"))?;
    let cpus = cpus_of(ctx, &madt)?;
    let Some(ids) = &cpus.ids else {
        return Ok(Prediction::unknown(IDS[1], cpus.unlisted()));
    };
    // Linux's number of each CPU, by the x2APIC ID by which hv lists it.
    let mut linux = BTreeMap::new();
    for n in sys::cpus(&ctx.root)? {
        linux.insert(apic_id(&leaves(ctx, n)?), n);
    }
    for (index, id) in ids.iter().enumerate().skip(1) {
        let Some(&n) = linux.get(id) else {
            let offline = format!(
                "Linux doesn't run hv's CPU {index} (x2APIC ID {id}), whose SMRR the probe can't \
                 read"
            );
            return Ok(Prediction::unknown(IDS[1], offline));
        };
        if smrr_of(ctx, n)? != (Some(base), Some(mask)) {
            let index = u32::try_from(index)?;
            let refused = Refused(Refusal::CpuSmrr { index });
            return Ok(Prediction::refuse(IDS[1], refused.to_string()));
        }
    }
    let same = match ids.len() - 1 {
        0 => "hv starts no other CPU".to_owned(),
        1 => "the other CPU that hv starts has the bootstrap processor's SMRR".to_owned(),
        others => {
            format!("the {others} other CPUs that hv starts have the bootstrap processor's SMRR")
        }
    };
    Ok(Prediction::pass(IDS[1], same))
}

/// CPU `n`'s SMRR base and mask, each `None` if RDMSR faults, as hv reads them.
fn smrr_of(ctx: &Ctx, n: u32) -> Result<(Option<u64>, Option<u64>)> {
    let read = |msr: u32| {
        (ctx.cpu.rdmsr(n, msr)).with_context(|| format!("failed to read MSR {msr:#x} on CPU {n}"))
    };
    Ok((read(IA32_SMRR_PHYSBASE)?, read(IA32_SMRR_PHYSMASK)?))
}

/// The x2APIC IDs of the CPUs on which hv runs no children, since their controls of
/// IA32_SPEC_CTRL aren't the bootstrap processor's: none if every CPU can run children.
pub fn without_children(ctx: &Ctx) -> Result<Vec<u32>> {
    let bsp = enumerated(&leaves(ctx, BSP)?);
    let mut without = Vec::new();
    for n in sys::cpus(&ctx.root)? {
        let leaves = leaves(ctx, n)?;
        if !bsp.same_controls(enumerated(&leaves)) {
            without.push(apic_id(&leaves));
        }
    }
    Ok(without)
}

/// The x2APIC ID by which hv names a CPU with `leaves`, as hv's `percpu::apic_id` reads it, through
/// hv-smp's `apic_id_from_cpuid`: CPUID.0BH's EDX if the CPU has that leaf with a level, or else
/// CPUID.01H:EBX[31:24], the initial APIC ID.
fn apic_id(leaves: &Leaves) -> u32 {
    let register = |leaf, index| cpu::register(leaves, leaf, 0, index);
    let (max, leaf_1_ebx) = (register(0, EAX), register(1, EBX));
    topology::apic_id_from_cpuid(max, register(0xb, EBX), register(0xb, EDX), leaf_1_ebx)
}

/// CPU `n`'s leaves.
fn leaves(ctx: &Ctx, n: u32) -> Result<Leaves> {
    cpu::read(ctx.cpu.as_ref(), n).with_context(|| format!("failed to read CPU {n}'s CPUID"))
}

/// What hv's mitigations read of a CPU, from its `leaves`, which hold each leaf only where the CPU
/// has it, as hv reads them. `same_controls` reads neither IA32_ARCH_CAPABILITIES nor `sbpb`, a
/// write to IA32_PRED_CMD that hv probes and the read-only probe can't, so both stay unset.
fn enumerated(leaves: &Leaves) -> Enumerated {
    let register = |leaf, subleaf, index| cpu::register(leaves, leaf, subleaf, index);
    Enumerated {
        vendor: [
            register(0, 0, EBX),
            register(0, 0, EDX),
            register(0, 0, ECX),
        ],
        leaf1_eax: register(1, 0, EAX),
        leaf1_ecx: register(1, 0, ECX),
        leaf7_edx: register(7, 0, EDX),
        leaf7_2_edx: register(7, 2, EDX),
        arch_capabilities: 0,
        leaf8000_0008_ebx: register(0x8000_0008, 0, EBX),
        leaf8000_0021_eax: register(0x8000_0021, 0, EAX),
        leaf8000_0021_ecx: register(0x8000_0021, 0, ECX),
        sbpb: false,
    }
}
