// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The checks that hv makes of the CPUs, run by hv's own code over each CPU's CPUID and MSRs:
//! - whether the bootstrap processor has an x2APIC (`x2apic`, hv-boot's `check_x2apic`);
//! - whether each CPU that hv starts has the SMRR that hv recorded on the bootstrap processor
//!   (`locks-smrr-cpus`, hv's `locks::check_cpu`), after hv-boot's `check_known`, `check_closed`,
//!   and `check_smrr`, at which hv stops before;
//! - whether each of them has the fixes against speculation that it needs (`mitigations`, hv-vp's
//!   `SpecCtrl::refusal`), as far as CPUID and IA32_ARCH_CAPABILITIES tell;
//! - which CPUs run children (hv-vp's `Enumerated::runs_children`): those that enumerate the
//!   bootstrap processor's controls of IA32_SPEC_CTRL, and the facts about speculation that a
//!   child's CPUID offers, and, on AMD on bare metal, are at or above v0's floor, Zen 2.
//!
//! Linux's CPU 0 is the bootstrap processor: the one that firmware started, which runs hvloader,
//! and then hv.

#[cfg(test)]
mod tests;

use std::collections::BTreeMap;

use anyhow::{Context, Result};
use hv_acpi::lookup;
use hv_boot::apic;
use hv_boot::locks::table::{BGSM, LOCKS, TSEGMB};
use hv_boot::locks::{self, IA32_SMRR_PHYSBASE, IA32_SMRR_PHYSMASK, Refusal, Refused, Register};
use hv_smp::topology;
use hv_vp::mitigation::{Enumerated, SpecCtrl, refusal};

use super::{Prediction, STOPPED, Verdict, acpi, cpus_of};
use crate::cpu::{self, EAX, EBX, ECX, EDX, Leaves};
use crate::{Ctx, sys};

/// The checks that this area predicts, in hv's order.
pub const IDS: [&str; 3] = ["x2apic", "locks-smrr-cpus", "mitigations"];

/// Linux's number for the bootstrap processor.
const BSP: u32 = 0;

/// The predictions of `IDS`. A failure to read what a check after `x2apic` needs leaves it
/// `unknown`, with why, rather than the others too.
pub fn checks(ctx: &Ctx) -> Result<Vec<Prediction>> {
    let leaves = leaves(ctx, BSP)?;
    let x2apic = match apic::check_x2apic(cpu::register(&leaves, 1, 0, ECX)) {
        Ok(()) => Prediction::pass(IDS[0], "the bootstrap processor's CPUID.01H:ECX[21] is set"),
        Err(refusal) => Prediction::refuse(IDS[0], refusal.to_string()),
    };
    let unread = |id, error| Prediction::unknown(id, format!("the probe can't tell: {error:#}"));
    let smrr = if x2apic.stops_hv() {
        Prediction::unknown(IDS[1], STOPPED)
    } else {
        smrr(ctx).unwrap_or_else(|error| unread(IDS[1], error))
    };
    let before = smrr
        .detail
        .as_deref()
        .filter(|why| why.starts_with(STOPPED));
    let mitigations = match before {
        _ if smrr.stops_hv() => Prediction::unknown(IDS[2], STOPPED),
        Some(why) => Prediction::unknown(IDS[2], why),
        None => mitigations(ctx).unwrap_or_else(|error| unread(IDS[2], error)),
    };
    Ok(vec![x2apic, smrr, mitigations])
}

/// `locks-smrr-cpus`: each AP that hv starts, in hv's order, has the SMRR that hv recorded on the
/// bootstrap processor, base and mask alike, and hv refuses to start over the first that doesn't.
/// hv records it once its earlier lock checks pass on the bootstrap processor, and stops at the
/// first that fails, unless hv.toml's development-only override lets it go on. hv's CPUs come from
/// the firmware's MADT, which hv's boot lookup finds, as the ACPI area runs it.
fn smrr(ctx: &Ctx) -> Result<Prediction> {
    let config = crate::locks::config(ctx)?;
    let doubleword = |offset| crate::locks::doubleword(&config, offset);
    let ids = doubleword(0)?;
    let (vendor, device) = (ids as u16, (ids >> 16) as u16);
    if let Err(refusal) = locks::check_known(vendor, device) {
        return Ok(stopped(Refused(refusal)));
    }
    let mut values = Vec::new();
    for lock in LOCKS.iter() {
        values.push(match lock.register {
            Register::Config(offset) => Some(u64::from(doubleword(offset)?)),
            Register::Msr(index) => rdmsr(ctx, BSP, index)?,
        });
    }
    if let Err(refusal) = locks::check_closed(vendor, device, &values) {
        return Ok(stopped(Refused(refusal)));
    }
    let (base, mask) = smrr_of(ctx, BSP)?;
    let (base, mask) = match locks::check_smrr(base, mask, doubleword(TSEGMB)?, doubleword(BGSM)?) {
        Ok(recorded) => recorded,
        Err(refusal) => return Ok(stopped(Refused(refusal))),
    };
    let cpus = match listed(ctx)? {
        Ok(cpus) => cpus,
        Err(why) => return Ok(Prediction::unknown(IDS[1], why)),
    };
    // hv starts the APs one at a time in its order, so the first AP to reach its check, which hv
    // names, is the first that differs, unless an AP stalls on its way online past hv's timeout
    // and reaches its check after a later one.
    let (mut differ, mut unread) = (Vec::new(), Vec::new());
    for (index, &(id, linux)) in cpus.iter().enumerate().skip(1) {
        let Some(n) = linux else {
            if differ.is_empty() {
                let offline = format!(
                    "Linux doesn't run hv's CPU {index} (x2APIC ID {id}), whose SMRR the probe \
                     can't read"
                );
                return Ok(Prediction::unknown(IDS[1], offline));
            }
            unread.push(index);
            continue;
        };
        if smrr_of(ctx, n)? != (Some(base), Some(mask)) {
            differ.push(index);
        }
    }
    let Some((&first, others)) = differ.split_first() else {
        let same = match cpus.len() - 1 {
            0 => "hv starts no other CPU".to_owned(),
            1 => "the other CPU that hv starts has the bootstrap processor's SMRR".to_owned(),
            count => {
                format!("the {count} other CPUs that hv starts have the bootstrap processor's SMRR")
            }
        };
        return Ok(Prediction::pass(IDS[1], same));
    };
    let refused = Refused(Refusal::CpuSmrr {
        index: u32::try_from(first)?,
    });
    // Any other AP that differs, or whose SMRR the probe can't read, may be the one that hv names.
    let list = |indices: &[usize]| {
        let indices: Vec<String> = indices.iter().map(ToString::to_string).collect();
        indices.join(", ")
    };
    let mut notes = Vec::new();
    if !others.is_empty() {
        notes.push(format!(
            "other APs differ too, by hv's index: {}",
            list(others)
        ));
    }
    if !unread.is_empty() {
        let unread = list(&unread);
        notes.push(format!(
            "the probe can't read the SMRR of the APs that Linux doesn't run, by hv's index: \
             {unread}"
        ));
    }
    let detail = (!notes.is_empty()).then(|| {
        let notes = notes.join("; ");
        format!(
            "{notes}; hv names the first to reach its check, CPU {first} unless an AP stalls on \
             its way online"
        )
    });
    Ok(Prediction::new(
        IDS[1],
        Verdict::Refuse,
        Some(refused.to_string()),
        detail,
    ))
}

/// hv's CPUs in its order: each one's x2APIC ID, and Linux's number for it, if Linux runs it.
type Listed = Vec<(u32, Option<u32>)>;

/// hv's CPUs, as its boot lookup finds them in the firmware's MADT, which the ACPI area runs too.
/// Where the probe can't list them, why, for the predictions that need them.
fn listed(ctx: &Ctx) -> Result<Result<Listed, String>> {
    let (regions, rsdp) = match acpi::lookup_inputs(ctx)? {
        Ok(inputs) => inputs,
        Err(why) => return Ok(Err(why)),
    };
    let tables = match lookup::tables(&regions, rsdp) {
        Ok(tables) => tables,
        Err(error) => return Ok(Err(format!("{STOPPED}: {}", lookup::Refusal(error)))),
    };
    let cpus = cpus_of(ctx, &tables.madt)?;
    let Some(ids) = &cpus.ids else {
        return Ok(Err(cpus.unlisted()));
    };
    let mut linux = BTreeMap::new();
    for n in sys::cpus(&ctx.root)? {
        linux.insert(apic_id(&leaves(ctx, n)?), n);
    }
    let cpus = ids.iter().map(|id| (*id, linux.get(id).copied()));
    Ok(Ok(cpus.collect()))
}

/// `mitigations`: no CPU that hv starts is known to lack a fix against speculation that it needs, as
/// hv-vp's `SpecCtrl::refusal` decides for hv once its CPUs are online, with the IA32_SPEC_CTRL that
/// `SpecCtrl::shared` picks for them all. Where one is, hv logs a line for each that is, in its
/// order, and the first is the prediction's.
///
/// On AMD's CPUs, hv's own writes tell it some of what the CPUs have: whether IA32_PRED_CMD takes
/// SBPB, and whether the bits that it sets in EFER, BP_CFG, and DE_CFG read back set. The probe
/// writes nothing, so it decides only what holds however those writes end. It reads the CPUs with
/// the microcode that Linux loaded, if any: hv loads none, so it may lack what the probe finds
/// there. The stick's initramfs has none for Intel's CPUs, but AMD's for AMD's.
fn mitigations(ctx: &Ctx) -> Result<Prediction> {
    let cpus = match listed(ctx)? {
        Ok(cpus) => cpus,
        Err(why) => return Ok(Prediction::unknown(IDS[2], why)),
    };
    let mut records = Vec::new();
    for (index, &(id, linux)) in cpus.iter().enumerate() {
        let Some(n) = linux else {
            let offline = format!(
                "Linux doesn't run hv's CPU {index} (x2APIC ID {id}), whose CPUID the probe can't \
                 read"
            );
            return Ok(Prediction::unknown(IDS[2], offline));
        };
        let mut record = enumerated(&leaves(ctx, n)?);
        if record.leaf7_edx & cpu::ARCH_CAPABILITIES != 0 {
            let Some(value) = rdmsr(ctx, n, cpu::IA32_ARCH_CAPABILITIES)? else {
                let faults = format!(
                    "RDMSR faults on IA32_ARCH_CAPABILITIES, which CPUID lists, on hv's CPU {index}, \
                     and would stop hv there"
                );
                return Ok(Prediction::unknown(IDS[2], faults));
            };
            record.arch_capabilities = value;
        }
        records.push(record);
    }
    // hv's lines where each of its writes takes, and where none does.
    let lines = |takes: bool| -> Vec<String> {
        let told = records.iter().map(|&record| Enumerated {
            sbpb: takes,
            bp_spec_reduce_set: takes,
            auto_ibrs_set: takes,
            lfence_set: takes,
            ..record
        });
        let told: Vec<_> = told.collect();
        let value = SpecCtrl::shared(&told);
        let line = |(cpu, record): (u32, &Enumerated)| {
            let gaps = record.missing(value)?;
            Some(refusal::Refused { cpu, gaps }.to_string())
        };
        (0..).zip(&told).filter_map(line).collect()
    };
    let (certain, possible) = (lines(true), lines(false));
    Ok(match (certain.first(), possible.first()) {
        (Some(first), _) if certain == possible => {
            let count = certain.len();
            let detail = (count > 1)
                .then(|| format!("hv logs such a line for each of {count} CPUs, this one first"));
            Prediction::new(IDS[2], Verdict::Refuse, Some(first.clone()), detail)
        }
        (Some(first), _) => {
            let detail = format!("hv's own writes may tell it of more than this: {first}");
            Prediction::new(IDS[2], Verdict::Refuse, None, Some(detail))
        }
        (None, Some(first)) => {
            let why = format!("only hv's own writes tell; where they don't take, hv logs: {first}");
            Prediction::unknown(IDS[2], why)
        }
        (None, None) => {
            let found = "no CPU is known to lack a fix that it needs, with the microcode that Linux \
                         runs on";
            Prediction::pass(IDS[2], found)
        }
    })
}

/// `locks-smrr-cpus` behind an earlier check at which hv stops, with hv's reason.
fn stopped(refusal: impl std::fmt::Display) -> Prediction {
    Prediction::unknown(IDS[1], format!("{STOPPED}: {refusal}"))
}

/// MSR `index` on CPU `n`, or `None` if RDMSR faults, as hv's `msr::try_read` reads it.
fn rdmsr(ctx: &Ctx, n: u32, index: u32) -> Result<Option<u64>> {
    (ctx.cpu.rdmsr(n, index)).with_context(|| format!("failed to read MSR {index:#x} on CPU {n}"))
}

/// CPU `n`'s SMRR base and mask, each `None` if RDMSR faults, as hv reads them.
fn smrr_of(ctx: &Ctx, n: u32) -> Result<(Option<u64>, Option<u64>)> {
    Ok((
        rdmsr(ctx, n, IA32_SMRR_PHYSBASE)?,
        rdmsr(ctx, n, IA32_SMRR_PHYSMASK)?,
    ))
}

/// The x2APIC IDs of the CPUs on which hv runs no children (hv-vp's `Enumerated::runs_children`):
/// those whose controls of IA32_SPEC_CTRL, or facts about speculation that a child's CPUID offers,
/// aren't the bootstrap processor's, and, on AMD on bare metal, those below v0's floor, Zen 2. None
/// if every CPU can run children.
pub fn without_children(ctx: &Ctx) -> Result<Vec<u32>> {
    let bsp = enumerated(&leaves(ctx, BSP)?);
    let mut without = Vec::new();
    for n in sys::cpus(&ctx.root)? {
        let leaves = leaves(ctx, n)?;
        if !enumerated(&leaves).runs_children(bsp) {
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
/// has it, as hv reads them. IA32_ARCH_CAPABILITIES, which `mitigations` adds, is 0, and what hv's
/// own writes tell it, such as `sbpb`, is false, since the read-only probe can't learn it:
/// `runs_children` reads neither, and `mitigations` tries both answers.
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
        bp_spec_reduce_set: false,
        auto_ibrs_set: false,
        lfence_set: false,
    }
}
