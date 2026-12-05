// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The checks that hv makes of the CPUs from their CPUID, run by hv's own code over each CPU's
//! leaves:
//! - whether the bootstrap processor has an x2APIC (`x2apic`, hv-boot's `check_x2apic`);
//! - which CPUs enumerate the bootstrap processor's controls of IA32_SPEC_CTRL (hv-vp's
//!   `Enumerated::same_controls`), which hv requires of a CPU that runs children.
//!
//! Linux's CPU 0 is the bootstrap processor: the one that firmware started, which runs hvloader,
//! and then hv.

#[cfg(test)]
mod tests;

use anyhow::{Context, Result};
use hv_boot::apic;
use hv_vp::mitigation::Enumerated;

use super::Prediction;
use crate::cpu::{self, EAX, EBX, ECX, EDX, Leaves};
use crate::{Ctx, sys};

/// The checks that this area predicts, in hv's order.
pub const IDS: [&str; 1] = ["x2apic"];

/// Linux's number for the bootstrap processor.
const BSP: u32 = 0;

/// The predictions of `IDS`, from the bootstrap processor's CPUID.
pub fn checks(ctx: &Ctx) -> Result<Vec<Prediction>> {
    let leaves = leaves(ctx, BSP)?;
    let x2apic = match apic::check_x2apic(cpu::register(&leaves, 1, 0, ECX)) {
        Ok(()) => Prediction::pass(IDS[0], "the bootstrap processor's CPUID.01H:ECX[21] is set"),
        Err(refusal) => Prediction::refuse(IDS[0], refusal.to_string()),
    };
    Ok(vec![x2apic])
}

/// The x2APIC IDs of the CPUs on which hv runs no children, since their controls of
/// IA32_SPEC_CTRL aren't the bootstrap processor's: none if every CPU can run children.
pub fn without_children(ctx: &Ctx) -> Result<Vec<u32>> {
    let bsp = enumerated(&leaves(ctx, BSP)?);
    let mut without = Vec::new();
    for n in sys::cpus(&ctx.root)? {
        let leaves = leaves(ctx, n)?;
        if !bsp.same_controls(enumerated(&leaves)) {
            let id = cpu::x2apic_id(&leaves);
            without.push(id.with_context(|| format!("CPUID gives no x2APIC ID for CPU {n}"))?);
        }
    }
    Ok(without)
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
