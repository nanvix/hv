// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Each logical CPU's VMX MSRs, in vmx.json: IA32_FEATURE_CONTROL, whose lock and VMX-outside-SMX
//! bits say whether firmware left VMX on, and the VMX capability MSRs, IA32_VMX_BASIC to
//! IA32_VMX_EXIT_CTLS2. hv runs guests only on the CPUs whose capabilities that VM entry depends on
//! are the bootstrap processor's, so every CPU's are recorded.

#[cfg(test)]
mod tests;

use std::collections::BTreeMap;
use std::iter;
use std::ops::RangeInclusive;

use anyhow::{Result, bail};
use serde::Serialize;

use crate::Ctx;
use crate::out::hex;
use crate::sys;

const IA32_FEATURE_CONTROL: u32 = 0x3a;

/// The VMX capability MSRs: IA32_VMX_BASIC (480H) to IA32_VMX_EXIT_CTLS2 (493H).
const CAPABILITIES: RangeInclusive<u32> = 0x480..=0x493;

/// What vmx.json says of a CPU: each MSR's value by its index, or null where RDMSR faults.
#[derive(Serialize)]
struct Record {
    cpu: u32,
    msrs: BTreeMap<String, Option<String>>,
}

#[derive(Serialize)]
struct Cpus {
    cpus: Vec<Record>,
}

/// Writes vmx.json. A CPU whose MSRs can't be read keeps those read before, and fails the collector
/// once the record is written.
pub fn collect(ctx: &Ctx) -> Result<()> {
    let mut records = Vec::new();
    let mut failed = Vec::new();
    for n in sys::cpus(&ctx.root)? {
        let mut msrs = BTreeMap::new();
        for index in iter::once(IA32_FEATURE_CONTROL).chain(CAPABILITIES) {
            match ctx.cpu.rdmsr(n, index) {
                Ok(value) => {
                    msrs.insert(hex(index), value.map(hex));
                }
                Err(error) => {
                    failed.push(format!("CPU {n}'s MSR {index:#x} ({error})"));
                    break;
                }
            }
        }
        records.push(Record { cpu: n, msrs });
    }
    ctx.out.json("vmx.json", &Cpus { cpus: records })?;
    if !failed.is_empty() {
        bail!("failed to read {}", failed.join(", "));
    }
    Ok(())
}
