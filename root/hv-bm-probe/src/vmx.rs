// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Each logical CPU's VMX MSRs, in vmx.json: IA32_FEATURE_CONTROL, whose lock and VMX-outside-SMX
//! bits say whether firmware left VMX on, and the VMX capability MSRs, IA32_VMX_BASIC to
//! IA32_VMX_EXIT_CTLS2. hv runs guests only on the CPUs whose capabilities that VM entry depends on
//! are the bootstrap processor's, so every CPU's are recorded.

#[cfg(test)]
mod tests;

use std::iter;
use std::ops::RangeInclusive;

use anyhow::Result;

use crate::sys::Failures;
use crate::{Ctx, cpu};

const IA32_FEATURE_CONTROL: u32 = 0x3a;

/// The VMX capability MSRs: IA32_VMX_BASIC (480H) to IA32_VMX_EXIT_CTLS2 (493H).
const CAPABILITIES: RangeInclusive<u32> = 0x480..=0x493;

/// Writes vmx.json. A CPU whose MSRs can't be read keeps those read before, and fails the collector
/// once the record is written.
pub fn collect(ctx: &Ctx) -> Result<()> {
    let indices: Vec<u32> = iter::once(IA32_FEATURE_CONTROL)
        .chain(CAPABILITIES)
        .collect();
    let mut failures = Failures::default();
    let msrs = cpu::msrs(ctx, &indices, &mut failures)?;
    ctx.out.json("vmx.json", &msrs)?;
    failures.check()
}
