// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The instructions through which hvdrv reaches hv. hvdrv's test build replaces this module with a
//! fake hv (`tests/fake_hv.rs`), so its tests run without hv (docs/hvdrv.md, "Testing").

pub(crate) use core::arch::x86_64::CpuidResult;

/// Executes CPUID for `leaf`, with subleaf 0.
pub(crate) fn cpuid(leaf: u32) -> CpuidResult {
    core::arch::x86_64::__cpuid(leaf)
}
