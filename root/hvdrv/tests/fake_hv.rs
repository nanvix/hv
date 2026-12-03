// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A fake hv, which replaces `cpu.rs` in hvdrv's test build (`--cfg hvdrv_fake`), so that the
//! user-space test can drive `/dev/hv` on a root without hv (docs/hvdrv.md, "Testing"). Its
//! discovery leaves describe an hv v0 with the values below.

pub(crate) use core::arch::x86_64::CpuidResult;

use crate::hv_abi::discovery::{
    LEAF_LIMITS, LEAF_MAX, LEAF_PRIVILEGES, LEAF_TSC_FREQUENCY, LEAF_VENDOR, Privileges, SIGNATURE,
};

/// The most VPs that a partition can have.
const MAX_VPS: u32 = 8;
/// The width of a child's guest-physical addresses, in bits.
const GPA_WIDTH: u32 = 40;
/// The TSC's frequency, in Hz: 1 GHz.
const TSC_FREQUENCY: u32 = 1_000_000_000;
/// The most partitions that the fake hv holds at once, the root's included.
const MAX_PARTITIONS: u32 = 9;

/// The fake hv's answer to CPUID for `leaf`: its discovery leaves, and zeros elsewhere.
pub(crate) fn cpuid(leaf: u32) -> CpuidResult {
    let [ebx, ecx, edx] = SIGNATURE;
    let (eax, ebx, ecx, edx) = match leaf {
        LEAF_VENDOR => (LEAF_MAX, ebx, ecx, edx),
        LEAF_PRIVILEGES => (Privileges::ROOT.0, 0, 0, 0),
        LEAF_LIMITS => (MAX_VPS, GPA_WIDTH, MAX_PARTITIONS, 0),
        LEAF_TSC_FREQUENCY => (TSC_FREQUENCY, 0, 0, 0),
        _ => (0, 0, 0, 0),
    };
    CpuidResult { eax, ebx, ecx, edx }
}
