// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hvloader's record of the boot (`bootinfo.bin`, docs/bare-metal.md) reads, where the reading
//! itself depends on the processor, and how hvloader tells whether the memory map changed as it
//! wrote the record. hvloader runs on the firmware's exception handlers, which don't survive a
//! fault, so it reads an MSR only where the processor has it.

#[cfg(test)]
mod tests;

/// IA32_MTRRCAP, as hv-partition's `root::mtrr` reads it: its count of variable ranges, and its
/// bits for the fixed ranges and SMRR.
pub const IA32_MTRRCAP: u32 = 0xfe;
pub const MTRRCAP_SMRR: u64 = 1 << 11;
const MTRRCAP_VCNT: u64 = 0xff;
const MTRRCAP_FIX: u64 = 1 << 8;

/// The most variable ranges that hv takes, as many as the root has (hv-partition's
/// `root::mtrr::MAX_VARIABLE`).
const MAX_VARIABLE: u64 = 16;

/// IA32_MTRR_DEF_TYPE; IA32_MTRR_PHYSBASE0, where the variable ranges' pairs start; and the fixed
/// ranges.
const IA32_MTRR_DEF_TYPE: u32 = 0x2ff;
const IA32_MTRR_PHYSBASE0: u32 = 0x200;
const FIXED: [u32; 11] = [
    0x250, 0x258, 0x259, 0x268, 0x269, 0x26a, 0x26b, 0x26c, 0x26d, 0x26e, 0x26f,
];

/// The MTRRs besides IA32_MTRRCAP of a processor whose IA32_MTRRCAP reads `cap`, which hv reads:
/// IA32_MTRR_DEF_TYPE, the fixed ranges if `cap` reports them, and the pair of each variable range
/// that it counts. None where it counts more variable ranges than the 16 that hv takes: hv then
/// refuses to start, which IA32_MTRRCAP alone tells, and the pairs would run into the fixed ranges'
/// MSRs.
pub fn mtrrs(cap: u64) -> impl Iterator<Item = u32> {
    let vcnt = cap & MTRRCAP_VCNT;
    let taken = vcnt <= MAX_VARIABLE;
    let fixed: &[u32] = if taken && cap & MTRRCAP_FIX != 0 {
        &FIXED
    } else {
        &[]
    };
    let pairs = if taken { 2 * vcnt as u32 } else { 0 };
    (taken.then_some(IA32_MTRR_DEF_TYPE).into_iter())
        .chain(fixed.iter().copied())
        .chain(IA32_MTRR_PHYSBASE0..IA32_MTRR_PHYSBASE0 + pairs)
}

/// Whether the processor that CPUID.01H's EAX `version` describes has no SMRR at
/// IA32_SMRR_PHYSBASE and IA32_SMRR_PHYSMASK (1F2H and 1F3H), although IA32_MTRRCAP may report
/// SMRR: family 6's models 0FH and 17H (Core 2) have it at other addresses, and models 1CH, 26H,
/// 27H, 35H, and 36H (Atom) have none, as EDK II's SMM support lists them.
pub fn smrr_elsewhere(version: u32) -> bool {
    let family = (version >> 8) & 0xf;
    let model = ((version >> 12) & 0xf0) | ((version >> 4) & 0xf);
    family == 6 && [0x0f, 0x17, 0x1c, 0x26, 0x27, 0x35, 0x36].contains(&model)
}

/// A digest of `bytes`, 64-bit FNV-1a, by which hvloader tells whether the memory map changed as it
/// wrote the record, whatever the map's key did.
pub fn digest(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |hash, &byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}
