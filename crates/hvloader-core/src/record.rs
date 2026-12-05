// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hvloader's record of the boot (`bootinfo.bin`, docs/bare-metal.md) reads, where the reading
//! itself depends on the processor. hvloader runs on the firmware's exception handlers, which
//! don't survive a fault, so it reads an MSR only where the processor has it.

#[cfg(test)]
mod tests;

/// Whether the processor that CPUID.01H's EAX `version` describes has no SMRR at
/// IA32_SMRR_PHYSBASE and IA32_SMRR_PHYSMASK (1F2H and 1F3H), although IA32_MTRRCAP may report
/// SMRR: family 6's models 0FH and 17H (Core 2) have it at other addresses, and models 1CH, 26H,
/// 27H, 35H, and 36H (Atom) have none, as EDK II's SMM support lists them.
pub fn smrr_elsewhere(version: u32) -> bool {
    let family = (version >> 8) & 0xf;
    let model = ((version >> 12) & 0xf0) | ((version >> 4) & 0xf);
    family == 6 && [0x0f, 0x17, 0x1c, 0x26, 0x27, 0x35, 0x36].contains(&model)
}
