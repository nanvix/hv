// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The platform's lock bits (docs/architecture/boot.md, "VT-d first"). Before firmware hands over,
//! it locks the host bridge's registers that place memory, and it closes SMRAM. Were a lock open,
//! the root could remap memory around hv, or write SMM code, which runs above hv, so hv refuses to
//! start (owner decision, 2026-12-01). hv reads each lock at boot, through the legacy PCI
//! configuration ports or `rdmsr`, and `first_open` says which one, if any, firmware left open. A
//! register that hv can't read, such as an MSR that the processor doesn't have, leaves its lock
//! open.
//!
//! [`table`] lists, by their PCI IDs, the host bridges whose locks hv knows, and their locks: that
//! is hv's hardware model of the platform's locks (docs/TRUSTED.md). hv refuses to start on any
//! other host bridge, unless hv.toml's development-only override lets it.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod spec;
pub mod table;
#[cfg(test)]
mod tests;

verus! {

/// The I/O port of the legacy PCI configuration mechanism's address register, CONFIG_ADDRESS.
pub const CONFIG_ADDRESS: u16 = 0xcf8;

/// The I/O port of its data register, CONFIG_DATA.
pub const CONFIG_DATA: u16 = 0xcfc;

/// IA32_SMRR_PHYSBASE: SMRR's base (bits 31:12) and memory type. Like IA32_SMRR_PHYSMASK, only SMM
/// can write it (SDM Vol. 4, Table 2-2).
pub const IA32_SMRR_PHYSBASE: u32 = 0x1f2;

/// IA32_SMRR_PHYSMASK: SMRR's mask (bits 31:12) and valid bit.
pub const IA32_SMRR_PHYSMASK: u32 = 0x1f3;

/// IA32_SMRR_PHYSMASK's valid bit.
pub const SMRR_VALID: u64 = 1 << 11;

/// SMRR's base and mask bits, 31:12.
pub const SMRR_MASK: u64 = 0xffff_f000;

/// Where a lock is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Register {
    /// The doubleword at this 4-byte-aligned offset of the host bridge's PCI configuration space:
    /// bus 0, device 0, function 0.
    Config(u8),
    /// A model-specific register.
    Msr(u32),
}

/// A lock's register, by its name in the datasheets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Name {
    BiosDone,
    Ggc,
    Pavpc,
    Dpr,
    MesegMask,
    Pam0,
    RemapBase,
    RemapLimit,
    Tom,
    Touud,
    Bdsm,
    Bgsm,
    Tsegmb,
    Tolud,
    Smramc,
    LtLockMemory,
    SmrrPhysMask,
}

/// A lock that firmware must have closed: its register has every bit of `all` set, and at least
/// one bit of `any`, unless `any` is 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lock {
    pub name: Name,
    pub register: Register,
    pub all: u64,
    pub any: u64,
}

/// The CONFIG_ADDRESS value that reads the doubleword at `offset` of the host bridge's
/// configuration space: enable (bit 31), bus 0, device 0, function 0, and the offset's doubleword.
pub fn config_address(offset: u8) -> (address: u32)
    ensures
        address == spec::config_address(offset),
{
    0x8000_0000u32 | (offset as u32 & 0xfc)
}

/// Whether `value`, `lock`'s register, closes `lock`. A register that hv couldn't read (`None`),
/// such as an MSR that the processor doesn't have, leaves its lock open.
pub fn closed(lock: &Lock, value: Option<u64>) -> (r: bool)
    ensures
        r == spec::closed(*lock, value),
{
    match value {
        Some(value) => value & lock.all == lock.all && (lock.any == 0 || value & lock.any != 0),
        None => false,
    }
}

/// The first of `locks` that `values`, each one's register in order, leaves open; `None` if
/// firmware closed them all.
pub fn first_open(locks: &[Lock], values: &[Option<u64>]) -> (open: Option<usize>)
    requires
        locks@.len() == values@.len(),
    ensures
        match open {
            Some(i) => {
                &&& i < locks@.len()
                &&& !spec::closed(locks@[i as int], values@[i as int])
                &&& forall|j: int|
                    #![trigger locks@[j]]
                    0 <= j < i ==> spec::closed(locks@[j], values@[j])
            },
            None => spec::all_closed(locks@, values@),
        },
{
    let mut i = 0;
    while i < locks.len()
        invariant
            locks@.len() == values@.len(),
            i <= locks@.len(),
            forall|j: int| #![trigger locks@[j]] 0 <= j < i ==> spec::closed(locks@[j], values@[j]),
        decreases locks@.len() - i,
    {
        if !closed(&locks[i], values[i]) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// SMRR's range, from IA32_SMRR_PHYSBASE `base` and IA32_SMRR_PHYSMASK `mask`: its first byte and
/// its size, if `mask` is valid and its bits select a power-of-two size, to which the base is
/// aligned. An address is then in the range if its bits that the mask selects are the base's.
pub fn smrr_range(base: u64, mask: u64) -> (range: Option<(u64, u64)>)
    ensures
        range == spec::smrr_range(base, mask),
{
    let size = (!(mask as u32 & SMRR_MASK as u32)) as u64 + 1;
    let first = (base as u32 & SMRR_MASK as u32) as u64;
    if mask & SMRR_VALID != 0 && size & (size - 1) == 0 && first & (size - 1) == 0 {
        Some((first, size))
    } else {
        None
    }
}

/// Whether SMRR's range, from `base` and `mask`, covers the addresses from `start` to `end`, of
/// which there is at least one.
pub fn smrr_covers(base: u64, mask: u64, start: u64, end: u64) -> (r: bool)
    ensures
        r == spec::smrr_covers(base, mask, start, end),
{
    match smrr_range(base, mask) {
        Some((first, size)) => start < end && first <= start && end <= first + size,
        None => false,
    }
}

} // verus!
