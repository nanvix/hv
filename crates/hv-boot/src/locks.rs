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
//! `family` gives, by the host bridge's PCI IDs, the datasheet family whose locks hv knows, and
//! the family lists them: that is hv's hardware model of the platform's locks (docs/TRUSTED.md).
//! hv refuses to start on any other host bridge, unless hv.toml's development-only override lets
//! it.

use alloc::vec::Vec;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The I/O port of the legacy PCI configuration mechanism's address register, CONFIG_ADDRESS.
pub const CONFIG_ADDRESS: u16 = 0xcf8;

/// The I/O port of its data register, CONFIG_DATA.
pub const CONFIG_DATA: u16 = 0xcfc;

/// MSR_BIOS_DONE, whose IA_UNTRUSTED (bit 0) keeps the processor's cores from writing the memory
/// map's registers, on the families whose datasheets say so.
pub const MSR_BIOS_DONE: u32 = 0x151;

/// MSR_BIOS_DONE's IA_UNTRUSTED.
pub const IA_UNTRUSTED: u64 = 1;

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
    Ggc,
    Pavpc,
    Dpr,
    MesegMask,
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
/// one bit of `any`, unless `any` is 0. A lock of the memory map's registers (`memory`) also
/// counts as closed when IA_UNTRUSTED is set, on a family that has it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lock {
    pub name: Name,
    pub register: Register,
    pub all: u64,
    pub any: u64,
    pub memory: bool,
}

/// A datasheet family's locks.
pub struct Family {
    /// The locks that firmware must close.
    pub locks: Vec<Lock>,
    /// Whether IA_UNTRUSTED closes the memory map's locks on this family.
    pub ia_untrusted: bool,
}

/// The CONFIG_ADDRESS value that reads the doubleword at `offset` of the host bridge's
/// configuration space: enable (bit 31), bus 0, device 0, function 0, and the offset's doubleword.
pub fn config_address(offset: u8) -> (address: u32)
    ensures
        address == spec::config_address(offset),
{
    0x8000_0000u32 | (offset as u32 & 0xfc)
}

/// Whether `value`, `lock`'s register, closes `lock`, with IA_UNTRUSTED set if `untrusted`. A
/// register that hv couldn't read (`None`), such as an MSR that the processor doesn't have, leaves
/// its lock open.
pub fn closed(lock: &Lock, value: Option<u64>, untrusted: bool) -> (r: bool)
    ensures
        r == spec::closed(*lock, value, untrusted),
{
    match value {
        Some(value) => (untrusted && lock.memory) || (value & lock.all == lock.all && (lock.any == 0
            || value & lock.any != 0)),
        None => false,
    }
}

/// The first of `locks` that `values`, each one's register in order, leaves open, with
/// IA_UNTRUSTED set if `untrusted`; `None` if firmware closed them all.
pub fn first_open(locks: &[Lock], values: &[Option<u64>], untrusted: bool) -> (open: Option<usize>)
    requires
        locks@.len() == values@.len(),
    ensures
        match open {
            Some(i) => {
                &&& i < locks@.len()
                &&& !spec::closed(locks@[i as int], values@[i as int], untrusted)
                &&& forall|j: int|
                    #![trigger locks@[j]]
                    0 <= j < i ==> spec::closed(locks@[j], values@[j], untrusted)
            },
            None => spec::all_closed(locks@, values@, untrusted),
        },
{
    let mut i = 0;
    while i < locks.len()
        invariant
            locks@.len() == values@.len(),
            i <= locks@.len(),
            forall|j: int|
                #![trigger locks@[j]]
                0 <= j < i ==> spec::closed(locks@[j], values@[j], untrusted),
        decreases locks@.len() - i,
    {
        if !closed(&locks[i], values[i], untrusted) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The datasheet family of the host bridge whose PCI vendor and device IDs are `_vendor` and
/// `_device`, if hv knows its locks. hv knows no family yet: the families' table comes with their
/// datasheets' review.
pub fn family(_vendor: u16, _device: u16) -> (family: Option<Family>) {
    None
}

} // verus!
