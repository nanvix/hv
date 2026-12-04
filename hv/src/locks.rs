// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The platform's lock bits at boot (docs/architecture/boot.md, "VT-d first"). hv reads the host
//! bridge's PCI IDs and, if hv-boot knows its datasheet family, the family's locks. It refuses to
//! start if firmware left one open, or if it doesn't know the host bridge, unless hv.toml's
//! development-only override lets it. A lock MSR that the processor doesn't have counts as open.

use alloc::vec::Vec;
use core::fmt;

use hv_abi::boot::UnsafeSettings;
use hv_boot::locks::{
    self, CONFIG_ADDRESS, CONFIG_DATA, IA_UNTRUSTED, MSR_BIOS_DONE, Name, Register,
};
use hv_intrinsics::{msr, port};

use crate::log::{error, info, warning};
use crate::stop;

/// Checks the platform's locks, on the bootstrap processor before the other CPUs start, and before
/// VT-d comes up and the root runs. hv refuses to start if a lock is open, or if it doesn't know
/// the host bridge, unless `unsafe_settings` lets it, with a warning.
pub fn check(unsafe_settings: UnsafeSettings) {
    let unlocked = unsafe_settings.flags & UnsafeSettings::UNLOCKED_PLATFORM != 0;
    if unlocked {
        warning!(
            "hv.toml's unsafe_unlocked_platform is set: hv starts even if firmware left a lock \
             bit open, and the root may then remap memory around hv or write SMM code \
             (development only)"
        );
    }
    let ids = config(0);
    let (vendor, device) = (ids as u16, (ids >> 16) as u16);
    let Some(family) = locks::family(vendor, device) else {
        if !unlocked {
            stop::fatal(|| {
                error!(
                    "hv refuses to start: hv doesn't know the lock bits of host bridge \
                     {vendor:04x}:{device:04x}"
                )
            });
        }
        info!("platform locks: host bridge {vendor:04x}:{device:04x} unknown, so not checked");
        return;
    };
    // SAFETY: hv runs on its IDT, so a RDMSR of an MSR that the processor doesn't have returns
    // `None`, and reading MSR_BIOS_DONE changes nothing.
    let untrusted = family.ia_untrusted
        && unsafe { msr::try_read(MSR_BIOS_DONE) }.is_some_and(|value| value & IA_UNTRUSTED != 0);
    let values: Vec<Option<u64>> = family
        .locks
        .iter()
        .map(|lock| read(lock.register))
        .collect();
    let Some(open) = locks::first_open(&family.locks, &values, untrusted) else {
        info!(
            "platform locks: host bridge {vendor:04x}:{device:04x}, all {} closed",
            family.locks.len()
        );
        return;
    };
    let lock = family.locks[open];
    let reading = Reading(lock.register, values[open]);
    if !unlocked {
        stop::fatal(|| {
            error!(
                "hv refuses to start: firmware left {} open on host bridge \
                 {vendor:04x}:{device:04x}: {reading}",
                name(lock.name)
            )
        });
    }
    warning!(
        "platform locks: firmware left {} open on host bridge {vendor:04x}:{device:04x}: \
         {reading}",
        name(lock.name)
    );
}

/// The doubleword at `offset` of the host bridge's configuration space, through the legacy
/// configuration ports.
fn config(offset: u8) -> u32 {
    // SAFETY: CONFIG_ADDRESS selects a register of the host bridge, which a read of CONFIG_DATA
    // doesn't change. Only the bootstrap processor runs, and nothing else uses the ports
    // meanwhile.
    unsafe {
        port::write_u32(CONFIG_ADDRESS, locks::config_address(offset));
        port::read_u32(CONFIG_DATA)
    }
}

/// The value of a lock's register; `None` if it's an MSR that the processor doesn't have.
fn read(register: Register) -> Option<u64> {
    match register {
        Register::Config(offset) => Some(u64::from(config(offset))),
        // SAFETY: hv runs on its IDT, so a RDMSR of an MSR that the processor doesn't have returns
        // `None`, and reading a lock's MSR changes nothing.
        Register::Msr(index) => unsafe { msr::try_read(index) },
    }
}

/// A lock's register and what hv read from it, for the log.
struct Reading(Register, Option<u64>);

impl fmt::Display for Reading {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Register::Config(offset) => write!(f, "configuration offset {offset:#x}")?,
            Register::Msr(index) => write!(f, "MSR {index:#x}")?,
        }
        match self.1 {
            Some(value) => write!(f, " reads {value:#x}"),
            None => f.write_str(" faults on RDMSR"),
        }
    }
}

/// A lock's register and field, by their names in the datasheets.
fn name(name: Name) -> &'static str {
    match name {
        Name::Ggc => "GGC.GGCLOCK",
        Name::Pavpc => "PAVPC.PAVPLCK",
        Name::Dpr => "DPR.LOCK",
        Name::MesegMask => "MESEG_MASK.MELCK",
        Name::RemapBase => "REMAPBASE.LOCK",
        Name::RemapLimit => "REMAPLIMIT.LOCK",
        Name::Tom => "TOM.LOCK",
        Name::Touud => "TOUUD.LOCK",
        Name::Bdsm => "BDSM.LOCK",
        Name::Bgsm => "BGSM.LOCK",
        Name::Tsegmb => "TSEGMB.LOCK",
        Name::Tolud => "TOLUD.LOCK",
        Name::Smramc => "SMRAMC.D_LCK",
        Name::LtLockMemory => "LT_LOCK_MEMORY",
        Name::SmrrPhysMask => "IA32_SMRR_PHYSMASK's valid range",
    }
}
