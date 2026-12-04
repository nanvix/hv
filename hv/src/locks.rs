// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The platform's lock bits at boot (docs/architecture/boot.md, "VT-d first"). hv reads the host
//! bridge's PCI IDs and, if hv-boot knows its datasheet family, the family's locks. It refuses to
//! start if firmware left one open, or if it doesn't know the host bridge, unless hv.toml's
//! development-only override lets it.

use alloc::vec::Vec;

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
    // SAFETY: the family's datasheet has MSR_BIOS_DONE, which a read doesn't change.
    let untrusted = family.ia_untrusted && unsafe { msr::read(MSR_BIOS_DONE) } & IA_UNTRUSTED != 0;
    let values: Vec<u64> = family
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
    let (lock, value) = (family.locks[open], values[open]);
    if !unlocked {
        stop::fatal(|| {
            error!(
                "hv refuses to start: firmware left {} open on host bridge \
                 {vendor:04x}:{device:04x}: {:?} reads {value:#x}",
                name(lock.name),
                lock.register
            )
        });
    }
    warning!(
        "platform locks: firmware left {} open on host bridge {vendor:04x}:{device:04x}: {:?} \
         reads {value:#x}",
        name(lock.name),
        lock.register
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

/// The value of a lock's register.
fn read(register: Register) -> u64 {
    match register {
        Register::Config(offset) => u64::from(config(offset)),
        // SAFETY: the family's datasheet has the MSR, which a read doesn't change.
        Register::Msr(index) => unsafe { msr::read(index) },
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
