// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The platform's lock bits at boot (docs/architecture/boot.md, "VT-d first"). hv reads the host
//! bridge's PCI IDs and, if hv-boot's table knows the host bridge, its locks, and checks that SMRR
//! covers TSEG on every CPU. It refuses to start if firmware left a lock open, or if it doesn't
//! know the host bridge, unless hv.toml's development-only override lets it. A lock MSR that the
//! processor doesn't have counts as open.

use alloc::vec::Vec;
use core::fmt;
use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};

use hv_abi::boot::UnsafeSettings;
use hv_boot::locks::table::{self, BASE_BITS, BGSM, LOCKS, TSEGMB};
use hv_boot::locks::{
    self, CONFIG_ADDRESS, CONFIG_DATA, IA32_SMRR_PHYSBASE, IA32_SMRR_PHYSMASK, Name, Register,
};
use hv_intrinsics::{msr, port};

use crate::log::{error, info, warning};
use crate::stop;

/// The bootstrap processor's IA32_SMRR_PHYSBASE and IA32_SMRR_PHYSMASK, once `check` found that
/// their range covers TSEG, which every other CPU must have too. The mask is 0 until then.
static SMRR_BASE: AtomicU64 = AtomicU64::new(0);
static SMRR_PHYSMASK: AtomicU64 = AtomicU64::new(0);

/// Whether hv.toml's override lets hv start on a platform whose locks are open, as `check` found
/// it, for the APs.
static UNLOCKED: AtomicBool = AtomicBool::new(false);

/// The index of the first CPU whose SMRR differs from the bootstrap processor's, if any.
static SMRR_DIFFERS: AtomicU32 = AtomicU32::new(NONE);
const NONE: u32 = u32::MAX;

/// Checks the platform's locks, on the bootstrap processor before the other CPUs start, and before
/// VT-d comes up and the root runs. hv refuses to start if a lock is open, if SMRR doesn't cover
/// TSEG, or if it doesn't know the host bridge, unless `unsafe_settings` lets it, with a warning.
pub fn check(unsafe_settings: UnsafeSettings) {
    let unlocked = unlocked(unsafe_settings);
    UNLOCKED.store(unlocked, Ordering::Relaxed);
    if unlocked {
        warning!(
            "hv.toml's unsafe_unlocked_platform is set: hv starts even if firmware left a lock \
             bit open, and the root may then remap memory around hv or write SMM code \
             (development only)"
        );
    }
    let ids = config(0);
    let (vendor, device) = (ids as u16, (ids >> 16) as u16);
    if !table::known(vendor, device) {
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
    }
    let values: Vec<Option<u64>> = LOCKS.iter().map(|lock| read(lock.register)).collect();
    match locks::first_open(&LOCKS, &values) {
        Some(open) => {
            let lock = LOCKS[open];
            let reading = Reading(lock.register, values[open]);
            refuse(
                unlocked,
                format_args!(
                    "firmware left {} open on host bridge {vendor:04x}:{device:04x}: {reading}",
                    name(lock.name)
                ),
            );
        }
        None => info!(
            "platform locks: host bridge {vendor:04x}:{device:04x}, all {} closed",
            LOCKS.len()
        ),
    }
    smrr(unlocked);
}

/// Checks that SMRR's range covers TSEG, the SMRAM that the host bridge places, and records SMRR
/// for the other CPUs, which `check_cpu` compares with it.
fn smrr(unlocked: bool) {
    let start = u64::from(config(TSEGMB)) & BASE_BITS;
    let end = u64::from(config(BGSM)) & BASE_BITS;
    // SAFETY: hv runs on its IDT, so a RDMSR of an MSR that the processor doesn't have returns
    // `None`, and reading SMRR's MSRs changes nothing.
    let (base, mask) = unsafe {
        (
            msr::try_read(IA32_SMRR_PHYSBASE),
            msr::try_read(IA32_SMRR_PHYSMASK),
        )
    };
    match (base, mask) {
        (Some(base), Some(mask)) if locks::smrr_covers(base, mask, start, end) => {
            SMRR_BASE.store(base, Ordering::Relaxed);
            SMRR_PHYSMASK.store(mask, Ordering::Release);
            info!("platform locks: SMRR covers TSEG, {start:#x} to {end:#x}");
        }
        _ => refuse(
            unlocked,
            format_args!(
                "SMRR (base {base:#x?}, mask {mask:#x?}) doesn't cover TSEG, {start:#x} to {end:#x}"
            ),
        ),
    }
}

/// Checks, on an AP before it comes online, that it has the SMRR that `check` recorded on the
/// bootstrap processor, if it recorded one, and returns whether the AP may come online. An AP whose
/// SMRR differs records it, for `check_cpus` to refuse to start, and stays offline unless hv.toml's
/// override lets it come online: so it never runs a root vCPU, even if it gets here only after
/// `check_cpus` ran.
pub fn check_cpu(index: u32) -> bool {
    let mask = SMRR_PHYSMASK.load(Ordering::Acquire);
    if mask == 0 {
        return true;
    }
    let base = SMRR_BASE.load(Ordering::Relaxed);
    // SAFETY: as in `smrr`, on this AP, which runs on hv's IDT.
    let mine = unsafe {
        (
            msr::try_read(IA32_SMRR_PHYSBASE),
            msr::try_read(IA32_SMRR_PHYSMASK),
        )
    };
    if mine == (Some(base), Some(mask)) {
        return true;
    }
    let _ = SMRR_DIFFERS.compare_exchange(NONE, index, Ordering::AcqRel, Ordering::Acquire);
    UNLOCKED.load(Ordering::Relaxed)
}

/// Refuses to start, on the bootstrap processor once the APs are online, if an AP found that its
/// SMRR isn't the bootstrap processor's, unless `unsafe_settings` lets it, with a warning. Such an
/// AP stays offline either way, unless the override lets it come online.
pub fn check_cpus(unsafe_settings: UnsafeSettings) {
    let index = SMRR_DIFFERS.load(Ordering::Acquire);
    if index != NONE {
        refuse(
            unlocked(unsafe_settings),
            format_args!("CPU {index}'s SMRR differs from the bootstrap processor's"),
        );
    }
}

/// Whether `unsafe_settings` let hv start on a platform whose locks are open.
fn unlocked(unsafe_settings: UnsafeSettings) -> bool {
    unsafe_settings.flags & UnsafeSettings::UNLOCKED_PLATFORM != 0
}

/// Refuses to start, saying `why`, unless hv.toml's override lets hv start (`unlocked`), in which
/// case it logs `why` as a warning.
fn refuse(unlocked: bool, why: fmt::Arguments<'_>) {
    if !unlocked {
        stop::fatal(|| error!("hv refuses to start: {why}"));
    }
    warning!("platform locks: {why}");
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
        Name::BiosDone => "MSR_BIOS_DONE's IA_UNTRUSTED on every thread",
        Name::Ggc => "GGC.GGCLCK",
        Name::Pavpc => "PAVPC.PAVPLCK",
        Name::Dpr => "DPR.LOCK",
        Name::MesegMask => "MESEG_MASK.MELCK",
        Name::Pam0 => "PAM0.LOCK",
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
