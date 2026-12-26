// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The platform's lock bits at boot (docs/architecture/boot.md, "VT-d first"). hv reads the host
//! bridge's PCI IDs and, if hv-boot's table knows the host bridge, its locks, and checks that SMRR
//! covers TSEG on every CPU. It refuses to start if firmware left a lock open, or if it doesn't
//! know the host bridge, unless hv.toml's development-only override lets it. A lock MSR that the
//! processor doesn't have counts as open. hv also refuses to start, under the same override, where
//! firmware left on a feature with which a CPU writes memory by itself, unless the firmware vouches
//! for its SMI handlers in its WSMT, and unless it locked the chipset's switch for SMIs, which hv tries
//! to move.

use alloc::vec::Vec;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use hv_abi::boot::UnsafeSettings;
use hv_acpi::wsmt::{self, Wsmt};
use hv_boot::locks::smi::{self, SmiEn};
use hv_boot::locks::table::{self, BGSM, LOCKS, TSEGMB};
use hv_boot::locks::units::HOST_BRIDGE;
use hv_boot::locks::writers::WRITERS;
use hv_boot::locks::{
    self, CONFIG_ADDRESS, CONFIG_DATA, IA32_SMRR_PHYSBASE, IA32_SMRR_PHYSMASK, Refusal, Refused,
    Register,
};
use hv_intrinsics::{cpu, msr, port};
use hv_smp::lock::{TicketLock, Unconstrained};

use crate::log::{error, info, warning};
use crate::stop;

/// The bootstrap processor's IA32_SMRR_PHYSBASE and IA32_SMRR_PHYSMASK, once `check` found that
/// their range covers TSEG, which every other CPU must have too. The mask is 0 until then.
static SMRR_BASE: AtomicU64 = AtomicU64::new(0);
static SMRR_PHYSMASK: AtomicU64 = AtomicU64::new(0);

/// Whether hv.toml's override lets hv start on a platform whose locks are open, as `check` found
/// it, for the APs.
static UNLOCKED: AtomicBool = AtomicBool::new(false);

/// The first refusal that an AP found of itself (`check_cpu`), if any.
static AP_REFUSAL: TicketLock<Option<Refusal>, Unconstrained> = TicketLock::new(None);

/// Checks the platform's locks, on the bootstrap processor before the other CPUs start, and before
/// VT-d comes up and the root runs. hv refuses to start if a lock is open, if SMRR doesn't cover
/// TSEG, or if it doesn't know the host bridge, unless `unsafe_settings` lets it, with a warning.
/// The same goes for a feature that firmware left on, with which the bootstrap processor writes
/// memory by itself.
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
    match locks::check_writers(0, &writers()) {
        Ok(()) => info!(
            "platform locks: Processor Trace, hardware feedback, PEBS, and Remote Action Requests \
             are off"
        ),
        Err(refusal) => refuse(unlocked, refusal),
    }
    let (vendor, device) = host_bridge();
    if let Err(refusal) = locks::check_known(vendor, device) {
        if !unlocked {
            stop::fatal(|| error!("{}", Refused(refusal)));
        }
        info!("platform locks: host bridge {vendor:04x}:{device:04x} unknown, so not checked");
        return;
    }
    let values: Vec<Option<u64>> = LOCKS.iter().map(|lock| read(lock.register)).collect();
    match locks::check_closed(vendor, device, &values) {
        Ok(()) => info!(
            "platform locks: host bridge {vendor:04x}:{device:04x}, all {} closed",
            LOCKS.len()
        ),
        Err(refusal) => refuse(unlocked, refusal),
    }
    smrr(unlocked);
}

/// Checks that SMRR's range covers TSEG, the SMRAM that the host bridge places, and records SMRR
/// for the other CPUs, which `check_cpu` compares with it.
fn smrr(unlocked: bool) {
    let (tsegmb, bgsm) = (config(HOST_BRIDGE, TSEGMB), config(HOST_BRIDGE, BGSM));
    // SAFETY: hv runs on its IDT, so a RDMSR of an MSR that the processor doesn't have returns
    // `None`, and reading SMRR's MSRs changes nothing.
    let (base, mask) = unsafe {
        (
            msr::try_read(IA32_SMRR_PHYSBASE),
            msr::try_read(IA32_SMRR_PHYSMASK),
        )
    };
    match locks::check_smrr(base, mask, tsegmb, bgsm) {
        Ok((base, mask)) => {
            SMRR_BASE.store(base, Ordering::Relaxed);
            SMRR_PHYSMASK.store(mask, Ordering::Release);
            let (start, end) = locks::tseg(tsegmb, bgsm);
            info!("platform locks: SMRR covers TSEG, {start:#x} to {end:#x}");
        }
        Err(refusal) => refuse(unlocked, refusal),
    }
}

/// Checks that the firmware vouches for its SMI handlers, which run above hv and which the root
/// calls: that it lists a WSMT, `wsmt`, with every flag that hv needs (docs/threat-model.md). hv
/// refuses to start otherwise, unless `unsafe_settings` lets it, with a warning.
pub fn check_smm(wsmt: Option<Wsmt>, unsafe_settings: UnsafeSettings) {
    match wsmt::check(wsmt) {
        Ok(()) => info!("platform locks: the firmware's WSMT vouches for its SMI handlers"),
        Err(refusal) if unlocked(unsafe_settings) => warning!("platform locks: {refusal}"),
        Err(refusal) => stop::fatal(|| error!("{}", wsmt::Refused(refusal))),
    }
}

/// Checks that the firmware locked the chipset's switch for SMIs, which hv finds from PM1a's control
/// register, at port `pm1a`: hv tries to move it (`hv_boot::locks::smi`), and refuses to start if it
/// moves, or if hv doesn't find it, unless `unsafe_settings` lets it, with a warning. Beside a host
/// bridge whose chipset hv-boot's table doesn't know, on which hv starts only with that override, it
/// leaves the switch alone. The bootstrap processor calls this before the other CPUs start.
pub fn check_smi_switch(pm1a: Option<u16>, unsafe_settings: UnsafeSettings) {
    let (vendor, device) = host_bridge();
    if !table::has_smi_switch(vendor, device) {
        info!("platform locks: the chipset's switch for SMIs unknown, so not checked");
        return;
    }
    let port = pm1a.and_then(smi::port);
    match port.and_then(|port| smi::is_locked(&mut Port(port))) {
        Some(true) => info!("platform locks: the chipset's switch for SMIs locked"),
        Some(false) => refuse(unlocked(unsafe_settings), Refusal::SmiSwitch { port }),
        None => refuse(unlocked(unsafe_settings), Refusal::SmiSwitch { port: None }),
    }
}

/// SMI_EN, at its port on a chipset that hv-boot's table knows.
struct Port(u16);

impl SmiEn for Port {
    fn read(&mut self) -> u32 {
        // SAFETY: reading SMI_EN changes nothing.
        unsafe { port::read_u32(self.0) }
    }

    fn write(&mut self, value: u32) {
        // SAFETY: SMI_EN's bits only choose which events raise SMIs, for the firmware's handler, and
        // hv's memory and running state don't depend on one. `value` clears the two bits that do
        // something when written (`SmiEn::write`'s precondition).
        unsafe { port::write_u32(self.0, value) };
    }
}

/// Checks, on an AP before it enters VMX operation and comes online, that it has the bootstrap
/// processor's SMRR (`same_smrr`), and no feature on with which it writes memory by itself, and
/// returns whether the AP may come online. An AP that fails records why, for `check_cpus` to refuse
/// to start, and stays offline unless hv.toml's override lets it come online: so it never runs a
/// root vCPU, even if it gets here only after `check_cpus` ran.
pub fn check_cpu(index: u32) -> bool {
    let checked = same_smrr(index).and_then(|()| locks::check_writers(index, &writers()));
    let Err(refusal) = checked else {
        return true;
    };
    let mut first = AP_REFUSAL.lock();
    first.get_mut().get_or_insert(refusal);
    first.unlock();
    UNLOCKED.load(Ordering::Relaxed)
}

/// Checks that this AP, whose index is `index`, has the SMRR that `check` recorded on the bootstrap
/// processor, if it recorded one.
fn same_smrr(index: u32) -> Result<(), Refusal> {
    let mask = SMRR_PHYSMASK.load(Ordering::Acquire);
    if mask == 0 {
        return Ok(());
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
        Ok(())
    } else {
        Err(Refusal::CpuSmrr { index })
    }
}

/// What the MSRs of `WRITERS` read on this CPU, in order: `None` where CPUID says that the processor
/// doesn't have the feature, or where it doesn't have the MSR.
fn writers() -> [Option<u64>; WRITERS.len()] {
    let max = cpu::cpuid(0, 0).eax;
    WRITERS.map(|writer| {
        let leaf = cpu::cpuid(writer.leaf, 0);
        let may_have = locks::may_have(&writer, max, &[leaf.eax, leaf.ebx, leaf.ecx, leaf.edx]);
        // SAFETY: hv runs on its IDT, so a RDMSR of an MSR that the processor doesn't have returns
        // `None`, and reading what turns a feature on changes nothing.
        may_have
            .then(|| unsafe { msr::try_read(writer.msr) })
            .flatten()
    })
}

/// Refuses to start, on the bootstrap processor once the APs are online, if an AP failed
/// `check_cpu`, unless `unsafe_settings` lets it, with a warning. Such an AP stays offline either
/// way, unless the override lets it come online.
pub fn check_cpus(unsafe_settings: UnsafeSettings) {
    let first = AP_REFUSAL.lock();
    let refusal = *first.get();
    first.unlock();
    if let Some(refusal) = refusal {
        refuse(unlocked(unsafe_settings), refusal);
    }
}

/// Whether `unsafe_settings` let hv start whatever firmware left.
fn unlocked(unsafe_settings: UnsafeSettings) -> bool {
    unsafe_settings.flags & UnsafeSettings::UNLOCKED_PLATFORM != 0
}

/// Refuses to start, saying why (`refusal`), unless hv.toml's override lets hv start (`unlocked`),
/// in which case it logs why as a warning.
fn refuse(unlocked: bool, refusal: Refusal) {
    if !unlocked {
        stop::fatal(|| error!("{}", Refused(refusal)));
    }
    warning!("platform locks: {refusal}");
}

/// Whether hv knows the host bridge, and so its locks and its VT-d units.
pub fn known() -> bool {
    let (vendor, device) = host_bridge();
    locks::check_known(vendor, device).is_ok()
}

/// The host bridge's PCI vendor and device IDs.
fn host_bridge() -> (u16, u16) {
    let ids = config(HOST_BRIDGE, 0);
    (ids as u16, (ids >> 16) as u16)
}

/// The doubleword at `offset` of the configuration space of `function`, on bus 0, through the
/// legacy configuration ports. Only boot reads it, on the bootstrap processor.
pub fn config(function: u8, offset: u8) -> u32 {
    // SAFETY: CONFIG_ADDRESS selects a register of the function, the host bridge or a device of the
    // processor's, which a read of CONFIG_DATA doesn't change. Only the bootstrap processor runs,
    // and nothing else uses the ports meanwhile.
    unsafe {
        port::write_u32(CONFIG_ADDRESS, locks::config_address(function, offset));
        port::read_u32(CONFIG_DATA)
    }
}

/// The value of a lock's register; `None` if it's an MSR that the processor doesn't have.
fn read(register: Register) -> Option<u64> {
    match register {
        Register::Config(offset) => Some(u64::from(config(HOST_BRIDGE, offset))),
        // SAFETY: hv runs on its IDT, so a RDMSR of an MSR that the processor doesn't have returns
        // `None`, and reading a lock's MSR changes nothing.
        Register::Msr(index) => unsafe { msr::try_read(index) },
    }
}
