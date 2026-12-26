// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The hv-ctl device's frames (docs/architecture/hv-ctl.md, "Where it appears"): its segment's ECAM
//! range, a 1-MiB-aligned MiB below 4 GiB, and its register window, an 8-KiB-aligned 8 KiB, which
//! hv takes from its boot pool. They're frames of hv's, as the whole pool is, so the root's tables
//! and the identity DMA domain leave them out (T2). The root's e820 map reserves the ECAM range, and
//! leaves the window out (`linux::load`).
//!
//! It's also the device's glue ("How the root's accesses reach the emulation"): the verified model
//! (`hv_partition::hvctl::device::Device`), which hv installs once the root's ACPI view presents it
//! ([`install`]), behind a lock; the root's faults at its ranges, which the run loop hands to
//! [`serve`], which fetches the instruction's bytes and has hv-vp's emulation step decode, serve,
//! and complete the access; the messages that the model sends, IPIs through the x2APIC ICR
//! ([`Ipis`]); and [`raise`], by which hv raises an entry.

use core::sync::atomic::{AtomicU64, Ordering};

use hv_abi::boot::{HVCTL_BYTES, PAGE_SIZE};
use hv_abi::hvctl::MAX_ENTRIES;
use hv_partition::hvctl::device::Device;
use hv_partition::hvctl::message::{Delivery, Ipi};
use hv_partition::root::cpus::RootCpus;
use hv_smp::lock::{TicketLock, Unconstrained};
use hv_smp::x2apic::Icr;
use hv_virt::exit::Exit;
use hv_vp::child::fetch;
use hv_vp::root::{Next, hvctl};
use hv_vp::vps::Paging;

use crate::backend::RootBackend;
use crate::log::{info, warning};
use crate::percpu::MAX_CPUS;
use crate::root::fetch::RootMemory;
use crate::world::Frames as Blocks;
use crate::{apic, memory, sipi};

/// The bytes of the ECAM range, for bus 0, and their alignment.
pub const ECAM_BYTES: u64 = 1 << 20;

/// The bytes of the register window, BAR0, and their alignment.
pub const WINDOW_BYTES: u64 = 8 << 10;

/// Whether the root's ACPI view describes the device, with an MCFG allocation and an SSDT
/// (`linux::load`): hv emulates the device's ECAM range and register window ([`serve`]), and a
/// root-azurelinux run shows Linux probing it, its configuration space and BAR0, without a fault.
pub const PRESENTED: bool = true;

/// The first address past the ECAM range's reach: Linux may ignore an MCFG range above 4 GiB, and
/// with it every other one.
const ECAM_LIMIT: u64 = 1 << 32;

/// The hv-ctl device's addresses, both physical, in hv's boot pool.
#[derive(Clone, Copy, Debug)]
pub struct Frames {
    /// The ECAM range of the device's segment, bus 0: [`ECAM_BYTES`], aligned to them, below 4 GiB.
    pub ecam: u64,
    /// The register window: [`WINDOW_BYTES`], aligned to them.
    pub window: u64,
}

/// Takes the hv-ctl device's frames from the boot pool, for good, both or neither. It runs after the
/// IOMMU's allocations and those of the root's identity tables, its EPT or its NPT, and before the
/// root's ACPI view, which describes the frames. Returns `None`, taking nothing, and logs why, if
/// the pool has less than [`HVCTL_BYTES`] left, which hvloader reserves for them, or no aligned MiB
/// below 4 GiB: hv then presents no device.
pub fn frames() -> Option<Frames> {
    let taken = memory::with_pool(|pool| {
        if pool.left() < HVCTL_BYTES {
            return None;
        }
        let ecam = pool.alloc_below(ECAM_BYTES, ECAM_BYTES, ECAM_LIMIT)?;
        // The ECAM range took less than 2 MiB, alignment included, so more than 16 KiB is left,
        // and the window takes less: it can't fail, which leaves the ECAM range taken alone.
        let window = pool.alloc(WINDOW_BYTES, WINDOW_BYTES)?;
        Some(Frames { ecam, window })
    });
    let Some(frames) = taken else {
        let (start, _) = memory::pool_span();
        let why = if start * PAGE_SIZE >= ECAM_LIMIT {
            "the boot pool lies above 4 GiB"
        } else if memory::available() < HVCTL_BYTES {
            "the boot pool has less than 2 MiB and 16 KiB left"
        } else {
            "the boot pool has no 1-MiB-aligned MiB left below 4 GiB"
        };
        info!("hv presents no hv-ctl device: {why}");
        return None;
    };
    info!(
        "hv-ctl's ECAM range at {:#x}, its register window at {:#x}",
        frames.ecam, frames.window
    );
    Some(frames)
}

/// The device's verified model, once hv installs it ([`install`]), for good. Its ranges never
/// change, and every access to its state takes the lock: the root's vCPUs' accesses ([`serve`]) and
/// hv's raises ([`raise`]).
static DEVICE: TicketLock<Option<Device>, Unconstrained> = TicketLock::new(None);

/// The device's messages that hv dropped since boot: those that the rule refuses, such as one for a
/// destination that isn't a root vCPU's x2APIC ID (hv-ctl.md, "What hv accepts").
static DROPPED: AtomicU64 = AtomicU64::new(0);

/// Installs the device's model at `frames`, with an MSI-X entry for each of the `cpus` processors
/// that the root's MADT lists, once the root's ACPI view presents it (`linux::load`), before any
/// root vCPU runs. `frames` meets the model's placement, since the boot pool aligns each range to
/// its size and hands out each frame once ([`frames`]). Logs, and installs nothing, if `cpus` isn't
/// from 1 to `MAX_ENTRIES`, which the root's x2APIC IDs, each below 255, rule out: the root's
/// accesses to the device then reset the platform, as they did before the glue.
pub fn install(frames: Frames, cpus: usize) {
    let entries = match u16::try_from(cpus) {
        Ok(n) if (1..=MAX_ENTRIES).contains(&n) => n,
        _ => {
            warning!("hv installs no hv-ctl device for {cpus} root processors");
            return;
        }
    };
    let device = Device::new(frames.ecam, frames.window, entries);
    #[cfg(feature = "test-hvctl")]
    let device = raise_all(device, entries);
    let mut guard = DEVICE.lock();
    *guard.get_mut() = Some(device);
    guard.unlock();
}

/// With test-hvctl, raises each of `device`'s `entries` once, at reset, where every entry is
/// masked: each waits in the PBA until the root's driver unmasks it, and then goes to the CPU that
/// the driver aims it at (tests/scenarios/hvctl-raise.toml). It needs no root vCPU, since nothing
/// is sent.
#[cfg(feature = "test-hvctl")]
fn raise_all(mut device: Device, entries: u16) -> Device {
    if let Some(none) = RootCpus::new(&[]) {
        for k in 0..entries {
            device.raise(k, &none, &mut Ipis);
        }
    }
    info!("test-hvctl: hv raised hv-ctl's {entries} entries");
    device
}

/// Serves `exit`, the root vCPU's exit from `block` under backend `K`, if it's an access to the
/// device (`hv_vp::root::hvctl::claims`): hv fetches the bytes at the root's RIP through the root's
/// identity tables ([`RootMemory`]), and the emulation step decodes the MOV, has the model serve
/// it, sending its messages to the root's vCPUs `cpus` ([`Ipis`]), and completes it, or raises #GP
/// (`hv_vp::root::hvctl::access`). Returns what the run loop does next, or `None` for an exit that
/// isn't the device's, or one in 32-bit PAE paging, whose PDPTEs the fetch doesn't read: the root
/// fails, as it does on every other nested fault. The fetch runs outside the lock, since it holds
/// back the CPU's side of the shootdown protocol (`shootdown::withheld`).
pub fn serve<K: RootBackend>(block: &mut K::Block, exit: &Exit, cpus: &RootCpus) -> Option<Next> {
    let Exit::NestedFault { gpa, access, .. } = *exit else {
        return None;
    };
    let guard = DEVICE.lock();
    let claimed = guard
        .get()
        .as_ref()
        .is_some_and(|device| hvctl::claims(device, exit));
    guard.unlock();
    if !claimed || fetch::pae_mode(block) {
        return None;
    }
    // The paging features of the CPUID leaves that the VP directory recorded, at boot, before any
    // root vCPU runs (`world::start`).
    let features = *Paging::new::<K::Block, Blocks<K>>().features();
    let fetched = fetch::fetch(block, &RootMemory::<K::Nested>::default(), &features);
    let bytes = &fetched.bytes[..fetched.len];
    let mut guard = DEVICE.lock();
    let next = guard
        .get_mut()
        .as_mut()
        .map(|device| hvctl::access(block, gpa, access.write, bytes, device, cpus, &mut Ipis));
    guard.unlock();
    next
}

/// Raises the device's entry `k` (`Device::raise`), if hv installed the device, sending what waits
/// to the root's vCPUs under backend `K`.
#[allow(
    dead_code,
    reason = "hv raises entries once the vLAPIC's wake-ups land, which hv-ctl.md describes"
)]
pub fn raise<K: RootBackend>(k: u16) {
    let mut ids = [None; MAX_CPUS];
    let cpus = sipi::root_cpus::<K>(&mut ids);
    let mut guard = DEVICE.lock();
    if let Some(device) = guard.get_mut().as_mut() {
        device.raise(k, &cpus, &mut Ipis);
    }
    guard.unlock();
}

/// hv's delivery of the device's messages (`Delivery`): a fixed IPI through the x2APIC ICR, in
/// physical destination mode, as hv's kicks send theirs, for each message that the model sends, and
/// a count in [`DROPPED`] for each that it drops, which hv logs at each power of two.
pub struct Ipis;

impl Delivery for Ipis {
    fn deliver(&mut self, ipi: Option<Ipi>) {
        match ipi {
            Some(ipi) => apic::send(Icr::fixed(ipi.destination, ipi.vector)),
            None => {
                let dropped = DROPPED.fetch_add(1, Ordering::Relaxed).wrapping_add(1);
                if dropped.is_power_of_two() {
                    warning!("hv-ctl dropped {dropped} messages that it refuses to send");
                }
            }
        }
    }
}
