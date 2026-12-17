// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! AMD-Vi at boot (docs/architecture/boot.md, "AMD-Vi first"): hv takes the IOMMUs, the IVMD
//! ranges, and each DeviceID's SysMgt from the IVRS, checks each IOMMU's PCI function through the
//! configuration ports and its ECAM page, and reads where its vIOMMU's MMIO regions lie (`parse`),
//! and, once the frame table has accepted the register windows and those regions, enables the
//! windows that firmware left off and brings every IOMMU up with the root identity domain
//! (`start`). The root then runs over the IOMMUs, which hide their PCI functions from it
//! (`Iommus::hiding`). hv-iommu's verified `ivrs`, `pci`, `viommu`, and `platform` decide; this
//! module reads and writes what they decide over. It also logs what the IOMMUs' event logs report
//! (`log`, `log_faults`).

use alloc::vec::Vec;
use core::fmt;

use hv_abi::boot::{PAGE_SIZE, UnsafeSettings};
use hv_acpi::mcfg::{Mcfg, McfgAllocation};
use hv_boot::locks::{CONFIG_ADDRESS, CONFIG_DATA};
use hv_intrinsics::port;
use hv_iommu::amdvi::dte;
use hv_iommu::amdvi::events::{Log, Report};
use hv_iommu::amdvi::ivrs::{self, Ivrs};
use hv_iommu::amdvi::mmio::Mmio;
use hv_iommu::amdvi::pci::{self, Block, Found};
use hv_iommu::amdvi::platform;
use hv_iommu::amdvi::regs::PERF_OPT_EN;
use hv_iommu::amdvi::start::Resources;
use hv_iommu::amdvi::unit::{Regs, Store};
use hv_iommu::amdvi::viommu::{self, Config};
use hv_iommu::boot::Frames;
use hv_iommu::domain::Domain;
use hv_iommu::mem::VtdMem;
use hv_iommu::refusal;
use hv_mm::table::iommu::{Reserved, Unit, register_bytes};
use hv_mm::table::{FrameTable, Owner};
use hv_paging::mem::{ContiguousAlloc, TableMem};
use vstd::prelude::Ghost;

use crate::log::{error, info, warning};
use crate::ports::iommu::AmdVi;
use crate::root::Hiding;
use crate::vtd::PoolFrames;
use crate::{memory, stop};

/// The most reports that `log_faults` takes at a time: a device that keeps faulting keeps the
/// IOMMUs logging.
const MAX_REPORTS: usize = 64;

/// Runs of contiguous frames from the boot pool, for AMD-Vi's device table: the pool hands each
/// run out once, 4-KByte-aligned, and never takes it back, as it does VT-d's frames.
impl ContiguousAlloc for PoolFrames {
    fn alloc_run(&mut self, n: u64) -> Option<u64> {
        memory::alloc_frames(n)
    }
}

/// The IOMMUs that the IVRS gave, and what hv found of their PCI functions before the frame table.
pub struct Iommus {
    ivrs: Ivrs,
    /// Each IOMMU's capability block, in the order of `ivrs.iommus`.
    found: Vec<Found>,
    /// Each IOMMU's ECAM page, in the same order.
    pages: Vec<u64>,
    /// Whether each IOMMU's function has a vIOMMU block, in the same order.
    viommu: Vec<bool>,
    /// The vIOMMU's regions that firmware enabled, every IOMMU's, as `viommu::units` gives them.
    regions: Vec<Unit>,
    /// Segment 0's ECAM frame for bus 0, which every IOMMU's ECAM page is the DeviceID's page of.
    ecam: u64,
}

impl Iommus {
    /// The MMIO that hv keeps from the root, which the frame table makes hv's: each IOMMU's register
    /// window, each IOMMU function's ECAM page, and the vIOMMU's regions that firmware enabled, so
    /// that neither the root's tables nor the identity domain map them.
    pub fn units(&self) -> Vec<Unit> {
        let pages = self.pages.iter().map(|&page| Unit {
            base: page,
            size: 0,
        });
        (self.ivrs.windows.iter().copied())
            .chain(pages)
            .chain(self.regions.iter().copied())
            .collect()
    }

    /// The memory that the IVMD blocks list, which the frame table reserves.
    pub fn reserved(&self) -> &[Reserved] {
        &self.ivrs.ivmds
    }

    /// Each IOMMU's register window, which hv's page tables map uncached (`vtd::segments`).
    pub fn windows(&self) -> &[Unit] {
        &self.ivrs.windows
    }

    /// What hv hides from the root: the IOMMUs' PCI functions, by DeviceID, whose configuration
    /// space the root's port policy hides; segment 0's ECAM frame for bus 0; and the frame of all
    /// ones, which the root reads at their ECAM pages (docs/architecture/boot.md, "AMD-Vi first").
    /// The functions' list lives for good, as the root's policies read it.
    pub fn hiding(&self) -> Hiding {
        let hidden: Vec<u16> = self
            .ivrs
            .iommus
            .iter()
            .map(|iommu| iommu.device_id)
            .collect();
        Hiding {
            hidden: hidden.leak(),
            ecam: Some(self.ecam),
            ones: Some(memory::ones_frame()),
        }
    }
}

/// Takes the IOMMUs from `table`, the firmware's IVRS, as hv-iommu's verified `ivrs::take`
/// decides: their registers must lie below `identity_end`, on the entry identity map. Then it
/// checks each IOMMU's PCI function before hv builds anything (2a): its capability block through
/// the configuration ports, at an offset that they reach (`pci::check_offset`, `pci::check`), and
/// its ECAM page, from the MCFG `mcfg` (`pci::ecam_page`), which shows the function where firmware
/// locked the block (`pci::same`). Every IOMMU's ECAM page must be its DeviceID's from one frame
/// for bus 0, where the root's tables alias them (`Hiding::aliases`). It reads the function's
/// vIOMMU blocks through the ports too, at the offsets that `viommu::find` walks, and takes the
/// vIOMMU's regions that firmware enabled from `viommu::units`. Stops hv on a refusal.
pub fn parse(table: Option<&[u8]>, mcfg: Option<&[u8]>, identity_end: u64) -> Iommus {
    let ivrs = match ivrs::take(table, identity_end) {
        Ok(ivrs) => ivrs,
        Err(refusal) => stop::fatal(|| error!("{refusal}")),
    };
    let allocations: Vec<McfgAllocation> = match mcfg.map(Mcfg::parse) {
        Some(Ok(mcfg)) => mcfg.allocations().collect(),
        Some(Err(error)) => {
            stop::fatal(|| error!("hv refuses to start: the firmware's MCFG: {error:?}"))
        }
        None => Vec::new(),
    };
    let mut found = Vec::with_capacity(ivrs.iommus.len());
    let mut pages = Vec::with_capacity(ivrs.iommus.len());
    let mut viommu = Vec::with_capacity(ivrs.iommus.len());
    let mut regions = Vec::new();
    for (iommu, window) in ivrs.iommus.iter().zip(&ivrs.windows) {
        let (device_id, offset) = (iommu.device_id, iommu.capability_offset);
        pci::check_offset(device_id, offset).unwrap_or_else(|refusal| refuse(refusal));
        let block = read_block(device_id, offset);
        let state =
            pci::check(device_id, block, iommu.base).unwrap_or_else(|refusal| refuse(refusal));
        let page = pci::ecam_page(&allocations, device_id, identity_end)
            .unwrap_or_else(|refusal| refuse(refusal));
        if state.locked {
            compare(iommu, page);
        }
        let blocks =
            viommu::find(&Ports(device_id), device_id).unwrap_or_else(|refusal| refuse(refusal));
        let kept = viommu::units(device_id, &blocks).unwrap_or_else(|refusal| refuse(refusal));
        info!(
            "AMD IOMMU at DeviceID {device_id:#06x}: registers at {:#x}, {:#x} bytes, ECAM page \
             {page:#x}, {}, {}",
            iommu.base,
            register_bytes(window.size),
            if state.locked {
                "locked by firmware"
            } else {
                "unlocked"
            },
            if blocks.is_empty() {
                "no vIOMMU block"
            } else {
                "with vIOMMU blocks"
            }
        );
        for block in &blocks {
            log_viommu(device_id, block);
        }
        found.push(state);
        pages.push(page);
        viommu.push(!blocks.is_empty());
        regions.extend(kept);
    }
    // `ivrs::take` refuses an IVRS without IOMMUs. Each page is its DeviceID's from the frame for
    // bus 0 of the MCFG allocation that holds its bus (`pci::ecam_page`).
    let first = ivrs.iommus[0].device_id;
    let ecam = pages[0] / PAGE_SIZE - u64::from(first);
    for (iommu, &page) in ivrs.iommus.iter().zip(&pages) {
        if page / PAGE_SIZE != ecam + u64::from(iommu.device_id) {
            stop::fatal(|| {
                error!(
                    "hv refuses to start: the ECAM pages of the IOMMUs at DeviceID {first:#06x} \
                     and {:#06x} lie in MCFG allocations with different bases",
                    iommu.device_id
                )
            });
        }
    }
    Iommus {
        ivrs,
        found,
        pages,
        viommu,
        regions,
        ecam,
    }
}

/// Logs what the vIOMMU block `block` of the IOMMU at `device_id` says: where each of the
/// vIOMMU's regions lies, and whether firmware enabled it, so that a run on hardware records it.
fn log_viommu(device_id: u16, block: &viommu::Block) {
    let state = |enabled: bool| if enabled { "enabled" } else { "disabled" };
    info!(
        "AMD IOMMU at DeviceID {device_id:#06x}: vIOMMU block at {:#x}: Virtual Function MMIO at \
         {:#x}, {}, Virtual Function Control MMIO at {:#x}, {}",
        block.offset,
        block.vf,
        state(block.vf_enabled),
        block.cntl,
        state(block.cntl_enabled)
    );
}

/// The configuration space of the function at the DeviceID that it holds, on segment 0, through
/// the configuration ports, for hv-iommu's `viommu::find`, which reads only doublewords below 100h.
/// Its reads see one configuration space (`Config::word`), as `find`'s proof takes: `parse` walks
/// the list on the bootstrap processor, before hv starts the others or writes the function's
/// registers.
struct Ports(u16);

impl Config for Ports {
    fn read(&self, offset: u16) -> u32 {
        read_config(self.0, offset)
    }
}

/// Enables the register window of each IOMMU whose block firmware left unlocked, once the frame
/// table has accepted the windows (2b): hv writes the IVHD's base, high half first, then the low
/// half with Enable (`pci::enabling`), and refuses a block that doesn't read them back
/// (`pci::check_enabled`). Each block then holds its own base, so hv checks the function's ECAM
/// page against the ports (`pci::same`). Stops hv on a refusal.
fn enable(iommus: &Iommus, unlocked: bool) {
    for ((iommu, state), &page) in iommus
        .ivrs
        .iommus
        .iter()
        .zip(&iommus.found)
        .zip(&iommus.pages)
    {
        if state.locked {
            continue;
        }
        let (device_id, offset) = (iommu.device_id, iommu.capability_offset);
        let (high, low) = pci::enabling(iommu.base);
        write_config(device_id, offset + 8, high);
        write_config(device_id, offset + 4, low);
        let block = read_block(device_id, offset);
        let locked = pci::check_enabled(device_id, block, iommu.base, unlocked)
            .unwrap_or_else(|refusal| refuse(refusal));
        if !locked {
            warning!(
                "the IOMMU at DeviceID {device_id:#06x} reads back Enable clear, so its \
                 capability block stays unlocked: hv.toml's unsafe_unlocked_platform is set \
                 (development only)"
            );
        }
        compare(iommu, page);
    }
}

/// The first frame past those that the identity domain maps, which hv-mm's verified
/// `FrameTable::domain_bound` takes from `table`, hv's frame table, and the IVRS's physical
/// address size (IVinfo's PAsize, bits 14:8) and IVMD ranges.
pub fn bound(iommus: &Iommus, table: &FrameTable) -> u64 {
    let pa_size = (iommus.ivrs.info >> 8) & 0x7f;
    table.domain_bound(u64::from(pa_size), &iommus.ivrs.ivmds)
}

/// Logs what firmware left in the registers of the IOMMU at `device_id` that hv takes as found or
/// clears, before hv writes any of them, so that a run on hardware records it: the control
/// register, whose bit 23, SlfWBdis, the specification names without describing, and which hv
/// keeps as found (`regs::control_on`); and, where the IOMMU has the Performance Optimization
/// Control Register (PerfOptSup), whether PerfOptEn is set, which hv clears (`start::unit`). A
/// window that doesn't decode reads all ones, so it logs PerfOptEn set; `start::check` then
/// refuses the IOMMU.
fn log_firmware(device_id: u16, regs: &Regs<Mmio>) {
    let control = regs.control();
    let perf_opt = if !regs.features().perf_opt_sup {
        "no PerfOptSup"
    } else if regs.perf_opt() & PERF_OPT_EN != 0 {
        "PerfOptEn set"
    } else {
        "PerfOptEn clear"
    };
    info!(
        "AMD IOMMU at DeviceID {device_id:#06x}: firmware left Control at {control:#018x} \
         (SlfWBdis {}), {perf_opt}",
        (control >> 23) & 1
    );
}

/// Brings AMD-Vi up on every IOMMU that `iommus` describe, once `table`, hv's frame table, has
/// accepted their register windows, ECAM pages, and vIOMMU regions: enables the windows that
/// firmware left off (`enable`), where BootInfo's unsafe `settings` may let a block stay unlocked,
/// then brings every IOMMU up, translating with the root identity domain over the frames below the
/// domain's bound (`bound`) that the table doesn't give hv, and that aren't the root's page of all
/// ones, `ones`. It refuses an IOMMU that reports the vIOMMU without a vIOMMU block in its function
/// (`start::check`). The tables, the device table, and the IOMMUs' command buffers, event logs, and
/// completion stores come from the boot pool, which the IOMMUs reach.
pub fn start(
    iommus: &Iommus,
    table: &FrameTable,
    settings: UnsafeSettings,
    ones: Option<u64>,
) -> AmdVi {
    enable(
        iommus,
        settings.flags & UnsafeSettings::UNLOCKED_PLATFORM != 0,
    );
    if let Err(refusal) = refusal::check_clflush(hv_intrinsics::cpu::cpuid(1, 0).edx) {
        stop::fatal(|| error!("{refusal}"));
    }
    // One frame, by its physical address, for the IOMMUs' completion stores: IOMMU `i`'s is its
    // `i`-th word, and `ivrs::take` takes at most `ivrs::MAX_IOMMUS`, as many as the frame holds.
    let Some(words) = memory::alloc_frames(1) else {
        stop::fatal(|| error!("the boot pool can't spare AMD-Vi's completion stores"))
    };
    let mut resources = Vec::with_capacity(iommus.ivrs.iommus.len());
    for (i, (((iommu, window), state), &viommu)) in iommus
        .ivrs
        .iommus
        .iter()
        .zip(&iommus.ivrs.windows)
        .zip(&iommus.found)
        .zip(&iommus.viommu)
        .enumerate()
    {
        let (Some(frame), Some(evt_log)) = (memory::alloc_frames(1), memory::alloc_frames(1))
        else {
            stop::fatal(|| error!("the boot pool can't spare an AMD IOMMU's command buffer"))
        };
        let word = words + 8 * i as u64;
        // SAFETY: the frame comes from the boot pool, identity-mapped write-back for good, and
        // only this IOMMU's command buffer uses it. Flushing is right whether or not the IOMMU
        // snoops, and CPUID reports CLFLUSH (checked above).
        let mut mem = unsafe { VtdMem::new(0, true) };
        mem.adopt(frame);
        // SAFETY: the IOMMU's registers are at its IVHD's base, below the entry identity map's end
        // (`ivrs::take`), where the MTRRs make MMIO uncached, and hv's own page tables map the
        // window at the same addresses, uncached, once they replace the entry tables
        // (`vtd::segments`). Its window decodes there with Enable set, by firmware or by `enable`.
        // Where the platform's override let Enable read back clear, it decodes anyway, as on
        // QEMU, or reads all ones, which `start::check` refuses before any write. The frame table
        // makes the window hv's, so only this IOMMU's driver touches it.
        let regs = Regs::new(unsafe { Mmio::new(iommu.base as usize) }, state.efr_sup);
        log_firmware(iommu.device_id, &regs);
        resources.push(Resources {
            regs,
            window: register_bytes(window.size),
            hat_dis: iommu.hat_dis,
            viommu,
            mem,
            frame,
            // SAFETY: `Log::new`'s four conditions hold.
            // - Write-back: the frame comes from the boot pool, identity-mapped write-back for good.
            // - Its only writer is this IOMMU: the pool hands each frame out once and never takes
            //   it back, `start::unit` points each IOMMU's event log base register at its own log's
            //   frame, and the identity domain leaves hv's frames out, so no device's DMA writes it.
            // - This is the IOMMU's only `Log`: this loop makes one per IOMMU, `Log` isn't `Clone`,
            //   and the IOMMU's `Unit` keeps it.
            // - The head: `start::unit`'s write of the base register puts the head pointer at the
            //   first entry, before hv first reads the log at the end of boot. That write is hv's
            //   only one (`Regs::set_evt_log` requires the IOMMU off), so nothing clears the head
            //   later, and only the log's `take` writes the head pointer, through
            //   `Regs::set_evt_head`, which is private to the driver.
            log: unsafe { Log::new(evt_log as usize, evt_log) },
            // SAFETY: the boot pool is identity-mapped for good, as for `mem`, so `word` maps the
            // word, which is hv's memory for good. Only this IOMMU's COMPLETION_WAITs name it.
            store: unsafe { Store::new(word as usize, word) },
        });
    }
    let bound = bound(iommus, table);
    let hv: Vec<Frames> = table
        .runs(Owner::Hv, bound)
        .iter()
        .map(|run| Frames {
            start: run.start,
            end: run.start + run.pages,
        })
        .collect();
    // SAFETY: as for the command buffers.
    let mem = unsafe { VtdMem::new(0, true) };
    // Every AMD IOMMU walks 2-MByte and 1-GByte pages: they need no capability, unlike VT-d's.
    let Ok(mut domain) = Domain::new(mem, PoolFrames, 3, bound * PAGE_SIZE) else {
        stop::fatal(|| error!("the boot pool can't spare the identity domain's root"))
    };
    let Ok(dev_tab) = domain.take_run(dte::FRAMES) else {
        stop::fatal(|| error!("the boot pool can't spare AMD-Vi's device table"))
    };
    // SAFETY: as for the command buffers. Each IOMMU's completion store is its own, in the boot
    // pool, which hv never takes back, as are its command buffer and event log, outside the
    // tables. The device table's frames are a run that the domain's `PoolFrames` handed out
    // (`take_run`), and the domain's tables take theirs from it too: it hands each frame out
    // once and never takes one back, so they keep them even if AMD-Vi doesn't come up. The
    // registers that hv doesn't program are ghost, so any value serves.
    let started = unsafe {
        platform::start(
            resources,
            domain,
            VtdMem::new(0, true),
            dev_tab,
            &iommus.ivrs.sysmgt,
            &hv,
            ones,
            bound,
            Ghost::assume_new(),
        )
    };
    match started {
        Ok(amdvi) => {
            info!(
                "AMD-Vi: identity domain on every IOMMU ({}), over the frames below {bound:#x} but \
                 hv's {} runs",
                amdvi.count(),
                hv.len()
            );
            amdvi
        }
        Err(platform::Error::Iommu(index, refusal)) => {
            let device_id = iommus.ivrs.iommus[index].device_id;
            stop::fatal(|| {
                error!("hv refuses to start: the IOMMU at DeviceID {device_id:#06x}: {refusal}")
            })
        }
        Err(error) => stop::fatal(|| error!("hv refuses to start: AMD-Vi: {error:?}")),
    }
}

/// Logs a report from an IOMMU's event log (`AmdVi::next_fault`).
pub fn log(fault: platform::Fault) {
    error!("AMD-Vi IOMMU {}: {}", fault.iommu, fault.report);
}

/// Logs the reports of the IOMMUs' event logs, at most `MAX_REPORTS`, moving past each, and
/// returns how many of them were events rather than overflows.
pub fn log_faults(amdvi: &mut AmdVi) -> usize {
    let mut logged = 0;
    for _ in 0..MAX_REPORTS {
        let Some(fault) = amdvi.next_fault() else {
            break;
        };
        if matches!(fault.report, Report::Logged(_)) {
            logged += 1;
        }
        log(fault);
    }
    logged
}

/// Logs `refusal` and stops hv.
fn refuse(refusal: impl fmt::Display) -> ! {
    stop::fatal(|| error!("hv refuses to start: {refusal}"))
}

/// Checks that `page` shows `iommu`'s function: the same vendor and device ID, and the same
/// capability block, read there and through the configuration ports (`pci::same`).
fn compare(iommu: &ivrs::Iommu, page: u64) {
    let (device_id, offset) = (iommu.device_id, iommu.capability_offset);
    let ecam = |at: u16| -> u32 {
        // SAFETY: `pci::ecam_page` put the page on the entry identity map, where the MTRRs make
        // configuration space uncached, and a read of it changes nothing; only the bootstrap
        // processor runs.
        unsafe { core::ptr::read_volatile((page + u64::from(at)) as *const u32) }
    };
    let ecam_block = Block {
        header: ecam(offset),
        base_low: ecam(offset + 4),
        base_high: ecam(offset + 8),
    };
    let ports = read_block(device_id, offset);
    pci::same(
        device_id,
        iommu.base,
        read_config(device_id, 0),
        ports,
        ecam(0),
        ecam_block,
    )
    .unwrap_or_else(|refusal| refuse(refusal));
}

/// The capability block at `offset` of DeviceID `device_id`'s configuration space, through the
/// configuration ports.
fn read_block(device_id: u16, offset: u16) -> Block {
    Block {
        header: read_config(device_id, offset),
        base_low: read_config(device_id, offset + 4),
        base_high: read_config(device_id, offset + 8),
    }
}

/// CONFIG_ADDRESS for the doubleword at `offset` of DeviceID `device_id`'s configuration space on
/// segment 0: enabled (bit 31), with the bus, device, and function in bits 23:8.
fn config_address(device_id: u16, offset: u16) -> u32 {
    0x8000_0000 | (u32::from(device_id) << 8) | (u32::from(offset) & 0xfc)
}

/// The doubleword at `offset` of DeviceID `device_id`'s configuration space.
fn read_config(device_id: u16, offset: u16) -> u32 {
    // SAFETY: CONFIG_ADDRESS selects a register of an IOMMU's function, which a read of
    // CONFIG_DATA doesn't change. Only the bootstrap processor runs, and nothing else uses the
    // ports meanwhile.
    unsafe {
        port::write_u32(CONFIG_ADDRESS, config_address(device_id, offset));
        port::read_u32(CONFIG_DATA)
    }
}

/// Writes `value` to the doubleword at `offset` of DeviceID `device_id`'s configuration space.
fn write_config(device_id: u16, offset: u16, value: u32) {
    // SAFETY: CONFIG_ADDRESS selects a register of the IOMMU's capability block, whose base hv
    // sets to the IVHD's once the frame table has checked the window against the memory map
    // (`enable`). Only the bootstrap processor runs, and nothing else uses the ports meanwhile.
    unsafe {
        port::write_u32(CONFIG_ADDRESS, config_address(device_id, offset));
        port::write_u32(CONFIG_DATA, value);
    }
}
