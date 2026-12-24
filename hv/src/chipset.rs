// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv keeps from the root on Intel's chipsets, so that the root can't move the PM1 ports, which
//! hv polices (docs/architecture/boot.md, "The PM1 ports' base"): two PCI functions, which hv hides
//! as it hides AMD's IOMMUs, and windows of the memory range of one of them, which the frame table
//! makes hv's. hv-boot's verified `locks::chipset` finds them, and says what each access of hv's to
//! the chipset is. This glue makes the accesses.

use alloc::vec::Vec;
use core::fmt;

use hv_abi::boot::{PAGE_SIZE, UnsafeSettings};
use hv_acpi::mcfg::{Mcfg, McfgAllocation};
use hv_boot::locks::chipset::{self, Access, Firmware, Found, HIDDEN, P2SB};
use hv_boot::locks::{CONFIG_ADDRESS, CONFIG_DATA};
use hv_intrinsics::port;
use hv_iommu::amdvi::pci;
use hv_mm::table::iommu::Unit;

use crate::log::{error, info, warning};
use crate::root::Hiding;
use crate::{locks, memory, stop};

/// The functions that hv hides from the root, for good, as the root's policies read them.
static FUNCTIONS: [u16; 2] = HIDDEN;

/// What hv keeps of the chipset from the root.
pub struct Kept {
    /// The windows of P2SB's memory range, and the ECAM pages of the hidden functions.
    units: Vec<Unit>,
    /// Segment 0's ECAM frame for bus 0, where every function's page is its DeviceID's.
    ecam: u64,
}

impl Kept {
    /// The MMIO that hv keeps from the root, which the frame table makes hv's, so that neither the
    /// root's tables nor the identity domain map it.
    pub fn units(&self) -> &[Unit] {
        &self.units
    }

    /// What hv hides from the root: the two functions, segment 0's ECAM frame for bus 0, and the
    /// frame of all ones, which the root reads at the functions' ECAM pages.
    pub fn hiding(&self) -> Hiding {
        Hiding {
            hidden: &FUNCTIONS,
            ecam: Some(self.ecam),
            ones: Some(memory::ones_frame()),
        }
    }
}

/// Finds what hv keeps of the chipset from the root, on the bootstrap processor before the others
/// start, with P2SB's ECAM page from the firmware's MCFG, `mcfg`, below `identity_end`, the end of
/// the entry identity map. Where the root could still move the PM1 ports, hv refuses to start,
/// unless `unsafe_settings` lets it: then hv keeps nothing, with a warning.
pub fn find(
    mcfg: Option<&[u8]>,
    identity_end: u64,
    unsafe_settings: UnsafeSettings,
) -> Option<Kept> {
    let allocations: Vec<McfgAllocation> = match mcfg.map(Mcfg::parse) {
        Some(Ok(mcfg)) => mcfg.allocations().collect(),
        _ => Vec::new(),
    };
    let page = pci::ecam_page(&allocations, P2SB, identity_end).ok();
    let found = match chipset::find(&mut Registers, page, identity_end) {
        Ok(found) => found,
        Err(refusal) => {
            if !locks::unlocked(unsafe_settings) {
                stop::fatal(|| error!("hv refuses to start: {refusal}"));
            }
            warning!("platform locks: {refusal}");
            return None;
        }
    };
    let ecam = page? / PAGE_SIZE - u64::from(P2SB);
    let windows = found.windows();
    log(&found, &windows);
    let pages = FUNCTIONS.map(|function| Unit {
        base: (ecam + u64::from(function)) * PAGE_SIZE,
        size: 0,
    });
    let units = windows
        .iter()
        .map(|window| Unit {
            base: window.base,
            size: window.order,
        })
        .chain(pages)
        .collect();
    Some(Kept { units, ecam })
}

/// Logs what hv keeps from the root, so that a tester can tell a driver that wants some of it, and
/// what firmware had done about it.
fn log(found: &Found, windows: &[chipset::Window]) {
    info!(
        "chipset {:04x}: hv hides 00:1f.1 (P2SB) and 00:1f.2 (PMC) from the root",
        found.bridge
    );
    // A line for windows that meet.
    let mut runs: Vec<(u64, u64)> = Vec::new();
    for window in windows {
        let end = window.base + (PAGE_SIZE << window.order);
        match runs.last_mut() {
            Some(last) if last.1 == window.base => last.1 = end,
            _ => runs.push((window.base, end)),
        }
    }
    for (start, end) in runs {
        info!("chipset: hv keeps {start:#x}..{end:#x} of P2SB's range from the root");
    }
    let Firmware {
        hid_p2sb,
        hid_pmc,
        masked,
        masks_locked,
        messages_locked,
    } = found.firmware;
    info!(
        "chipset: firmware hid P2SB: {}, hid the PMC: {}, masked the fabric: {}, locked the \
         masks: {}, locked P2SB's messages: {}",
        Answer(hid_p2sb),
        Answer(hid_pmc),
        Answer(masked),
        Answer(masks_locked),
        Answer(messages_locked)
    );
}

/// "yes" or "no".
struct Answer(bool);

impl fmt::Display for Answer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(if self.0 { "yes" } else { "no" })
    }
}

/// The chipset's registers.
struct Registers;

impl Registers {
    /// Selects the doubleword at `offset` of `function`'s configuration space, on bus 0 of segment
    /// 0, for the next access to CONFIG_DATA.
    fn select(function: u16, offset: u16) {
        let address = 0x8000_0000 | u32::from(function) << 8 | u32::from(offset & 0xfc);
        // SAFETY: only the bootstrap processor runs, and nothing else uses the configuration ports
        // meanwhile.
        unsafe { port::write_u32(CONFIG_ADDRESS, address) };
    }
}

impl Access for Registers {
    fn read_ports(&mut self, function: u16, offset: u16) -> u32 {
        Self::select(function, offset);
        // SAFETY: as in `select`. A read of these registers, IDs, the command register, base
        // registers, and P2SBC, changes nothing.
        unsafe { port::read_u32(CONFIG_DATA) }
    }

    fn write_ports(&mut self, function: u16, offset: u16, value: u8) {
        Self::select(function, offset);
        // SAFETY: as in `select`. `chipset::find` writes only the byte that holds P2SB's HIDE, by
        // its precondition, and that bit changes only what a read of P2SB's configuration space
        // gives.
        unsafe { port::write_u8(CONFIG_DATA + (offset & 3), value) };
    }

    fn read_memory(&mut self, address: u64) -> u32 {
        // SAFETY: `chipset::find` reads doublewords below the entry identity map's end, by its
        // precondition: P2SB's IDs and masks at its ECAM page, and DMI's ACPIBA in its memory range,
        // which the MTRRs make uncached. A read of them changes nothing.
        unsafe { core::ptr::read_volatile(address as *const u32) }
    }
}
