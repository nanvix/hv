//! The persistent log region (docs/architecture/crash-diagnostics.md). hvloader claims it at the
//! address that a UEFI variable keeps, so that hv finds the previous boot's log there after a warm
//! reset. It claims the region before any other allocation, since it zeroes every page that it
//! allocates, and it leaves what the region holds, which hv checks before it reads any of it, but
//! for a one-shot `fresh` ([`clear`]).

use core::arch::x86_64::__cpuid;

use hv_abi::boot::{PAGE_SIZE, PERSISTENT_LOG_PAGES};
use hvloader_core::persist;
use uefi::boot::{self, MemoryType};
use uefi::mem::memory_map::MemoryMap as _;
use uefi::runtime::{self, VariableAttributes, VariableVendor};
use uefi::{CStr16, cstr16, guid};

use crate::console::println;
use crate::memory::Allocation;

/// The variable that keeps the region's address.
const NAME: &CStr16 = cstr16!("HvPersistentLog");

/// hv's vendor GUID for its UEFI variables.
const VENDOR: VariableVendor = VariableVendor(guid!("5e36b7e0-4cab-400b-9fdd-97002e8dd456"));

/// Non-volatile, and for boot services only, so that the root can't rewrite it.
const ATTRIBUTES: VariableAttributes =
    VariableAttributes::NON_VOLATILE.union(VariableAttributes::BOOTSERVICE_ACCESS);

/// Claims the region: at the address that the variable keeps, if it's valid and its pages are free,
/// and otherwise as low as it fits above [`persist::FLOOR`], or anywhere, saving the new address for
/// the next boot. `None` if the firmware has no pages for it; hv then keeps its log in memory only.
pub fn claim() -> Option<Allocation> {
    let count = PERSISTENT_LOG_PAGES as usize;
    if let Some(base) = saved() {
        match Allocation::keep(Some(base), count) {
            Ok(region) => {
                println!("hvloader: persistent log region at {base:#x}");
                return Some(region);
            }
            Err(error) => println!(
                "hvloader: the persistent log region at {base:#x} is taken ({error}); the previous boot's log is lost"
            ),
        }
    }
    let low = lowest_free().and_then(|base| Allocation::keep(Some(base), count).ok());
    let region = match low {
        Some(region) => region,
        None => Allocation::keep(None, count)
            .inspect_err(|error| println!("hvloader: no persistent log region ({error})"))
            .ok()?,
    };
    println!(
        "hvloader: persistent log region at {:#x}, new",
        region.base()
    );
    save(region.base());
    Some(region)
}

/// Clears the region's header, for a one-shot `fresh` (docs/bare-metal.md), so that hv starts the
/// region over at its boot 0: it zeroes the header's magic, hvloader's only write to the region.
/// `run` calls it after it has copied the region to the boot's record, if it keeps one, but that
/// copy is best-effort: without `[ladder]`, or after a copy that fails, the previous log is lost
/// uncopied. hv checks the header before it reads any of the region, so it then reads none of the
/// previous log.
pub fn clear(region: &mut Allocation) {
    // SAFETY: the region is this allocation's, mapped while boot services run, page-aligned, and
    // longer than the magic; `&mut` keeps every other reference to it away meanwhile.
    unsafe { region.as_mut_ptr().cast::<u64>().write_volatile(0) };
    println!(
        "hvloader: fresh: the persistent log region's header is cleared, so hv starts it over"
    );
}

/// Where a new region goes: as low as it fits above [`persist::FLOOR`] in the memory that the
/// firmware has free.
fn lowest_free() -> Option<u64> {
    let map = boot::memory_map(MemoryType::LOADER_DATA).ok()?;
    let free = map
        .entries()
        .filter(|range| range.ty == MemoryType::CONVENTIONAL)
        .map(|range| {
            let size = range.page_count.saturating_mul(PAGE_SIZE);
            (range.phys_start, size)
        });
    persist::lowest(free)
}

/// The address that the variable keeps, if it holds a valid one with the expected attributes.
fn saved() -> Option<u64> {
    let mut buffer = [0; 8];
    let (value, attributes) = runtime::get_variable(NAME, &VENDOR, &mut buffer).ok()?;
    let base = persist::decode(value, physical_limit()).filter(|_| attributes == ATTRIBUTES);
    if base.is_none() {
        println!("hvloader: the persistent log region's saved address isn't valid");
    }
    base
}

/// Saves `base` for the next boot. Without room for the variable, or without non-volatile
/// variables at all, the boot goes on, but the next one can't find this boot's log.
fn save(base: u64) {
    let value = persist::encode(base);
    let saved = runtime::set_variable(NAME, &VENDOR, ATTRIBUTES, &value).or_else(|_| {
        // A variable with other attributes can't be rewritten, only deleted and created again.
        let _ = runtime::delete_variable(NAME, &VENDOR);
        runtime::set_variable(NAME, &VENDOR, ATTRIBUTES, &value)
    });
    if let Err(error) = saved {
        println!(
            "hvloader: can't save the persistent log region's address ({}); the next boot won't find this boot's log",
            error.status()
        );
    }
}

/// Where the CPU's physical addresses end: CPUID leaf 8000_0008h's width, or 36 bits without it.
fn physical_limit() -> u64 {
    let width = if __cpuid(0x8000_0000).eax >= 0x8000_0008 {
        __cpuid(0x8000_0008).eax & 0xff
    } else {
        36
    };
    1u64.checked_shl(width).unwrap_or(u64::MAX)
}
