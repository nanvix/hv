//! Handing the machine over to hv: the initial page tables, ExitBootServices, and the jump to hv's
//! entry point, in the entry state that `hv_abi::boot` describes.

use core::arch::asm;
use core::convert::Infallible;
use core::{mem, slice};

use hv_abi::boot::{BootInfo, EntryState, MemoryMap, PAGE_SIZE};
use hvloader_core::elf::Image;
use hvloader_core::paging::{self, Builder, LARGE_PAGE_SIZE, LOWER_HALF_END, Table};
use uefi::boot;
use uefi::mem::memory_map::MemoryMap as _;

use crate::error::{Error, Result};
use crate::memory::{Handover, Pages};

const STACK_SIZE: u64 = 64 << 10;

/// The identity map covers at least the first 4 GiB, which hold the local APIC and other MMIO.
const MIN_IDENTITY_END: u64 = 4 << 30;

const CR4_PGE: u64 = 1 << 7;
const CR4_LA57: u64 = 1 << 12;

fn cr4() -> u64 {
    let cr4: u64;
    // SAFETY: reading CR4 has no side effects.
    unsafe { asm!("mov {}, cr4", out(reg) cr4, options(nomem, nostack, preserves_flags)) };
    cr4
}

/// Builds the page tables and the stack that hv starts with, and hands them over. They identity-map
/// memory up to `memory_end`, and map `image`, which is loaded at `image_base`.
pub fn entry_state(
    image: &Image,
    image_base: u64,
    memory_end: u64,
    handover: &mut Handover,
) -> Result<EntryState> {
    if cr4() & CR4_LA57 != 0 {
        return Err(Error::new(
            "the firmware enabled 5-level paging; hv starts with 4 levels",
        ));
    }
    let identity_end = memory_end
        .max(MIN_IDENTITY_END)
        .next_multiple_of(LARGE_PAGE_SIZE);
    if identity_end > LOWER_HALF_END {
        return Err(Error::new("physical memory ends above 128 TiB"));
    }
    let count = paging::table_count(identity_end, image.virt());
    let mut pages = Pages::allocate(count as u64 * PAGE_SIZE)?;
    let base = pages.base();
    // SAFETY: the pages hold `count` zeroed, page-aligned tables, and `pages` lends them out once.
    let tables = unsafe {
        slice::from_raw_parts_mut(pages.as_mut_slice().as_mut_ptr().cast::<Table>(), count)
    };
    let mut builder = Builder::new(tables, base);
    builder.identity_map(identity_end);
    for segment in image.segments() {
        let phys = image_base + (segment.virt.start - image.virt().start);
        builder.map_pages(segment.virt.clone(), phys, segment.writable);
    }
    Ok(EntryState {
        page_tables: handover.add(pages),
        identity_end,
        image_virt: image.virt().start,
        stack: handover.add(Pages::allocate(STACK_SIZE)?),
    })
}

/// Completes `handover`, exits boot services, completes `info` with the final memory map, and
/// enters hv at `entry`.
pub fn enter(mut info: BootInfo, entry: u64, mut handover: Handover) -> Result<Infallible> {
    let record = handover.add(Pages::allocate(size_of::<BootInfo>() as u64)?);
    let record = record.base as *mut BootInfo;
    handover.complete();
    // SAFETY: hvloader keeps no references to protocols or to boot-services data past this point,
    // and it doesn't allocate afterwards.
    let map = unsafe { boot::exit_boot_services(None) };
    let meta = map.meta();
    info.memory_map = MemoryMap {
        base: map.buffer().as_ptr() as u64,
        size: meta.map_size as u64,
        descriptor_size: meta.desc_size as u32,
        descriptor_version: meta.desc_version,
    };
    mem::forget(map);
    // SAFETY: `record` is a page of loader data that only hvloader knows about.
    unsafe { record.write(info) };
    let stack_top = info.entry.stack.base + info.entry.stack.size;
    let cr4 = cr4();
    // SAFETY: the new page tables identity-map this code, the stack, and the record, and map hv's
    // entry point. Boot services are gone, so nothing else runs on this CPU. Loading CR3 keeps the
    // firmware's global translations, so clearing CR4.PGE flushes them first; CR4 then gets the
    // firmware's value back.
    unsafe {
        asm!(
            "cli",
            "cld",
            "mov cr4, {flush}",
            "mov cr3, {page_tables}",
            "mov cr4, {cr4}",
            "mov rsp, {stack}",
            "push 0",
            "jmp {entry}",
            flush = in(reg) cr4 & !CR4_PGE,
            cr4 = in(reg) cr4,
            page_tables = in(reg) info.entry.page_tables.base,
            stack = in(reg) stack_top,
            entry = in(reg) entry,
            in("rdi") record,
            options(noreturn),
        )
    }
}
