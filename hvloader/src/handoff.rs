//! Handing the machine over to hv: the initial page tables, the boot's record, ExitBootServices, and
//! the jump to hv's entry point, in the entry state that `hv_abi::boot` describes.

use core::arch::asm;
use core::convert::Infallible;
use core::{ptr, slice};

use hv_abi::boot::{BootInfo, EntryState, MemoryMap, PAGE_SIZE};
use hv_bm_format::bootinfo;
use hvloader_core::elf::Image;
use hvloader_core::paging::{self, Builder, LARGE_PAGE_SIZE, LOWER_HALF_END, Table};
use hvloader_core::record::digest;
use uefi::runtime::{self, ResetType};
use uefi::{Status, StatusExt, boot, table};
use uefi_raw::table::boot::BootServices;

use crate::console::println;
use crate::error::{Context, Error, Result};
use crate::memory::{Handover, Pages};
use crate::record;
use crate::results::Results;

const STACK_SIZE: u64 = 64 << 10;

/// The identity map covers at least the first 4 GiB, which hold the local APIC and other MMIO.
const MIN_IDENTITY_END: u64 = 4 << 30;

/// The memory map's pages have room for this many descriptors more than the map had before
/// hvloader allocated them: allocations split free ranges, theirs and the record's buffer's among
/// them, and so may the record's write.
const MAP_SLACK: usize = 32;

/// How many times hvloader writes the boot's record at most once it has armed the watchdog, after
/// the write before: it writes it again while a write changes the memory map's descriptors, so
/// that the record shows the map that hv gets.
const RECORD_WRITES: usize = 3;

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

/// Completes `handover`, records the boot in `bootinfo.bin` if there's a boot's directory, exits
/// boot services, completes `info` with the final memory map, and enters hv at `entry`.
pub fn enter(
    mut info: BootInfo,
    entry: u64,
    mut handover: Handover,
    results: Option<&mut Results>,
) -> Result<Infallible> {
    let address = handover
        .add(Pages::allocate(size_of::<BootInfo>() as u64)?)
        .base;
    // The map's pages and the record's buffer come before the map, which then describes them.
    let (_, before) = read_map(&mut []);
    let mut map_pages = Pages::allocate((before.size + MAP_SLACK * before.descriptor_size) as u64)?;
    let map_buffer: *mut [u8] = map_pages.as_mut_slice();
    let base = handover.add(map_pages).base;
    // SAFETY: the hand-over keeps the pages allocated, and nothing else references them.
    let map_buffer = unsafe { &mut *map_buffer };
    let cmdline = info.root.cmdline;
    // Without its buffer, the boot has no record, but goes on, as when the record's write fails.
    let mut ladder = results.map(|results| {
        let size = record::size(map_buffer.len(), cmdline.size as usize + 1);
        let pages = Pages::allocate(size)
            .inspect_err(|error| println!("hvloader: no buffer for bootinfo.bin ({error})"))
            .ok();
        (results, pages)
    });
    let (status, mut map) = read_map(map_buffer);
    status.to_result().context("reading the memory map")?;
    handover.complete();
    info.memory_map = map.locate(base);
    if let Some((results, record_pages)) = &mut ladder {
        // An unattended stick never hands over without the watchdog. hvloader writes the record
        // before it arms it, so that a boot that dies arming it still leaves one, then again with
        // the watchdog as armed (section 12), whether or not that succeeded.
        let mut armed = None;
        if let Some(record_pages) = record_pages {
            // SAFETY: the command line's pages are the hand-over's, and hold its bytes and a NUL.
            let cmdline = unsafe {
                slice::from_raw_parts(cmdline.base as *const u8, cmdline.size as usize + 1)
            };
            // Writing the record may change the map, as the firmware's file system allocates, and
            // ExitBootServices takes only the map's latest key. So hvloader reads the map again
            // after each write: where only its key moved, as when the file system freed what it
            // allocated, the record still shows it; else hvloader writes the record again. Write 0
            // is the one before arming.
            for write in 0..=RECORD_WRITES {
                if write == 1 {
                    armed = Some(results.watchdog.arm());
                }
                let written = digest(&map_buffer[..map.size]);
                let descriptors = bootinfo::MemoryMap {
                    descriptor_size: map.descriptor_size as u32,
                    descriptor_version: map.descriptor_version,
                    descriptors: &map_buffer[..map.size],
                };
                let hv = record::Hv {
                    address,
                    info: &info,
                    cmdline,
                };
                record::write(
                    results,
                    record_pages.as_mut_slice(),
                    &descriptors,
                    info.firmware.acpi_rsdp,
                    Some(&hv),
                );
                let (status, again) = read_map(map_buffer);
                if status.is_error() {
                    // The write before arming still gets the one after it, with the watchdog as
                    // armed (section 12), on the map that hvloader last read; a later failure keeps
                    // the record as written.
                    if write == 0 {
                        continue;
                    }
                    break;
                }
                let same = again.size == map.size && digest(&map_buffer[..again.size]) == written;
                map = again;
                info.memory_map = map.locate(base);
                if write == 0 {
                    continue;
                }
                if same {
                    break;
                }
                if write == RECORD_WRITES {
                    println!(
                        "hvloader: bootinfo.bin's memory map isn't hv's: each write changed it"
                    );
                } else {
                    println!(
                        "hvloader: writing bootinfo.bin changed the memory map, so it's written again"
                    );
                }
            }
        }
        if let Err(error) = armed.unwrap_or_else(|| results.watchdog.arm()) {
            crate::power_off(
                &error,
                "hvloader can't arm the platform's watchdog",
                Some(results),
            );
        }
    }
    // ExitBootServices fails if the map changed after hvloader last read it, which the firmware may
    // do on its own. hvloader then reads it again and retries once, as the firmware allows, with a
    // map that the record doesn't show (docs/bare-metal.md).
    let mut status = exit_boot_services(map.key);
    if status.is_error() {
        (status, map) = read_map(map_buffer);
        if status.is_success() {
            status = exit_boot_services(map.key);
        }
    }
    if status.is_error() {
        // The firmware may have shut boot services down in part, so hvloader can't go back to it.
        runtime::reset(ResetType::COLD, status, None);
    }
    info.memory_map = map.locate(base);
    let boot_info = address as *mut BootInfo;
    // SAFETY: `boot_info` is a page of loader data that only hvloader knows about.
    unsafe { boot_info.write(info) };
    let stack_top = info.entry.stack.base + info.entry.stack.size;
    let cr4 = cr4();
    // SAFETY: the new page tables identity-map this code, the stack, and BootInfo, and map hv's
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
            in("rdi") boot_info,
            options(noreturn),
        )
    }
}

/// A memory map that GetMemoryMap wrote: its size, its key, and its descriptors' size and version.
struct Map {
    size: usize,
    key: usize,
    descriptor_size: usize,
    descriptor_version: u32,
}

impl Map {
    /// The map, for BootInfo, in the buffer at `base`.
    fn locate(&self, base: u64) -> MemoryMap {
        MemoryMap {
            base,
            size: self.size as u64,
            descriptor_size: self.descriptor_size as u32,
            descriptor_version: self.descriptor_version,
        }
    }
}

/// The firmware's boot services.
fn boot_services() -> &'static BootServices {
    let system = table::system_table_raw().expect("hvloader runs with UEFI's system table");
    // SAFETY: the system table and its boot services stay valid until ExitBootServices succeeds,
    // after which hvloader calls no boot service.
    unsafe { &*system.as_ref().boot_services }
}

/// Reads the memory map into `buffer`. With an empty `buffer`, it fails, but gets the map's size
/// and its descriptors' size.
fn read_map(buffer: &mut [u8]) -> (Status, Map) {
    let mut map = Map {
        size: buffer.len(),
        key: 0,
        descriptor_size: 0,
        descriptor_version: 0,
    };
    let descriptors = if buffer.is_empty() {
        ptr::null_mut()
    } else {
        buffer.as_mut_ptr().cast()
    };
    // SAFETY: the firmware writes at most `map.size` bytes at `descriptors`, which are page-aligned,
    // and the other pointers are to `map`'s fields.
    let status = unsafe {
        (boot_services().get_memory_map)(
            &mut map.size,
            descriptors,
            &mut map.key,
            &mut map.descriptor_size,
            &mut map.descriptor_version,
        )
    };
    (status, map)
}

/// Exits boot services with the map of `key`.
fn exit_boot_services(key: usize) -> Status {
    // SAFETY: hvloader keeps no references to protocols or to boot-services data past this point.
    // Afterwards, it calls only GetMemoryMap and ExitBootServices, as the firmware allows after a
    // failure, and no boot service once one succeeds.
    unsafe { (boot_services().exit_boot_services)(boot::image_handle().as_ptr(), key) }
}
