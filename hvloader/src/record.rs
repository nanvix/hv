//! `bootinfo.bin` (docs/bare-metal.md): hvloader's record of what hv gets from the firmware and from
//! hvloader, written to the boot's directory right before the hand-over, so that a host can replay
//! hv's boot checks on it. hvloader doesn't write every section yet, so its records end without the
//! end marker: readers then take a section that one lacks as unknown, not as the machine's lack of
//! it.

use hv_abi::boot::BootInfo;
use hv_bm_format::bootinfo::{MemoryMap, Tag, Writer};
use uefi::boot::{self, MemoryType};
use uefi::mem::memory_map::MemoryMap as _;

use crate::console::println;
use crate::error::Context;
use crate::memory::Pages;
use crate::results::Results;

/// The room in a record's buffer for what isn't the memory map or the command line.
const ROOM: usize = 64 << 10;

/// The size of a buffer for a record with a memory map of `map` bytes and a command line of
/// `cmdline` bytes.
pub fn size(map: usize, cmdline: usize) -> u64 {
    (ROOM + map + cmdline) as u64
}

/// What a boot of hv adds to its record: the BootInfo record that hv gets, at its physical address,
/// and the root's command line that it locates, with its NUL.
pub struct Hv<'a> {
    pub address: u64,
    pub info: &'a BootInfo,
    pub cmdline: &'a [u8],
}

/// Writes `bootinfo.bin` to the boot's directory, through `buffer`: the memory map `map` and, on a
/// boot of hv, `hv`'s sections. It logs the sections that `buffer` has no room for, and a file that
/// it can't write; the boot goes on.
pub fn write(results: &mut Results, buffer: &mut [u8], map: &MemoryMap<'_>, hv: Option<&Hv<'_>>) {
    let Ok(mut writer) = Writer::new(buffer) else {
        println!("hvloader: no room for bootinfo.bin");
        return;
    };
    let mut full = false;
    if let Some(hv) = hv {
        full |= writer.boot_info(hv.address, hv.info).is_err();
    }
    full |= writer.memory_map(map).is_err();
    if let Some(hv) = hv {
        full |= (writer.section(Tag::CMDLINE, |payload| payload.put(hv.cmdline))).is_err();
    }
    if full {
        println!("hvloader: bootinfo.bin lacks the sections that its buffer has no room for");
    }
    if let Err(error) = results.write("bootinfo.bin", writer.unfinished()) {
        println!("hvloader: {error}");
    }
}

/// Writes `bootinfo.bin` for a native boot, whose kernel exits boot services itself: the memory map
/// as hvloader reads it here, after loading the kernel and right before writing the record. It
/// lists the map's own buffer, which this frees before the kernel starts, and not what the
/// record's write allocates, so it's a snapshot, not the kernel's map (docs/bare-metal.md).
pub fn write_native(results: &mut Results) {
    let written = boot::memory_map(MemoryType::LOADER_DATA)
        .context("reading the memory map")
        .and_then(|map| {
            let meta = map.meta();
            let mut buffer = Pages::allocate(size(meta.map_size, 0))?;
            let map = MemoryMap {
                descriptor_size: meta.desc_size as u32,
                descriptor_version: meta.desc_version,
                descriptors: &map.buffer()[..meta.map_size],
            };
            write(results, buffer.as_mut_slice(), &map, None);
            Ok(())
        });
    if let Err(error) = written {
        println!("hvloader: bootinfo.bin: {error}");
    }
}
