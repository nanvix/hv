// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec::Vec;

use hv_abi_verus::boot::{
    BOOT_INFO_MAGIC, BOOT_INFO_VERSION, BootInfo, Console, DEFAULT_PANIC_SECONDS,
    DEFAULT_PARTITIONS, EntryState, FirmwareTables, Framebuffer, HvMemory, LogLevel, MemoryMap,
    PAGE_SIZE, PERSISTENT_LOG_PAGES, PhysRange, PixelFormat, RootPayloads, Settings,
    UnsafeSettings,
};

use super::{BOOT_INFO_SIZE, Error, Frames, Range, covering, validate};
use crate::map::MEMORY_SP;
use crate::testing::{DESCRIPTOR_SIZE, memory_map};

const LIMIT: u64 = 1 << 24;
const IMAGE_VIRT: u64 = 0xffff_ffff_8000_0000;
const IMAGE_SIZE: u64 = 0x3c000;

/// A platform with low RAM, loader data from 1 MiB to 32 MiB holding hv and the payloads, more
/// RAM up to 128 MiB, and an ACPI table above it.
fn platform() -> (BootInfo, Vec<u8>, Vec<u8>) {
    let map = memory_map(&[
        (7, 0, 0x9f),
        (0, 0x9_f000, 0x61),
        (2, 0x10_0000, 0x1f00),
        (7, 0x200_0000, 0x6000),
        (9, 0x800_0000, 0x10),
    ]);
    let range = |base, size| PhysRange { base, size };
    let boot = BootInfo {
        magic: BOOT_INFO_MAGIC,
        version: BOOT_INFO_VERSION,
        size: BOOT_INFO_SIZE,
        console: Console {
            serial_port: 0x3f8,
            panic_seconds: DEFAULT_PANIC_SECONDS,
            log_level: LogLevel::INFO,
        },
        memory_map: MemoryMap {
            base: 0x150_0000,
            size: map.len() as u64,
            descriptor_size: DESCRIPTOR_SIZE,
            descriptor_version: 1,
        },
        firmware: FirmwareTables::default(),
        framebuffer: Framebuffer {
            memory: range(0x8000_0000, 1280 * 800 * 4),
            width: 1280,
            height: 800,
            stride: 1280,
            format: PixelFormat::BGR,
            ..Framebuffer::default()
        },
        hv: HvMemory {
            image: range(0x20_0000, 0x40_0000),
            pool: range(0x100_0000, 0x40_0000),
            ap_trampoline: range(0x9_e000, 0x1000),
            deposit_limit: 0,
            partitions: DEFAULT_PARTITIONS,
            reserved: 0,
            persistent_log: range(0x170_0000, PERSISTENT_LOG_PAGES * PAGE_SIZE),
        },
        entry: EntryState {
            page_tables: range(0x60_0000, 0x4000),
            identity_end: 0x1_0000_0000,
            image_virt: IMAGE_VIRT,
            stack: range(0x70_0000, 0x1_0000),
        },
        root: RootPayloads {
            kernel: range(0x80_0000, 0x1_2345),
            initrd: range(0xa0_0000, 0x20_0000),
            cmdline: range(0xf0_0000, 9),
        },
        unsafe_settings: UnsafeSettings::default(),
        settings: Settings::default(),
    };
    (boot, map, b"console=1\0".to_vec())
}

/// Where the platform's BootInfo record lies.
const BOOT_INFO: u64 = 0x160_0000;

fn check(boot: &BootInfo, map: &[u8], cmdline: &[u8]) -> Result<super::Layout, Error> {
    validate(boot, BOOT_INFO, map, cmdline, LIMIT, IMAGE_VIRT, IMAGE_SIZE)
}

#[test]
fn accepts_a_consistent_record_and_returns_its_frames() {
    let (boot, map, cmdline) = platform();
    let layout = check(&boot, &map, &cmdline).expect("the record is valid");
    assert_eq!(
        layout.image,
        Frames {
            start: 0x200,
            end: 0x600
        }
    );
    assert_eq!(
        layout.trampoline,
        Frames {
            start: 0x9e,
            end: 0x9f
        }
    );
    assert_eq!(
        layout.kernel,
        Frames {
            start: 0x800,
            end: 0x813
        }
    );
    assert_eq!(
        layout.cmdline,
        Frames {
            start: 0xf00,
            end: 0xf01
        }
    );
}

#[test]
fn covers_the_memory_that_the_loader_hands_over() {
    let (mut boot, map, cmdline) = platform();
    // A pool allocation, 8-byte aligned, that straddles a page boundary.
    boot.memory_map.base = 0x150_0f80;
    let layout = check(&boot, &map, &cmdline).expect("the record is valid");
    assert_eq!(
        layout.stack,
        Frames {
            start: 0x700,
            end: 0x710
        }
    );
    assert_eq!(
        layout.boot_info,
        Frames {
            start: 0x1600,
            end: 0x1601
        }
    );
    assert_eq!(
        layout.memory_map,
        Frames {
            start: 0x1500,
            end: 0x1502
        }
    );
    boot.memory_map.base = 0x160_0200;
    assert_eq!(
        check(&boot, &map, &cmdline),
        Err(Error::Overlap(Range::BootInfo, Range::MemoryMap))
    );
    let (mut boot, ..) = platform();
    boot.entry.stack.base = 0x110_0000;
    assert_eq!(
        check(&boot, &map, &cmdline),
        Err(Error::Overlap(Range::Pool, Range::Stack))
    );
    let (mut boot, ..) = platform();
    boot.memory_map.base = 0x800_0000;
    assert_eq!(
        check(&boot, &map, &cmdline),
        Err(Error::NotRam(Range::MemoryMap))
    );
    let (mut boot, ..) = platform();
    boot.memory_map.base = u64::MAX - 8;
    assert_eq!(
        check(&boot, &map, &cmdline),
        Err(Error::Range(Range::MemoryMap))
    );
    // No bytes take no frame, even at an address that isn't on a page.
    let none = Frames {
        start: 0x1500,
        end: 0x1500,
    };
    assert_eq!(covering(0x150_0f80, 0, LIMIT, Range::MemoryMap), Ok(none));
}

#[test]
fn rejects_overlapping_ranges_and_ranges_outside_one_ram_descriptor() {
    let (mut boot, map, cmdline) = platform();
    boot.root.initrd.base = 0x110_0000;
    assert_eq!(
        check(&boot, &map, &cmdline),
        Err(Error::Overlap(Range::Pool, Range::Initrd))
    );
    let (mut boot, ..) = platform();
    boot.hv.pool.base = 0x1f0_0000;
    assert_eq!(
        check(&boot, &map, &cmdline),
        Err(Error::NotRam(Range::Pool))
    );
    let (mut boot, ..) = platform();
    boot.root.kernel.base = 0x800_0000;
    assert_eq!(
        check(&boot, &map, &cmdline),
        Err(Error::NotRam(Range::Kernel))
    );
}

#[test]
fn rejects_misplaced_hv_ranges() {
    let (mut boot, map, cmdline) = platform();
    boot.hv.pool.size = 0x40_0800;
    assert_eq!(check(&boot, &map, &cmdline), Err(Error::Range(Range::Pool)));
    let (mut boot, ..) = platform();
    boot.hv.ap_trampoline.base = 0x10_0000;
    assert_eq!(check(&boot, &map, &cmdline), Err(Error::Trampoline));
    let (mut boot, ..) = platform();
    boot.hv.image.size = 0x1000;
    assert_eq!(check(&boot, &map, &cmdline), Err(Error::Image));
}

#[test]
fn rejects_a_command_line_without_its_nul() {
    let (boot, map, _) = platform();
    assert_eq!(check(&boot, &map, b"console=1x"), Err(Error::Cmdline));
    assert_eq!(check(&boot, &map, b"console=1"), Err(Error::Cmdline));
}

#[test]
fn takes_the_persistent_log_region_or_none() {
    let (mut boot, map, cmdline) = platform();
    let layout = check(&boot, &map, &cmdline).expect("the record is valid");
    assert_eq!(
        layout.persistent_log,
        Frames {
            start: 0x1700,
            end: 0x1711
        }
    );
    boot.hv.persistent_log = PhysRange::default();
    let layout = check(&boot, &map, &cmdline).expect("hv runs without the region");
    assert!(layout.persistent_log.start == layout.persistent_log.end);
}

#[test]
fn rejects_a_misplaced_or_missized_persistent_log_region() {
    let (mut boot, map, cmdline) = platform();
    boot.hv.persistent_log.size -= PAGE_SIZE;
    let error = Err(Error::Range(Range::PersistentLog));
    assert_eq!(check(&boot, &map, &cmdline), error);
    let (mut boot, ..) = platform();
    boot.hv.persistent_log.base += 0x800;
    assert_eq!(check(&boot, &map, &cmdline), error);
    let (mut boot, ..) = platform();
    boot.hv.persistent_log.base = 0x110_0000;
    assert_eq!(
        check(&boot, &map, &cmdline),
        Err(Error::Overlap(Range::Pool, Range::PersistentLog))
    );
    let (mut boot, ..) = platform();
    boot.hv.persistent_log.base = 0x800_0000;
    assert_eq!(
        check(&boot, &map, &cmdline),
        Err(Error::NotRam(Range::PersistentLog))
    );
}

#[test]
fn rejects_framebuffers_in_ram_or_with_invalid_modes() {
    let (mut boot, map, cmdline) = platform();
    boot.framebuffer.memory.base = 0x300_0000;
    assert_eq!(check(&boot, &map, &cmdline), Err(Error::Framebuffer));
    let (mut boot, ..) = platform();
    boot.framebuffer.stride = 1000;
    assert_eq!(check(&boot, &map, &cmdline), Err(Error::Framebuffer));
    let (mut boot, ..) = platform();
    boot.framebuffer.format = PixelFormat::BITMASK;
    boot.framebuffer.red_mask = 0xff_0000;
    boot.framebuffer.green_mask = 0xff00;
    boot.framebuffer.blue_mask = 0xf0f;
    assert_eq!(check(&boot, &map, &cmdline), Err(Error::Framebuffer));
    boot.framebuffer.blue_mask = 0xff;
    assert!(check(&boot, &map, &cmdline).is_ok());
}

#[test]
fn rejects_an_identity_map_that_doesnt_cover_ram() {
    let (mut boot, map, cmdline) = platform();
    boot.entry.identity_end = 0x8000_0000;
    assert_eq!(check(&boot, &map, &cmdline), Err(Error::Identity));
    let (mut boot, mut map, cmdline) = platform();
    map.extend(memory_map(&[(7, 0x1_0000_0000, 0x4_0000)]));
    boot.memory_map.size = map.len() as u64;
    assert_eq!(check(&boot, &map, &cmdline), Err(Error::Identity));
    boot.entry.identity_end = 0x1_4000_0000;
    assert!(check(&boot, &map, &cmdline).is_ok());
}

/// A descriptor of special-purpose memory: conventional memory with `EFI_MEMORY_SP`.
fn special_purpose(start: u64, pages: u64) -> Vec<u8> {
    let mut map = memory_map(&[(7, start, pages)]);
    map[32..40].copy_from_slice(&(0xf | MEMORY_SP).to_le_bytes());
    map
}

#[test]
fn treats_special_purpose_memory_as_ram_for_the_framebuffer_and_the_identity_map() {
    // Linux's drivers can add special-purpose memory to the root's RAM.
    let (mut boot, mut map, cmdline) = platform();
    map.extend(special_purpose(0x8000_0000, 0x400));
    boot.memory_map.size = map.len() as u64;
    assert_eq!(check(&boot, &map, &cmdline), Err(Error::Framebuffer));
    let (mut boot, mut map, cmdline) = platform();
    map.extend(special_purpose(0x1_0000_0000, 0x4_0000));
    boot.memory_map.size = map.len() as u64;
    assert_eq!(check(&boot, &map, &cmdline), Err(Error::Identity));
    boot.entry.identity_end = 0x1_4000_0000;
    assert!(check(&boot, &map, &cmdline).is_ok());
}

#[test]
fn rejects_an_identity_map_past_the_lower_half() {
    let (mut boot, map, cmdline) = platform();
    // A framebuffer at a noncanonical address, which an identity map past the lower half claims.
    boot.framebuffer.memory.base = 0x8000_0000_0000;
    boot.entry.identity_end = 0x8000_0040_0000;
    assert_eq!(check(&boot, &map, &cmdline), Err(Error::Identity));
    boot.entry.identity_end = 0x8000_0000_0000;
    assert_eq!(check(&boot, &map, &cmdline), Err(Error::Identity));
    boot.framebuffer.memory.base = 0x7fff_ffc0_0000;
    assert!(check(&boot, &map, &cmdline).is_ok());
}
