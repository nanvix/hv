// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec::Vec;

use super::{END_4G, Error, Layout, Loaded, plan};
use crate::linux::header::{SetupHeader, XLF_KERNEL_64};
use crate::linux::place::Span;

const MIB: u64 = 1 << 20;

const GIB: u64 = 1 << 30;

/// The Azure Linux 4 kernel's header facts.
const INIT_SIZE: u64 = 0x3ea_9000;

fn header(xloadflags: u16, kernel_alignment: u64) -> SetupHeader {
    SetupHeader {
        code_offset: 0x5000,
        code_size: 0xf9_d200,
        header_end: 0x26c,
        version: 0x020f,
        xloadflags,
        kernel_alignment,
        pref_address: 16 * MIB,
        init_size: INIT_SIZE,
        cmdline_size: 0x7ff,
        initrd_addr_max: 0x7fff_ffff,
    }
}

fn azl4() -> SetupHeader {
    header(0x7f, 2 * MIB)
}

fn below_4g() -> SetupHeader {
    header(XLF_KERNEL_64, 2 * MIB)
}

fn span(start: u64, size: u64) -> Span {
    Span {
        start,
        end: start + size,
    }
}

/// Payloads where UEFI's top-down allocator tends to put them.
fn loaded(initrd: Span) -> Loaded {
    Loaded {
        kernel: span(1536 * MIB, 16 * MIB),
        initrd,
        cmdline: span(1700 * MIB, 0x1000),
    }
}

const BOOT: u64 = 0x5000;

const FIRMWARE: u64 = 0x3000;

#[test]
fn loads_the_kernel_at_its_preferred_address() {
    let free = [span(0, 0x9_f000), span(MIB, 2 * GIB - MIB)];
    let initrd = span(1600 * MIB, 32 * MIB);
    assert_eq!(
        plan(&azl4(), &free, loaded(initrd), BOOT, FIRMWARE),
        Ok(Layout {
            kernel: span(16 * MIB, INIT_SIZE),
            initrd,
            boot: span(MIB, BOOT),
            firmware: span(MIB + BOOT, FIRMWARE),
        })
    );
}

#[test]
fn loads_the_kernel_elsewhere_when_its_preferred_address_is_taken() {
    let free = [span(MIB, 2 * GIB - MIB)];
    let loaded = Loaded {
        kernel: span(16 * MIB, 16 * MIB),
        ..loaded(span(0, 0))
    };
    let layout = plan(&azl4(), &free, loaded, BOOT, FIRMWARE).unwrap();
    assert_eq!(layout.kernel, span(32 * MIB, INIT_SIZE));
    let free = [span(MIB, 19 * MIB), span(36 * MIB + 1, GIB)];
    let layout = plan(&azl4(), &free, loaded, BOOT, FIRMWARE).unwrap();
    assert_eq!(layout.kernel, span(38 * MIB, INIT_SIZE));
    let layout = plan(&header(0x3b, 16 * MIB), &free, loaded, BOOT, FIRMWARE).unwrap();
    assert_eq!(layout.kernel, span(48 * MIB, INIT_SIZE));
}

#[test]
fn copies_an_initrd_that_the_kernel_cannot_reach() {
    let free = [span(MIB, GIB - MIB), span(4 * GIB, 4 * GIB)];
    let high = span(5 * GIB, 512 * MIB);
    let layout = plan(&azl4(), &free, loaded(high), BOOT, FIRMWARE).unwrap();
    assert_eq!(layout.initrd, high);
    let layout = plan(&below_4g(), &free, loaded(high), BOOT, FIRMWARE).unwrap();
    assert_eq!(layout.initrd, span(16 * MIB + INIT_SIZE, 512 * MIB));
    assert_eq!(layout.boot, span(MIB, BOOT));
    let large = span(5 * GIB, GIB);
    assert_eq!(
        plan(&below_4g(), &free, loaded(large), BOOT, FIRMWARE),
        Err(Error::Initrd)
    );
    let low = span(0x8_0000, MIB);
    let layout = plan(&azl4(), &free, loaded(low), BOOT, FIRMWARE).unwrap();
    assert_eq!(layout.initrd, span(MIB + MIB / 2, MIB));
}

#[test]
fn keeps_the_kernel_below_4g_unless_it_can_load_above() {
    let free = [span(MIB, 7 * MIB), span(4 * GIB, 4 * GIB)];
    assert_eq!(
        plan(&below_4g(), &free, loaded(span(0, 0)), BOOT, FIRMWARE),
        Err(Error::Kernel)
    );
    let layout = plan(&azl4(), &free, loaded(span(0, 0)), BOOT, FIRMWARE).unwrap();
    assert_eq!(layout.kernel, span(4 * GIB, INIT_SIZE));
    assert!(layout.boot.end <= END_4G && layout.firmware.end <= END_4G);
}

#[test]
fn fits_into_fragmented_memory() {
    let mut free: Vec<Span> = (0..32).map(|i| span(MIB + i * 4 * MIB, 3 * MIB)).collect();
    free.push(span(512 * MIB, 512 * MIB));
    let layout = plan(&azl4(), &free, loaded(span(0, 0)), 2 * MIB, 2 * MIB).unwrap();
    assert_eq!(layout.kernel, span(512 * MIB, INIT_SIZE));
    assert_eq!(layout.boot, span(MIB, 2 * MIB));
    assert_eq!(layout.firmware, span(5 * MIB, 2 * MIB));
}

#[test]
fn says_which_object_has_no_room() {
    let free = [span(MIB, BOOT), span(4 * GIB, GIB)];
    assert_eq!(
        plan(&azl4(), &free, loaded(span(0, 0)), BOOT + 1, FIRMWARE),
        Err(Error::Boot)
    );
    assert_eq!(
        plan(&azl4(), &free, loaded(span(0, 0)), BOOT, FIRMWARE),
        Err(Error::Firmware)
    );
}

#[test]
fn never_places_anything_below_1_mib() {
    let free = [span(0, 2 * GIB)];
    let header = SetupHeader {
        pref_address: 0,
        ..azl4()
    };
    let layout = plan(&header, &free, loaded(span(0, 0)), BOOT, FIRMWARE).unwrap();
    assert_eq!(layout.kernel.start, 2 * MIB);
    assert_eq!(layout.boot, span(MIB, BOOT));
}
