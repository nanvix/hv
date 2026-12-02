// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec;
use std::vec::Vec;

use hv_abi_verus::boot::Framebuffer;

use super::{CMDLINE, Error, GDT, Root, TABLES, ext, firmware, size, write};
use crate::bytes::{read_u32, read_u64};
use crate::linux::cmdline::{self, SUFFIX};
use crate::linux::e820::{Kind, Region, ZEROPAGE_COUNT};
use crate::linux::efi::Info;
use crate::linux::header;
use crate::linux::layout::Layout;
use crate::linux::params::{CMD_LINE_PTR, SETUP_DATA};
use crate::linux::place::Span;

const BASE: u64 = 0x20_0000;

/// A valid image of a kernel with a 2047-byte command line and 4 MiB of `init_size`.
fn image() -> Vec<u8> {
    let mut image = vec![0; 0x1_0000];
    image[0x1f1] = 4;
    image[0x1f4..0x1f8].copy_from_slice(&0x100u32.to_le_bytes());
    image[0x1fe..0x206].copy_from_slice(&[0x55, 0xaa, 0xeb, 0x6a, b'H', b'd', b'r', b'S']);
    image[0x206..0x208].copy_from_slice(&0x020fu16.to_le_bytes());
    image[0x211] = 1;
    image[0x230..0x234].copy_from_slice(&0x20_0000u32.to_le_bytes());
    image[0x234] = 1;
    image[0x236..0x238].copy_from_slice(&1u16.to_le_bytes());
    image[0x238..0x23c].copy_from_slice(&0x7ffu32.to_le_bytes());
    image[0x260..0x264].copy_from_slice(&0x40_0000u32.to_le_bytes());
    image
}

/// A map of `n` page-aligned regions, RAM and reserved in turn.
fn map(n: u64) -> Vec<Region> {
    (0..n)
        .map(|i| Region {
            start: 0x10_0000 * (i + 1),
            end: 0x10_0000 * (i + 1) + 0x8_0000,
            kind: if i % 2 == 0 {
                Kind::Ram
            } else {
                Kind::Reserved
            },
        })
        .collect()
}

fn root(image: &[u8]) -> Root {
    let header = header::parse(image).unwrap();
    let span = |start, end| Span { start, end };
    Root {
        header,
        layout: Layout {
            kernel: span(0x100_0000, 0x140_0000),
            initrd: span(0x2000_0000, 0x2400_0000),
            boot: span(BASE, BASE + 0x1_0000),
            firmware: span(0x30_0000, 0x30_4000),
        },
        framebuffer: Framebuffer::default(),
        acpi_rsdp: 0x30_0000,
        efi: Info {
            systab: 0x30_1000,
            memmap: 0x30_10c8,
            memmap_size: 300 * 40,
        },
    }
}

#[test]
fn lays_out_the_blocks() {
    assert_eq!(ext(0x7ff), 0xc820);
    assert_eq!(size(0x7ff, 128), 0xc820);
    assert_eq!(size(0x7ff, 300), 0xc820 + 16 + 172 * 20);
    assert_eq!(firmware(0x2345, 10), (0x3000, 0x4000));
    assert_eq!(firmware(0x3000, 10), (0x3000, 0x4000));
    assert_eq!(firmware(0x3000, 100), (0x3000, 0x5000));
}

#[test]
fn writes_the_boot_block_of_a_long_map() {
    let image = image();
    let root = root(&image);
    let map = map(300);
    let user = b"console=ttyS1 root=PARTUUID=0b2e1e1a-01";
    let mut b = vec![0; size(0x7ff, map.len()) as usize];
    let entry = write(&mut b, BASE, &image, user, &map, &root).unwrap();
    assert_eq!(entry.rip, 0x100_0200);
    assert_eq!(entry.rsi, BASE);
    assert_eq!(entry.cr3, BASE + 0x1000);
    assert_eq!(entry.gdt_base, BASE + 0xc000);
    assert_eq!(read_u64(&b, TABLES), BASE + 0x2003);
    assert_eq!(read_u64(&b, GDT + 16), 0x00af_9b00_0000_ffff);
    assert_eq!(read_u32(&b, CMD_LINE_PTR), (BASE + 0xc020) as u32);
    let line = [user.as_slice(), SUFFIX, &[0]].concat();
    assert_eq!(&b[CMDLINE..CMDLINE + line.len()], line);
    assert_eq!(read_u64(&b, SETUP_DATA), BASE + 0xc820);
    assert_eq!(b[ZEROPAGE_COUNT], 128);
    assert_eq!(read_u64(&b, 0xc820), 0);
    assert_eq!(read_u32(&b, 0xc820 + 8), 1);
    assert_eq!(read_u32(&b, 0xc820 + 12), 172 * 20);
    assert_eq!(read_u64(&b, 0xc820 + 16), map[128].start);
}

#[test]
fn needs_no_setup_data_for_a_short_map() {
    let image = image();
    let mut b = vec![0; size(0x7ff, 10) as usize];
    write(&mut b, BASE, &image, b"quiet", &map(10), &root(&image)).unwrap();
    assert_eq!(read_u64(&b, SETUP_DATA), 0);
    assert_eq!(b[ZEROPAGE_COUNT], 10);
}

#[test]
fn leaves_the_block_alone_on_an_error() {
    let image = image();
    let root = root(&image);
    let mut b = vec![0; size(0x7ff, 10) as usize];
    assert_eq!(
        write(&mut b, BASE, &image, b"quiet", &map(1), &root),
        Err(Error::Map)
    );
    assert_eq!(
        write(&mut b, BASE, &image, b"quiet -- single", &map(10), &root),
        Err(Error::Cmdline(cmdline::Error::InitArgs))
    );
    assert!(b.iter().all(|&x| x == 0));
}
