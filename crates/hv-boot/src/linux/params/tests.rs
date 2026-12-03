// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec;
use std::vec::Vec;

use hv_abi_verus::boot::{Framebuffer, PhysRange, PixelFormat};

use super::{
    ACPI_RSDP_ADDR, CMD_LINE_PTR, EFI_LOADER_SIGNATURE, EFI_MEMDESC_SIZE, EFI_MEMDESC_VERSION,
    EFI_MEMMAP, EFI_MEMMAP_HI, EFI_MEMMAP_SIZE, EFI_SYSTAB, EFI_SYSTAB_HI, EXT_CMD_LINE_PTR,
    EXT_RAMDISK_IMAGE, EXT_RAMDISK_SIZE, Error, Pointers, RAMDISK_IMAGE, RAMDISK_SIZE, SETUP_DATA,
    SIZE, TYPE_OF_LOADER, VID_MODE, write,
};
use crate::bytes::{read_u16, read_u32, read_u64};
use crate::linux::e820::{Kind, Region, ZEROPAGE_COUNT};
use crate::linux::efi::Info;
use crate::linux::header::{self, SETUP_SECTS};
use crate::linux::place::Span;
use crate::linux::screen;

/// hv's EFI tables, below 4 GiB.
const EFI: Info = Info {
    systab: 0x7f00_0000,
    memmap: 0x7f00_00c8,
    memmap_size: 80,
};

/// A valid image whose setup header has a recognizable byte at each offset.
fn image() -> Vec<u8> {
    let mut image: Vec<u8> = (0..0x1_0000).map(|i| (i % 251) as u8).collect();
    image[0x1f1] = 4;
    image[0x1f4..0x1f8].copy_from_slice(&0x100u32.to_le_bytes());
    image[0x1fe..0x206].copy_from_slice(&[0x55, 0xaa, 0xeb, 0x6a, b'H', b'd', b'r', b'S']);
    image[0x206..0x208].copy_from_slice(&0x020fu16.to_le_bytes());
    image[0x211] = 1;
    image[0x230..0x234].copy_from_slice(&0x20_0000u32.to_le_bytes());
    image[0x234] = 1;
    image[0x236..0x238].copy_from_slice(&1u16.to_le_bytes());
    image[0x260..0x264].copy_from_slice(&0x40_0000u32.to_le_bytes());
    image
}

fn map() -> Vec<Region> {
    let region = |start, end, kind| Region { start, end, kind };
    vec![
        region(0, 0x9_f000, Kind::Ram),
        region(0x10_0000, 0x8000_0000, Kind::Ram),
    ]
}

#[test]
fn fills_in_the_loaders_fields_and_keeps_the_kernels() {
    let image = image();
    let header = header::parse(&image).unwrap();
    let ptrs = Pointers {
        cmdline: 0x1_2345_1000,
        initrd: Span {
            start: 0x2_0000_0000,
            end: 0x2_0100_0000,
        },
        setup_data: 0x10_1800,
        acpi_rsdp: 0x10_2000,
        efi: Info {
            systab: 0x3_7f00_0000,
            memmap: 0x3_7f00_00c8,
            memmap_size: 80,
        },
    };
    let mut bp = vec![0; SIZE];
    let fb = Framebuffer::default();
    assert_eq!(write(&mut bp, &image, &header, ptrs, &map(), &fb), Ok(()));
    assert_eq!(read_u16(&bp, VID_MODE), 0xffff);
    assert_eq!(bp[TYPE_OF_LOADER], 0xff);
    assert_eq!(read_u32(&bp, RAMDISK_IMAGE), 0);
    assert_eq!(read_u32(&bp, EXT_RAMDISK_IMAGE), 2);
    assert_eq!(read_u32(&bp, RAMDISK_SIZE), 0x100_0000);
    assert_eq!(read_u32(&bp, EXT_RAMDISK_SIZE), 0);
    assert_eq!(read_u32(&bp, CMD_LINE_PTR), 0x2345_1000);
    assert_eq!(read_u32(&bp, EXT_CMD_LINE_PTR), 1);
    assert_eq!(read_u64(&bp, SETUP_DATA), 0x10_1800);
    assert_eq!(read_u64(&bp, ACPI_RSDP_ADDR), 0x10_2000);
    assert_eq!(&bp[EFI_LOADER_SIGNATURE..EFI_SYSTAB], b"EL64");
    assert_eq!(read_u32(&bp, EFI_SYSTAB), 0x7f00_0000);
    assert_eq!(read_u32(&bp, EFI_SYSTAB_HI), 3);
    assert_eq!(read_u32(&bp, EFI_MEMDESC_SIZE), 40);
    assert_eq!(read_u32(&bp, EFI_MEMDESC_VERSION), 1);
    assert_eq!(read_u32(&bp, EFI_MEMMAP), 0x7f00_00c8);
    assert_eq!(read_u32(&bp, EFI_MEMMAP_HI), 3);
    assert_eq!(read_u32(&bp, EFI_MEMMAP_SIZE), 80);
    assert_eq!(bp[ZEROPAGE_COUNT], 2);
    let loader_field = |i: usize| {
        (VID_MODE..VID_MODE + 2).contains(&i)
            || i == TYPE_OF_LOADER
            || (RAMDISK_IMAGE..RAMDISK_SIZE + 4).contains(&i)
            || (CMD_LINE_PTR..CMD_LINE_PTR + 4).contains(&i)
            || (SETUP_DATA..SETUP_DATA + 8).contains(&i)
    };
    for i in (SETUP_SECTS..header.header_end as usize).filter(|&i| !loader_field(i)) {
        assert_eq!(bp[i], image[i], "header byte {i:#x}");
    }
    assert!(bp[..ACPI_RSDP_ADDR].iter().all(|&x| x == 0));
    assert!(
        bp[header.header_end as usize..0x2d0]
            .iter()
            .all(|&x| x == 0)
    );
}

#[test]
fn gives_no_initrd_as_zeros_and_describes_the_framebuffer() {
    let image = image();
    let header = header::parse(&image).unwrap();
    let ptrs = Pointers {
        cmdline: 0x10_1000,
        initrd: Span {
            start: 0x30_0000,
            end: 0x30_0000,
        },
        setup_data: 0,
        acpi_rsdp: 0x10_2000,
        efi: EFI,
    };
    let fb = Framebuffer {
        memory: PhysRange {
            base: 0x8000_0000,
            size: 0x80_0000,
        },
        width: 1024,
        height: 768,
        stride: 1024,
        format: PixelFormat::BGR,
        ..Framebuffer::default()
    };
    let mut bp = vec![0; SIZE];
    write(&mut bp, &image, &header, ptrs, &map(), &fb).unwrap();
    assert_eq!(read_u32(&bp, RAMDISK_IMAGE), 0);
    assert_eq!(read_u32(&bp, RAMDISK_SIZE), 0);
    assert_eq!(read_u64(&bp, SETUP_DATA), 0);
    assert_eq!(bp[screen::ORIG_VIDEO_IS_VGA], screen::VIDEO_TYPE_EFI);
    assert_eq!(read_u32(&bp, screen::LFB_BASE), 0x8000_0000);
}

#[test]
fn refuses_a_map_linux_would_ignore() {
    let image = image();
    let header = header::parse(&image).unwrap();
    let ptrs = Pointers {
        cmdline: 0,
        initrd: Span { start: 0, end: 0 },
        setup_data: 0,
        acpi_rsdp: 0,
        efi: EFI,
    };
    let mut bp = vec![0; SIZE];
    let fb = Framebuffer::default();
    assert_eq!(
        write(&mut bp, &image, &header, ptrs, &map()[..1], &fb),
        Err(Error::Map)
    );
    assert!(bp.iter().all(|&x| x == 0));
}
