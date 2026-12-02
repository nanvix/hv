// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;
use std::vec;
use std::vec::Vec;

use super::*;

const SECTS: usize = 4;

const CODE: usize = 0x1_0000;

fn put(image: &mut [u8], off: usize, bytes: &[u8]) {
    image[off..off + bytes.len()].copy_from_slice(bytes);
}

/// A change to the valid image.
type Edit = Box<dyn FnOnce(&mut Vec<u8>)>;

/// A valid image with `SECTS` setup sectors and `CODE` bytes of protected-mode code.
fn image() -> Vec<u8> {
    let mut image = vec![0; (SECTS + 1) * 512 + CODE];
    image[SETUP_SECTS] = SECTS as u8;
    put(&mut image, SYSSIZE, &((CODE / 16) as u32).to_le_bytes());
    put(&mut image, BOOT_FLAG, &BOOT_FLAG_MAGIC.to_le_bytes());
    put(&mut image, JUMP, &[JMP_SHORT, 0x6a]);
    put(&mut image, HEADER, &HDRS.to_le_bytes());
    put(&mut image, VERSION, &0x020fu16.to_le_bytes());
    image[LOADFLAGS] = LOADED_HIGH;
    put(&mut image, INITRD_ADDR_MAX, &0x7fff_ffffu32.to_le_bytes());
    put(&mut image, KERNEL_ALIGNMENT, &0x20_0000u32.to_le_bytes());
    image[RELOCATABLE_KERNEL] = 1;
    put(
        &mut image,
        XLOADFLAGS,
        &(XLF_KERNEL_64 | XLF_CAN_BE_LOADED_ABOVE_4G).to_le_bytes(),
    );
    put(&mut image, CMDLINE_SIZE, &0x7ffu32.to_le_bytes());
    put(&mut image, PREF_ADDRESS, &0x100_0000u64.to_le_bytes());
    put(&mut image, INIT_SIZE, &0x40_0000u32.to_le_bytes());
    image
}

fn parse_with(edit: impl FnOnce(&mut Vec<u8>)) -> Result<SetupHeader, Error> {
    let mut image = image();
    edit(&mut image);
    parse(&image)
}

#[test]
fn reads_a_valid_header() {
    let expected = SetupHeader {
        code_offset: ((SECTS + 1) * 512) as u64,
        code_size: CODE as u64,
        header_end: 0x26c,
        version: 0x020f,
        xloadflags: XLF_KERNEL_64 | XLF_CAN_BE_LOADED_ABOVE_4G,
        kernel_alignment: 0x20_0000,
        pref_address: 0x100_0000,
        init_size: 0x40_0000,
        cmdline_size: 0x7ff,
        initrd_addr_max: 0x7fff_ffff,
    };
    assert_eq!(parse(&image()), Ok(expected));
}

#[test]
fn rejects_each_kind_of_bad_image() {
    let alignment =
        |a: u32| move |image: &mut Vec<u8>| put(image, KERNEL_ALIGNMENT, &a.to_le_bytes());
    let cases: [(Edit, Error); 20] = [
        (Box::new(|i| i.truncate(FIELDS_END - 1)), Error::Truncated),
        (
            Box::new(|i| i.truncate((SECTS + 1) * 512 - 1)),
            Error::Truncated,
        ),
        (Box::new(|i| i[SETUP_SECTS] = 255), Error::Truncated),
        (Box::new(|i| i.truncate(i.len() - 1)), Error::Truncated),
        (Box::new(|i| i[BOOT_FLAG] = 0), Error::NotBzImage),
        (Box::new(|i| i[JUMP] = 0xe9), Error::NotBzImage),
        (Box::new(|i| i[HEADER + 3] = 0), Error::NotBzImage),
        (Box::new(|i| i[JUMP + 1] = 0x61), Error::NotBzImage),
        (Box::new(|i| i[JUMP + 1] = 0x80), Error::NotBzImage),
        (Box::new(|i| i[LOADFLAGS] = 0), Error::NotBzImage),
        (Box::new(|i| i[VERSION] = 0x0b), Error::Version),
        (
            Box::new(|i| i[RELOCATABLE_KERNEL] = 0),
            Error::NotRelocatable,
        ),
        (Box::new(|i| i[XLOADFLAGS] = 0), Error::No64BitEntry),
        (Box::new(alignment(0)), Error::Alignment),
        (Box::new(alignment(0x800)), Error::Alignment),
        (Box::new(alignment(0x20_1000)), Error::Alignment),
        (Box::new(alignment(0x8000_0000)), Error::Alignment),
        (Box::new(|i| put(i, SYSSIZE, &[0; 4])), Error::Size),
        (
            Box::new(|i| put(i, SYSSIZE, &(ENTRY_64 as u32 / 16).to_le_bytes())),
            Error::Size,
        ),
        (
            Box::new(|i| put(i, INIT_SIZE, &(CODE as u32 - 1).to_le_bytes())),
            Error::Size,
        ),
    ];
    for (n, (edit, error)) in cases.into_iter().enumerate() {
        assert_eq!(parse_with(edit), Err(error), "case {n}");
    }
}

#[test]
fn accepts_the_limits_of_each_check() {
    assert_eq!(
        parse_with(|i| i[SETUP_SECTS] = 0).unwrap().code_offset,
        5 * 512
    );
    assert_eq!(
        parse_with(|i| i[JUMP + 1] = 0x62).unwrap().header_end,
        0x264
    );
    assert_eq!(
        parse_with(|i| i[JUMP + 1] = 0x7f).unwrap().header_end,
        0x281
    );
    assert_eq!(parse_with(|i| i[VERSION] = 0x0c).unwrap().version, 0x020c);
    for a in [0x1000u32, 0x4000_0000] {
        let header = parse_with(|i| put(i, KERNEL_ALIGNMENT, &a.to_le_bytes())).unwrap();
        assert_eq!(header.kernel_alignment, a as u64);
    }
    let header = parse_with(|i| put(i, INIT_SIZE, &(CODE as u32).to_le_bytes())).unwrap();
    assert_eq!(header.init_size, CODE as u64);
    let past_entry = (ENTRY_64 as u32 / 16 + 1).to_le_bytes();
    assert_eq!(
        parse_with(|i| put(i, SYSSIZE, &past_entry))
            .unwrap()
            .code_size,
        ENTRY_64 + 16
    );
}

#[test]
fn takes_syssize_paragraphs_which_the_image_must_hold() {
    let syssize = |p: u32| move |i: &mut Vec<u8>| put(i, SYSSIZE, &p.to_le_bytes());
    assert_eq!(
        parse_with(|i| i.extend_from_slice(&[0; 100]))
            .unwrap()
            .code_size,
        CODE as u64
    );
    let paragraphs = (CODE / 16) as u32;
    assert_eq!(
        parse_with(syssize(paragraphs - 1)).unwrap().code_size,
        CODE as u64 - 16
    );
    assert_eq!(parse_with(syssize(paragraphs + 1)), Err(Error::Truncated));
}
