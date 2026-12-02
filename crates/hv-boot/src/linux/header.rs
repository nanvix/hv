// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The setup header of a bzImage: the fields that tell a boot loader how to load the kernel
//! (boot.rst, "The Real-Mode Kernel Header").
//!
//! hv loads only relocatable 64-bit kernels that speak boot protocol 2.12 or later, the first
//! version with `xloadflags`.

use vstd::prelude::*;

use crate::bytes::{read_u16, read_u32, read_u64};

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// `xloadflags`: the kernel has a 64-bit entry point, [`ENTRY_64`] bytes into its protected-mode
/// code.
pub const XLF_KERNEL_64: u16 = 1 << 0;

/// The 64-bit entry point's offset in the protected-mode code.
pub const ENTRY_64: u64 = 0x200;

/// `xloadflags`: the kernel, its boot parameters, its command line, and its initrd can lie
/// above 4 GiB.
pub const XLF_CAN_BE_LOADED_ABOVE_4G: u16 = 1 << 1;

/// `loadflags`: the protected-mode code loads at 1 MiB or above, as a bzImage's does.
pub const LOADED_HIGH: u8 = 1 << 0;

/// The oldest boot protocol that hv loads, 2.12.
pub const MIN_VERSION: u16 = 0x020c;

/// The smallest `kernel_alignment` that hv accepts.
pub const MIN_ALIGNMENT: u64 = 0x1000;

/// The largest `kernel_alignment` that hv accepts.
pub const MAX_ALIGNMENT: u64 = 0x4000_0000;

// The offsets of the header's fields, named as in boot.rst. They're the same in the image and in
// the boot parameters.
pub const SETUP_SECTS: usize = 0x1f1;

pub const SYSSIZE: usize = 0x1f4;

pub const BOOT_FLAG: usize = 0x1fe;

pub const JUMP: usize = 0x200;

pub const HEADER: usize = 0x202;

pub const VERSION: usize = 0x206;

pub const LOADFLAGS: usize = 0x211;

pub const INITRD_ADDR_MAX: usize = 0x22c;

pub const KERNEL_ALIGNMENT: usize = 0x230;

pub const RELOCATABLE_KERNEL: usize = 0x234;

pub const XLOADFLAGS: usize = 0x236;

pub const CMDLINE_SIZE: usize = 0x238;

pub const PREF_ADDRESS: usize = 0x258;

pub const INIT_SIZE: usize = 0x260;

/// The end of the last field that hv reads, `init_size`.
pub const FIELDS_END: usize = 0x264;

/// The end of the longest header that the jump at [`JUMP`] can skip: its offset is a signed byte.
pub const MAX_HEADER_END: u64 = 0x281;

/// The value of `boot_flag`.
pub const BOOT_FLAG_MAGIC: u16 = 0xaa55;

/// The opcode of a short jump, the first byte of `jump`.
pub const JMP_SHORT: u8 = 0xeb;

/// The value of `header`: "HdrS".
pub const HDRS: u32 = 0x5372_6448;

/// Why hv rejects a kernel image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The image ends inside its setup header, its setup code, or the protected-mode code that
    /// `syssize` declares.
    Truncated,
    /// The image isn't a bzImage: its boot flag, jump, or magic is wrong, or it doesn't load high.
    NotBzImage,
    /// The boot protocol is older than 2.12.
    Version,
    /// The kernel isn't relocatable.
    NotRelocatable,
    /// The kernel has no 64-bit entry point.
    No64BitEntry,
    /// `kernel_alignment` isn't a power of two from [`MIN_ALIGNMENT`] to [`MAX_ALIGNMENT`].
    Alignment,
    /// The protected-mode code ends at or before its 64-bit entry point, or `init_size` doesn't
    /// cover it.
    Size,
}

/// What hv needs from a bzImage's setup header, as [`parse`] read and checked it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SetupHeader {
    /// Where the protected-mode code starts in the image: after the boot sector and
    /// `setup_sects` sectors of setup code.
    pub code_offset: u64,
    /// The length of the protected-mode code, which hv copies to the kernel's load address:
    /// `syssize` 16-byte paragraphs, which the image holds, past the 64-bit entry point. A
    /// signature may follow them.
    pub code_size: u64,
    /// The end of the setup header in the image: `0x202` plus the jump's offset. The boot
    /// parameters take the header's bytes from [`SETUP_SECTS`] up to here.
    pub header_end: u64,
    /// The boot protocol version, `(major << 8) | minor`.
    pub version: u16,
    /// The `XLF_*` flags.
    pub xloadflags: u16,
    /// The alignment of the kernel's load address.
    pub kernel_alignment: u64,
    /// The lowest address the kernel runs at; it moves itself there if it's loaded lower.
    pub pref_address: u64,
    /// The memory that the kernel uses before it reads its memory map, from where it runs: its
    /// load address rounded up to `kernel_alignment`, or `pref_address` if that's higher. hv
    /// loads it aligned and at or above `pref_address`, so that's the load address.
    pub init_size: u64,
    /// The longest command line the kernel takes, without its NUL.
    pub cmdline_size: u64,
    /// The highest address that the initrd may occupy.
    pub initrd_addr_max: u64,
}

/// Reads and checks the setup header of the kernel image `image`.
pub fn parse(image: &[u8]) -> (r: Result<SetupHeader, Error>)
    ensures
        r == spec::parse(image@),
        r matches Ok(h) ==> h.wf(image@.len()),
{
    if image.len() < FIELDS_END {
        return Err(Error::Truncated);
    }
    if read_u16(image, BOOT_FLAG) != BOOT_FLAG_MAGIC || image[JUMP] != JMP_SHORT || read_u32(
        image,
        HEADER,
    ) != HDRS {
        return Err(Error::NotBzImage);
    }
    let version = read_u16(image, VERSION);
    if version < MIN_VERSION {
        return Err(Error::Version);
    }
    let header_end = HEADER as u64 + image[JUMP + 1] as u64;
    if header_end < FIELDS_END as u64 || header_end > MAX_HEADER_END {
        return Err(Error::NotBzImage);
    }
    let sects = if image[SETUP_SECTS] == 0 {
        4
    } else {
        image[SETUP_SECTS] as u64
    };
    let code_offset = (sects + 1) * 512;
    if (image.len() as u64) < code_offset {
        return Err(Error::Truncated);
    }
    if image[LOADFLAGS] & LOADED_HIGH == 0 {
        return Err(Error::NotBzImage);
    }
    if image[RELOCATABLE_KERNEL] == 0 {
        return Err(Error::NotRelocatable);
    }
    let xloadflags = read_u16(image, XLOADFLAGS);
    if xloadflags & XLF_KERNEL_64 == 0 {
        return Err(Error::No64BitEntry);
    }
    let kernel_alignment = read_u32(image, KERNEL_ALIGNMENT) as u64;
    if !valid_alignment(kernel_alignment) {
        return Err(Error::Alignment);
    }
    let code_size = read_u32(image, SYSSIZE) as u64 * 16;
    let init_size = read_u32(image, INIT_SIZE) as u64;
    if code_size <= ENTRY_64 || code_size > init_size {
        return Err(Error::Size);
    }
    if code_size > image.len() as u64 - code_offset {
        return Err(Error::Truncated);
    }
    Ok(
        SetupHeader {
            code_offset,
            code_size,
            header_end,
            version,
            xloadflags,
            kernel_alignment,
            pref_address: read_u64(image, PREF_ADDRESS),
            init_size,
            cmdline_size: read_u32(image, CMDLINE_SIZE) as u64,
            initrd_addr_max: read_u32(image, INITRD_ADDR_MAX) as u64,
        },
    )
}

/// Whether `alignment` is a power of two from [`MIN_ALIGNMENT`] to [`MAX_ALIGNMENT`].
fn valid_alignment(alignment: u64) -> (r: bool)
    ensures
        r == spec::valid_alignment(alignment),
{
    MIN_ALIGNMENT <= alignment && alignment & (alignment - 1) == 0 && alignment <= MAX_ALIGNMENT
}

} // verus!
