// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The layout of the setup header and hv's checks on it: what [`super::parse`] returns.

use vstd::prelude::*;

use super::*;
use crate::bytes::spec::{le_u16, le_u32, le_u64};

verus! {

/// `alignment` is a power of two from [`MIN_ALIGNMENT`] to [`MAX_ALIGNMENT`].
pub open spec fn valid_alignment(alignment: u64) -> bool {
    &&& MIN_ALIGNMENT <= alignment
    &&& alignment & ((alignment - 1) as u64) == 0
    &&& alignment <= MAX_ALIGNMENT
}

/// Where the protected-mode code starts: after the boot sector and the setup sectors, of which
/// there are four if `setup_sects` is 0.
pub open spec fn code_offset(s: Seq<u8>) -> int {
    let sects = if s[SETUP_SECTS as int] == 0 {
        4
    } else {
        s[SETUP_SECTS as int] as int
    };
    (sects + 1) * 512
}

/// The length of the protected-mode code: the rest of the image, or `syssize` 16-byte paragraphs
/// if that's less.
pub open spec fn code_size(s: Seq<u8>) -> int {
    let paragraphs = le_u32(s, SYSSIZE as int) * 16;
    let rest = s.len() - code_offset(s);
    if paragraphs < rest {
        paragraphs
    } else {
        rest
    }
}

/// The end of the setup header: `0x202` plus the offset of the jump at `0x200`.
pub open spec fn header_end(s: Seq<u8>) -> int {
    HEADER as int + s[JUMP as int + 1] as int
}

/// The header that [`super::parse`] returns for the image `s`, or why it rejects it.
pub open spec fn parse(s: Seq<u8>) -> Result<SetupHeader, Error> {
    if s.len() < FIELDS_END {
        Err(Error::Truncated)
    } else if le_u16(s, BOOT_FLAG as int) != BOOT_FLAG_MAGIC || s[JUMP as int] != JMP_SHORT
        || le_u32(s, HEADER as int) != HDRS {
        Err(Error::NotBzImage)
    } else if le_u16(s, VERSION as int) < MIN_VERSION {
        Err(Error::Version)
    } else if header_end(s) < FIELDS_END || header_end(s) > MAX_HEADER_END {
        Err(Error::NotBzImage)
    } else if s.len() < code_offset(s) {
        Err(Error::Truncated)
    } else if s[LOADFLAGS as int] & LOADED_HIGH == 0 {
        Err(Error::NotBzImage)
    } else if s[RELOCATABLE_KERNEL as int] == 0 {
        Err(Error::NotRelocatable)
    } else if le_u16(s, XLOADFLAGS as int) & XLF_KERNEL_64 == 0 {
        Err(Error::No64BitEntry)
    } else if !valid_alignment(le_u32(s, KERNEL_ALIGNMENT as int) as u64) {
        Err(Error::Alignment)
    } else if code_size(s) == 0 || code_size(s) > le_u32(s, INIT_SIZE as int) {
        Err(Error::Size)
    } else {
        Ok(
            SetupHeader {
                code_offset: code_offset(s) as u64,
                code_size: code_size(s) as u64,
                header_end: header_end(s) as u64,
                version: le_u16(s, VERSION as int),
                xloadflags: le_u16(s, XLOADFLAGS as int),
                kernel_alignment: le_u32(s, KERNEL_ALIGNMENT as int) as u64,
                pref_address: le_u64(s, PREF_ADDRESS as int),
                init_size: le_u32(s, INIT_SIZE as int) as u64,
                cmdline_size: le_u32(s, CMDLINE_SIZE as int) as u64,
                initrd_addr_max: le_u32(s, INITRD_ADDR_MAX as int) as u64,
            },
        )
    }
}

impl SetupHeader {
    /// What holds of a header that [`super::parse`] accepted in an image of `len` bytes.
    pub open spec fn wf(self, len: nat) -> bool {
        &&& self.loadable()
        &&& FIELDS_END <= self.header_end <= MAX_HEADER_END
        &&& self.header_end <= self.code_offset
        &&& 0 < self.code_size <= self.init_size
        &&& self.code_offset + self.code_size <= len
        &&& self.xloadflags & XLF_KERNEL_64 != 0
    }

    /// The facts that placing the kernel relies on.
    pub open spec fn loadable(self) -> bool {
        &&& 0 < self.init_size <= u32::MAX
        &&& valid_alignment(self.kernel_alignment)
        &&& self.cmdline_size <= u32::MAX
        &&& self.initrd_addr_max <= u32::MAX
    }
}

} // verus!
