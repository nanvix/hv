// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! When a persistent log region's header checks out.

use vstd::prelude::*;

use super::{Header, MAGIC, PAGES, Region, VERSION};
use crate::ring::LogRing;

verus! {

/// The checksum of a header with these fields.
pub open spec fn checksum(magic: u64, version: u32, pages: u32, boot: u64) -> u64 {
    !(magic ^ boot ^ (((version as u64) << 32u64) | (pages as u64)))
}

/// Whether `header` is one that hv wrote: the magic number, the version, and the size that this
/// build writes, and a checksum that matches its fields.
pub open(super) spec fn valid(header: Header) -> bool {
    &&& header.magic == MAGIC
    &&& header.version == VERSION
    &&& header.pages == PAGES
    &&& header.check == checksum(header.magic, header.version, header.pages, header.boot)
}

impl Region {
    /// The boot that last wrote the region, if its header checks out.
    pub open(super) spec fn spec_boot(&self) -> Option<u64> {
        if valid(self.header) {
            Some(self.header.boot)
        } else {
            None
        }
    }

    /// The region's log.
    pub open(super) spec fn spec_log(&self) -> LogRing {
        self.log
    }
}

/// Whether hv shows `byte` of an untrusted log as it is: printable ASCII, or the line break.
pub open spec fn shown(byte: u8) -> bool {
    byte == 0x0a || (0x20 <= byte && byte <= 0x7e)
}

/// What hv shows for `byte` of an untrusted log: the byte if it's [`shown`], else `?`.
pub open spec fn printable(byte: u8) -> u8 {
    if shown(byte) {
        byte
    } else {
        0x3f
    }
}

} // verus!
