// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The persistent log region (docs/architecture/crash-diagnostics.md): a header and a log ring in
//! memory that keeps its contents across a warm reboot. hv mirrors its log into the region, and the
//! next boot reads what the previous one logged.
//!
//! A region's contents are untrusted until its header checks out, and even then they're only text:
//! whatever its counter says, a read from the ring stays within the ring's bytes.

use vstd::prelude::*;

use crate::ring::{CAPACITY, LogRing};

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The header's magic number: `"hvpstlog"` in little-endian byte order.
pub const MAGIC: u64 = 0x676f_6c74_7370_7668;

/// The version of the region's format.
pub const VERSION: u32 = 1;

/// The region's size, in 4 KiB pages: the header and the ring, rounded up.
pub const PAGES: u32 = 17;

/// Where the ring's bytes start in a region: the byte at stream position `p` is at
/// `BYTES + p % CAPACITY`.
pub const BYTES: usize = 32;

/// Where the ring's count of bytes written is in a region.
pub const WRITTEN: usize = BYTES + CAPACITY;

/// The region's header.
#[repr(C)]
pub struct Header {
    magic: u64,
    version: u32,
    pages: u32,
    /// The boot that writes the region, counted by the boots that found the previous header.
    boot: u64,
    /// The checksum of the fields above.
    check: u64,
}

/// The persistent log region.
#[repr(C)]
pub struct Region {
    header: Header,
    log: LogRing,
}

/// The checksum of a header with these fields.
pub fn checksum(magic: u64, version: u32, pages: u32, boot: u64) -> (check: u64)
    ensures
        check == spec::checksum(magic, version, pages, boot),
{
    !(magic ^ boot ^ (((version as u64) << 32u64) | (pages as u64)))
}

impl Region {
    /// The boot that last wrote the region, if its header checks out: the region then holds that
    /// boot's log.
    pub fn boot(&self) -> (boot: Option<u64>)
        ensures
            boot == self.spec_boot(),
    {
        let h = &self.header;
        if h.magic == MAGIC && h.version == VERSION && h.pages == PAGES && h.check == checksum(
            h.magic,
            h.version,
            h.pages,
            h.boot,
        ) {
            Some(h.boot)
        } else {
            None
        }
    }

    /// The region's log: the log of the boot that [`Region::boot`] names, if it names one.
    pub fn log(&self) -> (log: &LogRing)
        ensures
            *log == self.spec_log(),
    {
        &self.log
    }

    /// Starts the region over for boot `boot`, with an empty log.
    pub fn restart(&mut self, boot: u64)
        ensures
            final(self).spec_boot() == Some(boot),
            final(self).spec_log()@ == Seq::<u8>::empty(),
            final(self).spec_log().written() == 0,
    {
        self.header = Header {
            magic: MAGIC,
            version: VERSION,
            pages: PAGES,
            boot,
            check: checksum(MAGIC, VERSION, PAGES, boot),
        };
        self.log.clear();
    }

    /// Appends `data` to the region's log, as [`LogRing::write`] does.
    pub fn write(&mut self, data: &[u8])
        ensures
            final(self).spec_boot() == old(self).spec_boot(),
            old(self).spec_log().written() + data@.len() <= u64::MAX ==> {
                &&& final(self).spec_log()@ == crate::ring::spec::tail(
                    old(self).spec_log()@ + data@,
                    CAPACITY as nat,
                )
                &&& final(self).spec_log().written() == old(self).spec_log().written() + data@.len()
            },
            old(self).spec_log().written() + data@.len() > u64::MAX ==> final(self).spec_log()
                == old(self).spec_log(),
    {
        self.log.write(data);
    }
}

/// Makes `text`, read from a region's log, printable: every byte other than printable ASCII and the
/// line break becomes `?`. A region is untrusted, so the lines that hv splits such text into then
/// carry nothing that a console would interpret.
pub fn make_printable(text: &mut [u8])
    ensures
        final(text)@.len() == old(text)@.len(),
        forall|i: int|
            0 <= i < final(text)@.len() ==> final(text)@[i] == spec::printable(
                #[trigger] old(text)@[i],
            ),
{
    let mut i: usize = 0;
    while i < text.len()
        invariant
            text@.len() == old(text)@.len(),
            i <= text@.len(),
            forall|j: int| 0 <= j < i ==> text@[j] == spec::printable(#[trigger] old(text)@[j]),
            forall|j: int| i <= j < text@.len() ==> text@[j] == old(text)@[j],
        decreases text@.len() - i,
    {
        let byte = text[i];
        let shown = if byte < 0x20 {
            byte == 0x0a
        } else {
            byte <= 0x7e
        };
        if !shown {
            text[i] = 0x3f;
        }
        i += 1;
    }
}

} // verus!
// Both structures are `repr(C)`, so the ring's bytes start right after the header, and its count
// follows its bytes.
const _: () = assert!(size_of::<Header>() == BYTES);
const _: () = assert!(size_of::<Region>() == WRITTEN + size_of::<u64>());
const _: () = assert!(size_of::<Region>() <= PAGES as usize * 4096);
