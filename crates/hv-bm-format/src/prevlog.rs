// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! `prevlog.bin`: the persistent log region (docs/architecture/crash-diagnostics.md) as hvloader
//! found it on a boot, so the log of the boot of hv before it, which a reset may have ended
//! (docs/bare-metal.md). The layout is hv-console's: a 32-byte header, then the log ring's
//! [`CAPACITY`] bytes, then the ring's count of bytes ever written, [`SIZE`] bytes in all.
//!
//! hv checks the header before it reads any of the region, since the region's contents are
//! untrusted, and so does [`Prevlog::parse`], by hv's rule. hvloader writes `prevlog.bin` only if
//! the header checks out, and [`copy`] then zeroes the ring's bytes that no boot of hv wrote, which
//! may hold whatever the memory held before. The log's text is untrusted too, so its readers show
//! it by hv's rule, [`printable`].

use core::fmt;

/// The header's magic number: `"hvpstlog"` in little-endian byte order.
pub const MAGIC: u64 = u64::from_le_bytes(*b"hvpstlog");

/// The version of the region's format.
pub const VERSION: u32 = 1;

/// The region's size, in 4 KiB pages.
pub const PAGES: u32 = 17;

/// The size of the header, where the ring's bytes start.
pub const HEADER: usize = 32;

/// The size of the log ring: the byte at stream position `p` is at `HEADER + p % CAPACITY`.
pub const CAPACITY: usize = 0x1_0000;

/// The size of `prevlog.bin`: the header, the ring, and its count.
pub const SIZE: usize = HEADER + CAPACITY + size_of::<u64>();

/// A region whose header checks out.
#[derive(Clone, Copy)]
pub struct Prevlog<'a> {
    /// The boot that wrote the region, as the boots that found the region before it counted.
    pub boot: u64,
    /// The bytes that boot ever wrote to the ring.
    pub written: u64,
    ring: &'a [u8],
}

impl<'a> Prevlog<'a> {
    /// The region at the start of `bytes`, if they hold [`SIZE`] bytes or more and its header
    /// checks out as hv checks it: its magic, version, size, and checksum.
    pub fn parse(bytes: &'a [u8]) -> Option<Self> {
        let bytes = bytes.get(..SIZE)?;
        let u32_at = |at: usize| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
        let u64_at = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
        let (magic, version, pages, boot) = (u64_at(0), u32_at(8), u32_at(12), u64_at(16));
        let valid = magic == MAGIC && version == VERSION && pages == PAGES;
        (valid && u64_at(24) == checksum(magic, version, pages, boot)).then(|| Self {
            boot,
            written: u64_at(HEADER + CAPACITY),
            ring: &bytes[HEADER..HEADER + CAPACITY],
        })
    }

    /// The log's text in stream order: the last of its bytes that the ring still holds, the
    /// first slice before the second, which is empty unless the ring wrapped.
    pub fn text(&self) -> (&'a [u8], &'a [u8]) {
        match usize::try_from(self.written) {
            Ok(written) if written <= CAPACITY => (&self.ring[..written], &[]),
            _ => {
                let oldest = (self.written % CAPACITY as u64) as usize;
                (&self.ring[oldest..], &self.ring[..oldest])
            }
        }
    }
}

// Leaves out the ring's 64 KiB.
impl fmt::Debug for Prevlog<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Prevlog")
            .field("boot", &self.boot)
            .field("written", &self.written)
            .finish_non_exhaustive()
    }
}

/// `byte` of the log's text as hv shows it (hv-console's `persist::make_printable`): printable
/// ASCII and the line break as they are, and every other byte as `?`.
pub fn printable(byte: u8) -> u8 {
    match byte {
        b'\n' | 0x20..=0x7e => byte,
        _ => b'?',
    }
}

/// Copies the region at the start of `region` into `out`, both [`SIZE`] bytes or more, for
/// `prevlog.bin`, if its header checks out, and zeroes the copy's ring past the bytes written.
/// Returns whether it copied the region.
pub fn copy(region: &[u8], out: &mut [u8]) -> bool {
    let (Some(log), Some(out)) = (Prevlog::parse(region), out.get_mut(..SIZE)) else {
        return false;
    };
    out.copy_from_slice(&region[..SIZE]);
    let end = usize::try_from(log.written).map_or(CAPACITY, |written| written.min(CAPACITY));
    out[HEADER + end..HEADER + CAPACITY].fill(0);
    true
}

/// The checksum of a header with these fields, as hv-console computes it.
fn checksum(magic: u64, version: u32, pages: u32, boot: u64) -> u64 {
    !(magic ^ boot ^ ((u64::from(version) << 32) | u64::from(pages)))
}

#[cfg(test)]
mod tests;
