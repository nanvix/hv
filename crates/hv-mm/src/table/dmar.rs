// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The DMAR's windows (§4.2, VT-d first): the memory that devices keep using for DMA, which the
//! RMRRs describe and the root may access, and each remapping unit's registers, which hv keeps
//! from the root, as the frames that their bytes touch. hv's glue only copies the records' fields
//! out of the DMAR: which frames they touch is decided here.

use super::build::Range;
use super::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Memory that devices keep using for DMA, as an RMRR gives it: its first byte and its last.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rmrr {
    pub base: u64,
    pub last: u64,
}

/// A remapping unit's registers, as its DRHD gives them: their first byte, and the size field,
/// whose bits 3:0 say that they take 2^n pages of 4 KiB.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unit {
    pub base: u64,
    pub size: u8,
}

/// The bytes of a unit's registers, as the DRHD's size field gives them.
pub fn register_bytes(size: u8) -> (bytes: u64)
    ensures
        bytes == spec::register_bytes(size),
        0x1000 <= bytes <= 0x800_0000,
{
    proof {
        proofs::lemma_register_bytes(size);
    }
    0x1000u64 << ((size & 0xf) as u64)
}

/// The frames that bytes `base..=last` touch: from the one that holds `base` to the one that
/// holds `last`.
fn frames_touched(base: u64, last: u64) -> (range: Range)
    requires
        base <= last,
    ensures
        range == spec::touched(base as nat, last as nat),
        range.end() <= 0x10_0000_0000_0000,
{
    proof {
        proofs::lemma_touched(base as nat, last as nat);
    }
    let start = base / 0x1000;
    Range { start, pages: last / 0x1000 + 1 - start }
}

impl Rmrr {
    /// The frames that the region touches, or `None` if its last byte comes before its first.
    pub fn frames(&self) -> (range: Option<Range>)
        ensures
            match range {
                Some(range) => {
                    &&& self.valid()
                    &&& range == self.spec_frames()
                    &&& range.end() <= 0x10_0000_0000_0000
                },
                None => !self.valid(),
            },
    {
        if self.base > self.last {
            None
        } else {
            Some(frames_touched(self.base, self.last))
        }
    }
}

impl Unit {
    /// The frames that the registers touch, or `None` if they run past the end of the address
    /// space.
    pub fn frames(&self) -> (range: Option<Range>)
        ensures
            match range {
                Some(range) => {
                    &&& self.valid()
                    &&& range == self.spec_frames()
                    &&& range.end() <= 0x10_0000_0000_0000
                },
                None => !self.valid(),
            },
    {
        let last = self.base.checked_add(register_bytes(self.size) - 1)?;
        Some(frames_touched(self.base, last))
    }
}

} // verus!
