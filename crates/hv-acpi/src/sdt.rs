// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The System Description Table header (ACPI 6.5 §5.2.6).
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::Error;
use crate::bytes::read_u32;
use vstd::prelude::*;

verus! {

/// The size of the header that every System Description Table starts with.
pub const HEADER_LEN: usize = 36;

/// The header that every System Description Table starts with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SdtHeader {
    pub signature: [u8; 4],
    /// The size of the whole table, header included.
    pub length: u32,
    pub revision: u8,
    pub checksum: u8,
    pub oem_id: [u8; 6],
    pub oem_table_id: [u8; 8],
    pub oem_revision: u32,
    pub creator_id: [u8; 4],
    pub creator_revision: u32,
}

impl SdtHeader {
    /// Reads the header at the start of `bytes`, without looking at the rest of the table.
    pub fn parse(bytes: &[u8]) -> (r: Result<SdtHeader, Error>)
        ensures
            r is Ok <==> bytes@.len() >= HEADER_LEN,
            r matches Ok(h) ==> h == spec::spec_header(bytes@),
    {
        if bytes.len() < HEADER_LEN {
            return Err(Error::Truncated);
        }
        Ok(header(bytes))
    }
}

pub(crate) fn header(b: &[u8]) -> (r: SdtHeader)
    requires
        b@.len() >= HEADER_LEN,
    ensures
        r == spec::spec_header(b@),
{
    SdtHeader {
        signature: [b[0], b[1], b[2], b[3]],
        length: read_u32(b, 4),
        revision: b[8],
        checksum: b[9],
        oem_id: [b[10], b[11], b[12], b[13], b[14], b[15]],
        oem_table_id: [b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23]],
        oem_revision: read_u32(b, 24),
        creator_id: [b[28], b[29], b[30], b[31]],
        creator_revision: read_u32(b, 32),
    }
}

} // verus!
