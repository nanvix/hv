// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The System Description Table header and checksum (ACPI 6.5 §5.2.6).
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::Error;
use crate::bytes::{read_u32, starts_with};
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

/// The sum of `bytes` modulo 256. A valid table sums to zero.
pub fn checksum(bytes: &[u8]) -> (r: u8)
    ensures
        r == spec::spec_checksum(bytes@),
{
    let mut sum: u8 = 0;
    let mut i = 0;
    assert(spec::spec_checksum(bytes@.subrange(0, 0)) == 0) by {
        reveal(spec::spec_checksum);
    }
    while i < bytes.len()
        invariant
            i <= bytes.len(),
            sum == spec::spec_checksum(bytes@.subrange(0, i as int)),
        decreases bytes.len() - i,
    {
        proof { proofs::lemma_checksum_step(bytes@, i as int) }
        sum = sum.wrapping_add(bytes[i]);
        i += 1;
    }
    proof { proofs::lemma_checksum_all(bytes@) }
    sum
}

/// Checks the table at the start of `bytes`: its length lies within `bytes`, its signature is
/// `sig`, it's at least `min_len` bytes long, and it sums to zero. Returns its bytes.
pub fn validate(bytes: &[u8], sig: [u8; 4], min_len: usize) -> (r: Result<&[u8], Error>)
    requires
        HEADER_LEN <= min_len,
    ensures
        r is Ok <==> spec::has_table(bytes@, sig@, min_len as int),
        r matches Ok(t) ==> spec::table_at(bytes@) == Some(t@),
{
    if bytes.len() < HEADER_LEN {
        return Err(Error::Truncated);
    }
    let length = read_u32(bytes, 4) as usize;
    if length < HEADER_LEN {
        return Err(Error::Length);
    }
    if length > bytes.len() {
        return Err(Error::Truncated);
    }
    let table = &bytes[..length];
    proof { proofs::lemma_table_prefix(bytes@, table@) }
    if !starts_with(table, 0, &sig) {
        return Err(Error::Signature);
    }
    if length < min_len {
        return Err(Error::Length);
    }
    if checksum(table) != 0 {
        return Err(Error::Checksum);
    }
    Ok(table)
}

} // verus!
