// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root partition's ACPI view: root-owned copies of the firmware tables that hv changes before
//! the root reads them, in memory that hv reserves for the root.
//!
//! hv reads the firmware's tables through [`AcpiMemory`], and validates every table that an
//! address in a table leads to before the root's view lists it.
pub mod madt;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::Error;
use crate::bytes::read_u32;
use crate::sdt::{HEADER_LEN, checksum};
use vstd::prelude::*;

verus! {

/// The physical memory that holds the firmware's ACPI tables: hv's view of the memory map's ACPI
/// regions.
pub trait AcpiMemory {
    /// The bytes from `address` to the end of the ACPI region that holds it, if one does.
    spec fn spec_bytes_at(&self, address: u64) -> Option<Seq<u8>>;

    fn bytes_at(&self, address: u64) -> (r: Option<&[u8]>)
        ensures
            match r {
                Some(b) => self.spec_bytes_at(address) == Some(b@),
                None => self.spec_bytes_at(address) is None,
            },
    ;
}

/// The table at `address`, if one ACPI region holds all of it and it sums to zero.
pub fn table<M: AcpiMemory>(mem: &M, address: u64) -> (r: Result<&[u8], Error>)
    ensures
        match r {
            Ok(t) => spec::table(mem, address) == Some(t@),
            Err(_) => spec::table(mem, address) is None,
        },
{
    let bytes = match mem.bytes_at(address) {
        Some(bytes) => bytes,
        None => return Err(Error::Address),
    };
    if bytes.len() < HEADER_LEN {
        return Err(Error::Truncated);
    }
    let len = read_u32(bytes, 4) as usize;
    if len < HEADER_LEN {
        return Err(Error::Length);
    }
    if len > bytes.len() {
        return Err(Error::Truncated);
    }
    let t = &bytes[..len];
    if checksum(t) != 0 {
        return Err(Error::Checksum);
    }
    Ok(t)
}

} // verus!
