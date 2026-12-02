// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The Root System Description Pointer (ACPI 6.5 §5.2.5.3).
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::Error;
use crate::bytes::{read_u32, read_u64, starts_with};
use crate::sdt::checksum;
use vstd::prelude::*;

verus! {

pub const SIGNATURE: [u8; 8] = *b"RSD PTR ";

/// The size of the ACPI 1.0 structure, which the first checksum covers.
pub const V1_LEN: usize = 20;

/// The size of the ACPI 2.0 and later structure, which the extended checksum covers.
pub const V2_LEN: usize = 36;

/// Where the RSDT and the XSDT are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rsdp {
    pub oem_id: [u8; 6],
    pub revision: u8,
    pub rsdt_address: u32,
    /// Present from revision 2 on.
    pub xsdt_address: Option<u64>,
}

impl Rsdp {
    /// Parses the RSDP at the start of `bytes`. From revision 2 on, it needs 36 bytes and the
    /// extended checksum must hold too. Like ACPICA, it ignores the `Length` field.
    pub fn parse(bytes: &[u8]) -> (r: Result<Rsdp, Error>)
        ensures
            r is Ok <==> spec::valid_rsdp(bytes@),
            r matches Ok(p) ==> p == spec::spec_rsdp(bytes@),
    {
        if bytes.len() < V1_LEN {
            return Err(Error::Truncated);
        }
        if !starts_with(bytes, 0, &SIGNATURE) {
            return Err(Error::Signature);
        }
        if checksum(&bytes[..V1_LEN]) != 0 {
            return Err(Error::Checksum);
        }
        let revision = bytes[15];
        let xsdt_address = if revision < 2 {
            None
        } else if bytes.len() < V2_LEN {
            return Err(Error::Truncated);
        } else if checksum(&bytes[..V2_LEN]) != 0 {
            return Err(Error::Checksum);
        } else {
            Some(read_u64(bytes, 24))
        };
        Ok(
            Rsdp {
                oem_id: [bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14]],
                revision,
                rsdt_address: read_u32(bytes, 16),
                xsdt_address,
            },
        )
    }
}

} // verus!
