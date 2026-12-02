// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The Generic Address Structure (ACPI 6.5 §5.2.3.2).
#[cfg(verus_keep_ghost)]
pub mod spec;

use crate::bytes::read_u64;
use vstd::prelude::*;

verus! {

/// The size of a Generic Address Structure.
pub const GAS_LEN: usize = 12;

/// `Address Space ID`: system memory.
pub const SYSTEM_MEMORY: u8 = 0;

/// `Address Space ID`: system I/O ports.
pub const SYSTEM_IO: u8 = 1;

/// A register's location: its address space, bit range, access size, and address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GenericAddress {
    pub space_id: u8,
    pub bit_width: u8,
    pub bit_offset: u8,
    pub access_size: u8,
    pub address: u64,
}

pub(crate) fn read_gas(b: &[u8], off: usize) -> (r: GenericAddress)
    requires
        off + GAS_LEN <= b.len(),
    ensures
        r == spec::spec_gas(b@, off as int),
{
    GenericAddress {
        space_id: b[off],
        bit_width: b[off + 1],
        bit_offset: b[off + 2],
        access_size: b[off + 3],
        address: read_u64(b, off + 4),
    }
}

} // verus!
