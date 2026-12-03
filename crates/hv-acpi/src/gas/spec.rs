// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The Generic Address Structure layout (ACPI 6.5 Table 5.1).
use super::GenericAddress;
use crate::bytes::spec::*;
use vstd::prelude::*;

verus! {

pub open spec fn spec_gas(b: Seq<u8>, off: int) -> GenericAddress {
    GenericAddress {
        space_id: b[off],
        bit_width: b[off + 1],
        bit_offset: b[off + 2],
        access_size: b[off + 3],
        address: spec_u64(b, off + 4),
    }
}

} // verus!
