// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The PCI Express memory-mapped configuration table (PCI Firmware Specification 3.3 §4.1.2): where
//! each PCI segment's ECAM region is.
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::Error;
use crate::bytes::{read_u16, read_u64};
use crate::records::{RecordKind, Records};
use crate::sdt::{self, SdtHeader};
use vstd::prelude::*;

verus! {

pub const SIGNATURE: [u8; 4] = *b"MCFG";

/// The size of the fixed part of the table, before the allocations.
pub const FIXED_LEN: usize = 44;

/// The size of an allocation.
pub const ALLOCATION_LEN: usize = 16;

/// A validated MCFG.
#[derive(Clone, Copy, Debug)]
pub struct Mcfg<'a> {
    bytes: &'a [u8],
}

/// The ECAM region of the buses `start_bus..=end_bus` of a PCI segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct McfgAllocation {
    pub base_address: u64,
    pub segment: u16,
    pub start_bus: u8,
    pub end_bus: u8,
}

/// The allocations of an MCFG.
#[derive(Debug)]
pub struct AllocationKind;

impl RecordKind for AllocationKind {
    type Item = McfgAllocation;

    open spec fn spec_size() -> nat {
        ALLOCATION_LEN as nat
    }

    fn size() -> (r: usize) {
        ALLOCATION_LEN
    }

    open spec fn spec_decode(t: Seq<u8>, pos: int) -> McfgAllocation {
        spec::allocation(t, pos)
    }

    fn decode(t: &[u8], pos: usize) -> (r: McfgAllocation) {
        McfgAllocation {
            base_address: read_u64(t, pos),
            segment: read_u16(t, pos + 8),
            start_bus: t[pos + 10],
            end_bus: t[pos + 11],
        }
    }
}

impl<'a> Mcfg<'a> {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        sdt::spec::is_table(self.bytes@, SIGNATURE@, FIXED_LEN as int)
    }

    pub closed spec fn spec_table(self) -> &'a [u8] {
        self.bytes
    }

    pub fn parse(bytes: &'a [u8]) -> (r: Result<Self, Error>)
        ensures
            r is Ok <==> sdt::spec::has_table(bytes@, SIGNATURE@, FIXED_LEN as int),
            r matches Ok(m) ==> sdt::spec::table_at(bytes@) == Some(m.spec_table()@),
    {
        let bytes = sdt::validate(bytes, SIGNATURE, FIXED_LEN)?;
        Ok(Mcfg { bytes })
    }

    pub fn header(&self) -> (r: SdtHeader)
        ensures
            r == sdt::spec::spec_header(self.spec_table()@),
    {
        proof { use_type_invariant(self) }
        sdt::header(self.bytes)
    }

    /// The allocations, ignoring a trailing partial one as Linux does.
    pub fn allocations(&self) -> (r: Records<'a, AllocationKind>)
        ensures
            r.spec_items() == spec::allocations(self.spec_table()@),
    {
        proof { use_type_invariant(self) }
        Records::new(self.bytes, FIXED_LEN, (self.bytes.len() - FIXED_LEN) / ALLOCATION_LEN)
    }
}

} // verus!
