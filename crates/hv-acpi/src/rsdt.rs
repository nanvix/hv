//! The Root System Description Table (ACPI 6.5 §5.2.7): the 32-bit physical addresses of the
//! other tables.
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::Error;
use crate::bytes::read_u32;
use crate::records::{RecordKind, Records};
use crate::sdt::{self, HEADER_LEN, SdtHeader};
use vstd::prelude::*;

verus! {

pub const SIGNATURE: [u8; 4] = *b"RSDT";

/// The RSDT's 32-bit table addresses.
#[derive(Debug)]
pub struct AddressKind;

impl RecordKind for AddressKind {
    type Item = u64;

    open spec fn spec_size() -> nat {
        4
    }

    fn size() -> (r: usize) {
        4
    }

    open spec fn spec_decode(t: Seq<u8>, pos: int) -> u64 {
        crate::bytes::spec::spec_u32(t, pos) as u64
    }

    fn decode(t: &[u8], pos: usize) -> (r: u64) {
        read_u32(t, pos) as u64
    }
}

/// A validated RSDT.
#[derive(Clone, Copy, Debug)]
pub struct Rsdt<'a> {
    bytes: &'a [u8],
}

impl<'a> Rsdt<'a> {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        sdt::spec::is_table(self.bytes@, SIGNATURE@, HEADER_LEN as int)
    }

    pub closed spec fn spec_table(self) -> &'a [u8] {
        self.bytes
    }

    pub fn parse(bytes: &'a [u8]) -> (r: Result<Self, Error>)
        ensures
            r is Ok <==> sdt::spec::has_table(bytes@, SIGNATURE@, HEADER_LEN as int),
            r matches Ok(t) ==> sdt::spec::table_at(bytes@) == Some(t.spec_table()@),
    {
        let bytes = sdt::validate(bytes, SIGNATURE, HEADER_LEN)?;
        Ok(Rsdt { bytes })
    }

    pub fn header(&self) -> (r: SdtHeader)
        ensures
            r == sdt::spec::spec_header(self.spec_table()@),
    {
        proof { use_type_invariant(self) }
        sdt::header(self.bytes)
    }

    /// The addresses of the tables that the RSDT lists.
    pub fn entries(&self) -> (r: Records<'a, AddressKind>)
        ensures
            r.spec_items() == spec::addresses(self.spec_table()@),
    {
        proof { use_type_invariant(self) }
        Records::new(self.bytes, HEADER_LEN, (self.bytes.len() - HEADER_LEN) / 4)
    }
}

} // verus!
