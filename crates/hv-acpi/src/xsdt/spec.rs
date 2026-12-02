// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The XSDT layout (ACPI 6.5 Table 5.6).
use super::AddressKind;
use crate::records::spec::records;
use crate::sdt::HEADER_LEN;
use vstd::prelude::*;

verus! {

/// The table addresses after the header, ignoring a trailing partial entry as ACPICA does.
pub open spec fn addresses(t: Seq<u8>) -> Seq<u64> {
    records::<AddressKind>(t, HEADER_LEN as int, (t.len() - HEADER_LEN) / 8)
}

} // verus!
