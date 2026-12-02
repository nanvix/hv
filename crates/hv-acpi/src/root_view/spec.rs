// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's view of the ACPI tables.
use super::AcpiMemory;
use crate::sdt::spec::{spec_checksum, table_at};
use vstd::prelude::*;

verus! {

/// The table at `address`: one ACPI region holds its header and all of its `Length` bytes, and they
/// sum to zero.
pub open spec fn table<M: AcpiMemory>(mem: &M, address: u64) -> Option<Seq<u8>> {
    match mem.spec_bytes_at(address) {
        Some(b) => match table_at(b) {
            Some(t) => if spec_checksum(t) == 0 {
                Some(t)
            } else {
                None
            },
            None => None,
        },
        None => None,
    }
}

} // verus!
