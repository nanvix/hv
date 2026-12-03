// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the FADT must point at.
use super::super::AcpiMemory;
use super::super::spec::table;
use super::{DSDT_SIGNATURE, FACS_LEN, FACS_SIGNATURE};
use crate::bytes::spec::spec_u32;
use crate::fadt::spec::spec_fadt;
use crate::fadt::{Fadt, MIN_LEN, SIGNATURE};
use crate::sdt::spec::{has_table, table_at};
use vstd::prelude::*;

verus! {

/// `t` starts with a valid FADT, and each table address in it is 0 or holds the table it names.
pub open spec fn targets<M: AcpiMemory>(mem: &M, t: Seq<u8>) -> bool {
    &&& has_table(t, SIGNATURE@, MIN_LEN as int)
    &&& table_at(t) matches Some(fadt) && points(mem, spec_fadt(fadt))
}

/// The DSDT and FACS addresses in `f`, 32-bit and 64-bit, are each 0 or hold the table they name.
pub open spec fn points<M: AcpiMemory>(mem: &M, f: Fadt) -> bool {
    &&& dsdt_at(mem, f.dsdt as u64)
    &&& dsdt_at(mem, or_zero(f.x_dsdt))
    &&& facs_at(mem, f.firmware_ctrl as u64)
    &&& facs_at(mem, or_zero(f.x_firmware_ctrl))
}

/// The address in `a`, or 0 (no table) if the FADT is too short to hold it.
pub open spec fn or_zero(a: Option<u64>) -> u64 {
    match a {
        Some(a) => a,
        None => 0,
    }
}

/// `address` is 0, or it holds a valid DSDT.
pub open spec fn dsdt_at<M: AcpiMemory>(mem: &M, address: u64) -> bool {
    address == 0 || (table(mem, address) matches Some(t) && t.subrange(0, 4) == DSDT_SIGNATURE@)
}

/// `address` is 0, or one ACPI region holds a FACS there: its signature, and all of its `Length`
/// bytes, at least 64. The FACS has no checksum.
pub open spec fn facs_at<M: AcpiMemory>(mem: &M, address: u64) -> bool {
    address == 0 || (mem.spec_bytes_at(address) matches Some(b) && FACS_LEN <= b.len()
        && b.subrange(0, 4) == FACS_SIGNATURE@ && FACS_LEN <= spec_u32(b, 4) <= b.len())
}

} // verus!
