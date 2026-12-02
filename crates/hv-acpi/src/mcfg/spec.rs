// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The MCFG layout (PCI Firmware Specification 3.3 Tables 4-2 and 4-3).
use super::{ALLOCATION_LEN, AllocationKind, FIXED_LEN, McfgAllocation};
use crate::bytes::spec::*;
use crate::records::spec::records;
use vstd::prelude::*;

verus! {

pub open spec fn allocation(t: Seq<u8>, pos: int) -> McfgAllocation {
    McfgAllocation {
        base_address: spec_u64(t, pos),
        segment: spec_u16(t, pos + 8),
        start_bus: t[pos + 10],
        end_bus: t[pos + 11],
    }
}

pub open spec fn allocations(t: Seq<u8>) -> Seq<McfgAllocation> {
    records::<AllocationKind>(t, FIXED_LEN as int, (t.len() - FIXED_LEN) / ALLOCATION_LEN as int)
}

} // verus!
