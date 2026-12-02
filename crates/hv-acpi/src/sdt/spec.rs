// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The System Description Table header layout.
use super::SdtHeader;
use crate::bytes::spec::*;
use vstd::prelude::*;

verus! {

/// The header at the start of `b` (ACPI 6.5 Table 5.4).
pub open spec fn spec_header(b: Seq<u8>) -> SdtHeader {
    SdtHeader {
        signature: [b[0], b[1], b[2], b[3]],
        length: spec_u32(b, 4),
        revision: b[8],
        checksum: b[9],
        oem_id: [b[10], b[11], b[12], b[13], b[14], b[15]],
        oem_table_id: [b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23]],
        oem_revision: spec_u32(b, 24),
        creator_id: [b[28], b[29], b[30], b[31]],
        creator_revision: spec_u32(b, 32),
    }
}

} // verus!
