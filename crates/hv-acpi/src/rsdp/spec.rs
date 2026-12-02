// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The RSDP layout (ACPI 6.5 Table 5.3).
use super::{Rsdp, SIGNATURE, V1_LEN, V2_LEN};
use crate::bytes::spec::*;
use crate::sdt::spec::spec_checksum;
use vstd::prelude::*;

verus! {

pub open spec fn valid_rsdp(b: Seq<u8>) -> bool {
    &&& b.len() >= V1_LEN
    &&& b.subrange(0, 8) == SIGNATURE@
    &&& spec_checksum(b.subrange(0, V1_LEN as int)) == 0
    &&& b[15] >= 2 ==> b.len() >= V2_LEN && spec_checksum(b.subrange(0, V2_LEN as int)) == 0
}

pub open spec fn spec_rsdp(b: Seq<u8>) -> Rsdp {
    Rsdp {
        oem_id: [b[9], b[10], b[11], b[12], b[13], b[14]],
        revision: b[15],
        rsdt_address: spec_u32(b, 16),
        xsdt_address: if b[15] >= 2 {
            Some(spec_u64(b, 24))
        } else {
            None
        },
    }
}

} // verus!
