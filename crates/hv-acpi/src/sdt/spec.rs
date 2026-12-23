// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Spec functions for the System Description Table header and checksum.
use super::{HEADER_LEN, SdtHeader};
use crate::bytes::spec::*;
use vstd::prelude::*;

verus! {

/// The sum of `s` modulo 256. It's opaque, so that the proofs that only carry a table's checksum
/// don't unfold it.
#[verifier::opaque]
pub open spec fn spec_checksum(s: Seq<u8>) -> u8
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        ((spec_checksum(s.drop_last()) + s.last()) % 256) as u8
    }
}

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

/// The table at the start of `b`: its first `Length` bytes, if the header and the length fit in `b`.
pub open spec fn table_at(b: Seq<u8>) -> Option<Seq<u8>> {
    if b.len() >= HEADER_LEN && HEADER_LEN <= spec_u32(b, 4) <= b.len() {
        Some(b.subrange(0, spec_u32(b, 4) as int))
    } else {
        None
    }
}

/// `t` is a whole table with this signature, at least `min_len` bytes long, that sums to zero.
pub open spec fn is_table(t: Seq<u8>, signature: Seq<u8>, min_len: int) -> bool {
    &&& HEADER_LEN <= min_len <= t.len()
    &&& t.subrange(0, 4) == signature
    &&& spec_u32(t, 4) == t.len()
    &&& spec_checksum(t) == 0
}

/// `b` starts with a whole table with this signature, at least `min_len` bytes long, that sums to
/// zero.
pub open spec fn has_table(b: Seq<u8>, signature: Seq<u8>, min_len: int) -> bool {
    table_at(b) matches Some(t) && is_table(t, signature, min_len)
}

} // verus!
