// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the page accessors.

use vstd::prelude::*;

use hv_spec::abi::decode::{le_u16, le_u32, le_u64};

use super::spec::le_bytes;

verus! {

/// Writing the bytes of `v` one by one at `off` puts `le_bytes(v)` there, which reads back as
/// `v`.
pub(super) proof fn lemma_write_u64(before: Seq<u8>, after: Seq<u8>, off: int, v: u64)
    requires
        0 <= off,
        off + 8 <= before.len(),
        after == before.update(off, v as u8).update(off + 1, (v >> 8u64) as u8).update(
            off + 2,
            (v >> 16u64) as u8,
        ).update(off + 3, (v >> 24u64) as u8).update(off + 4, (v >> 32u64) as u8).update(
            off + 5,
            (v >> 40u64) as u8,
        ).update(off + 6, (v >> 48u64) as u8).update(off + 7, (v >> 56u64) as u8),
    ensures
        after == before.take(off) + le_bytes(v) + before.skip(off + 8),
        le_u64(after, off) == v,
{
    assert(after =~= before.take(off) + le_bytes(v) + before.skip(off + 8));
    let (b0, b1, b2, b3) = (after[off], after[off + 1], after[off + 2], after[off + 3]);
    let (b4, b5, b6, b7) = (after[off + 4], after[off + 5], after[off + 6], after[off + 7]);
    assert(le_u64(after, off) == (((b0 as u16 | (b1 as u16) << 8) as u32 | ((b2 as u16 | (b3 as u16)
        << 8) as u32) << 16) as u64 | (((b4 as u16 | (b5 as u16) << 8) as u32 | ((b6 as u16 | (
    b7 as u16) << 8) as u32) << 16) as u64) << 32));
    assert((((b0 as u16 | (b1 as u16) << 8) as u32 | ((b2 as u16 | (b3 as u16) << 8) as u32)
        << 16) as u64 | (((b4 as u16 | (b5 as u16) << 8) as u32 | ((b6 as u16 | (b7 as u16)
        << 8) as u32) << 16) as u64) << 32) == v) by (bit_vector)
        requires
            b0 == v as u8,
            b1 == (v >> 8u64) as u8,
            b2 == (v >> 16u64) as u8,
            b3 == (v >> 24u64) as u8,
            b4 == (v >> 32u64) as u8,
            b5 == (v >> 40u64) as u8,
            b6 == (v >> 48u64) as u8,
            b7 == (v >> 56u64) as u8,
    ;
}

} // verus!
