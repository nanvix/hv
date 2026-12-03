// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for little-endian fields.
use super::spec::*;
use vstd::prelude::*;

verus! {

/// The fields at `off` of two byte ranges that hold the same `len` bytes are equal.
pub(crate) proof fn lemma_u16_at(a: Seq<u8>, i: int, b: Seq<u8>, j: int, len: int, off: int)
    requires
        0 <= off,
        off + 2 <= len,
        forall|x: int| 0 <= x < len ==> #[trigger] a[i + x] == b[j + x],
    ensures
        spec_u16(a, i + off) == spec_u16(b, j + off),
{
    assert(a[i + off] == b[j + off]);
    assert(a[i + (off + 1)] == b[j + (off + 1)]);
}

pub(crate) proof fn lemma_u32_at(a: Seq<u8>, i: int, b: Seq<u8>, j: int, len: int, off: int)
    requires
        0 <= off,
        off + 4 <= len,
        forall|x: int| 0 <= x < len ==> #[trigger] a[i + x] == b[j + x],
    ensures
        spec_u32(a, i + off) == spec_u32(b, j + off),
{
    lemma_u16_at(a, i, b, j, len, off);
    lemma_u16_at(a, i, b, j, len, off + 2);
}

pub(crate) proof fn lemma_u64_at(a: Seq<u8>, i: int, b: Seq<u8>, j: int, len: int, off: int)
    requires
        0 <= off,
        off + 8 <= len,
        forall|x: int| 0 <= x < len ==> #[trigger] a[i + x] == b[j + x],
    ensures
        spec_u64(a, i + off) == spec_u64(b, j + off),
{
    lemma_u32_at(a, i, b, j, len, off);
    lemma_u32_at(a, i, b, j, len, off + 4);
}

} // verus!
