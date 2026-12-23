// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the checksum loop and for table extraction.
use super::spec::*;
use crate::bytes::spec::*;
use vstd::prelude::*;

verus! {

pub(super) proof fn lemma_checksum_step(b: Seq<u8>, i: int)
    requires
        0 <= i < b.len(),
    ensures
        spec_checksum(b.subrange(0, i + 1)) == ((spec_checksum(b.subrange(0, i)) + b[i])
            % 256) as u8,
{
    reveal(spec_checksum);
    assert(b.subrange(0, i + 1).drop_last() =~= b.subrange(0, i));
}

pub(super) proof fn lemma_checksum_all(b: Seq<u8>)
    ensures
        spec_checksum(b.subrange(0, b.len() as int)) == spec_checksum(b),
{
    assert(b.subrange(0, b.len() as int) =~= b);
}

/// A prefix of `b` that covers the header has the same length field as `b`.
pub(super) proof fn lemma_table_prefix(b: Seq<u8>, t: Seq<u8>)
    requires
        8 <= t.len() <= b.len(),
        t == b.subrange(0, t.len() as int),
    ensures
        spec_u32(t, 4) == spec_u32(b, 4),
{
}

} // verus!
