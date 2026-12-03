// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Writing a value's bytes and reading them back gives the value, and bytes that a write leaves
//! alone read the same.

use vstd::prelude::*;

use super::spec::{le_u32, le_u64, unchanged};

verus! {

/// A `u64` that a write of `n` bytes at `off` doesn't touch reads the same.
pub proof fn lemma_unchanged_u64(old: Seq<u8>, new: Seq<u8>, off: int, n: int, at: int)
    requires
        unchanged(old, new, off, n),
        0 <= at,
        at + 8 <= old.len(),
        at + 8 <= off || off + n <= at,
    ensures
        le_u64(new, at) == le_u64(old, at),
{
}

/// A `u32` that a write of `n` bytes at `off` doesn't touch reads the same.
pub proof fn lemma_unchanged_u32(old: Seq<u8>, new: Seq<u8>, off: int, n: int, at: int)
    requires
        unchanged(old, new, off, n),
        0 <= at,
        at + 4 <= old.len(),
        at + 4 <= off || off + n <= at,
    ensures
        le_u32(new, at) == le_u32(old, at),
{
}

#[verifier::bit_vector]
pub proof fn lemma_u16(v: u16)
    ensures
        ((v as u8) as u16) | ((((v >> 8u16) as u8) as u16) << 8u16) == v,
{
}

#[verifier::bit_vector]
pub proof fn lemma_u32(v: u32)
    ensures
        ((v as u16) as u32) | ((((v >> 16u32) as u16) as u32) << 16u32) == v,
{
}

#[verifier::bit_vector]
pub proof fn lemma_u64(v: u64)
    ensures
        ((v as u32) as u64) | ((((v >> 32u64) as u32) as u64) << 32u64) == v,
{
}

} // verus!
