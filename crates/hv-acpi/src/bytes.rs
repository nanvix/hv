// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Little-endian field reads.
#[cfg(verus_keep_ghost)]
pub(crate) mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

use vstd::prelude::*;

verus! {

pub(crate) fn read_u16(b: &[u8], off: usize) -> (r: u16)
    requires
        off + 2 <= b.len(),
    ensures
        r == spec::spec_u16(b@, off as int),
{
    (b[off] as u16) | ((b[off + 1] as u16) << 8)
}

pub(crate) fn read_u32(b: &[u8], off: usize) -> (r: u32)
    requires
        off + 4 <= b.len(),
    ensures
        r == spec::spec_u32(b@, off as int),
{
    (read_u16(b, off) as u32) | ((read_u16(b, off + 2) as u32) << 16)
}

pub(crate) fn read_u64(b: &[u8], off: usize) -> (r: u64)
    requires
        off + 8 <= b.len(),
    ensures
        r == spec::spec_u64(b@, off as int),
{
    (read_u32(b, off) as u64) | ((read_u32(b, off + 4) as u64) << 32)
}

/// Whether `b[off..]` starts with `expected`. The caller ensures that `b` holds the whole range:
/// `off + expected.len() <= b.len()`.
pub(crate) fn starts_with(b: &[u8], off: usize, expected: &[u8]) -> (r: bool)
    requires
        off + expected.len() <= b.len(),
    ensures
        r == (b@.subrange(off as int, off + expected@.len()) == expected@),
{
    let mut i = 0;
    while i < expected.len()
        invariant
            off + expected.len() <= b.len(),
            i <= expected.len(),
            forall|j: int| 0 <= j < i ==> b@[off + j] == expected@[j],
        decreases expected.len() - i,
    {
        if b[off + i] != expected[i] {
            assert(b@.subrange(off as int, off + expected@.len())[i as int] != expected@[i as int]);
            return false;
        }
        i += 1;
    }
    assert(b@.subrange(off as int, off + expected@.len()) =~= expected@);
    true
}

} // verus!
