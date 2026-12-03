// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Little-endian reads and writes of the fields of byte-level records, such as the firmware's
//! memory map and the root kernel's boot parameters.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;
#[cfg(verus_only)]
use spec::{le_u16, le_u32, le_u64, unchanged};

verus! {

/// The little-endian `u16` at `b[off..off + 2]`.
pub fn read_u16(b: &[u8], off: usize) -> (r: u16)
    requires
        off + 2 <= b.len(),
    ensures
        r == le_u16(b@, off as int),
{
    (b[off] as u16) | ((b[off + 1] as u16) << 8)
}

/// The little-endian `u32` at `b[off..off + 4]`.
pub fn read_u32(b: &[u8], off: usize) -> (r: u32)
    requires
        off + 4 <= b.len(),
    ensures
        r == le_u32(b@, off as int),
{
    (read_u16(b, off) as u32) | ((read_u16(b, off + 2) as u32) << 16)
}

/// The little-endian `u64` at `b[off..off + 8]`.
pub fn read_u64(b: &[u8], off: usize) -> (r: u64)
    requires
        off + 8 <= b.len(),
    ensures
        r == le_u64(b@, off as int),
{
    (read_u32(b, off) as u64) | ((read_u32(b, off + 4) as u64) << 32)
}

/// Writes `v` to `b[off]`, and leaves the other bytes alone.
pub fn write_u8(b: &mut [u8], off: usize, v: u8)
    requires
        off < old(b).len(),
    ensures
        final(b)@[off as int] == v,
        unchanged(old(b)@, final(b)@, off as int, 1),
{
    b[off] = v;
}

/// Writes `v` to `b[off..off + 2]`, little-endian, and leaves the other bytes alone.
pub fn write_u16(b: &mut [u8], off: usize, v: u16)
    requires
        off + 2 <= old(b).len(),
    ensures
        le_u16(final(b)@, off as int) == v,
        unchanged(old(b)@, final(b)@, off as int, 2),
{
    b[off] = v as u8;
    b[off + 1] = (v >> 8) as u8;
    proof {
        proofs::lemma_u16(v);
    }
}

/// Writes `v` to `b[off..off + 4]`, little-endian, and leaves the other bytes alone.
pub fn write_u32(b: &mut [u8], off: usize, v: u32)
    requires
        off + 4 <= old(b).len(),
    ensures
        le_u32(final(b)@, off as int) == v,
        unchanged(old(b)@, final(b)@, off as int, 4),
{
    write_u16(b, off, v as u16);
    write_u16(b, off + 2, (v >> 16) as u16);
    proof {
        proofs::lemma_u32(v);
    }
}

/// Writes `v` to `b[off..off + 8]`, little-endian, and leaves the other bytes alone.
pub fn write_u64(b: &mut [u8], off: usize, v: u64)
    requires
        off + 8 <= old(b).len(),
    ensures
        le_u64(final(b)@, off as int) == v,
        unchanged(old(b)@, final(b)@, off as int, 8),
{
    write_u32(b, off, v as u32);
    write_u32(b, off + 4, (v >> 32) as u32);
    proof {
        proofs::lemma_u64(v);
    }
}

/// Copies `src` to `b[off..off + src.len()]`, and leaves the other bytes alone.
pub fn write_bytes(b: &mut [u8], off: usize, src: &[u8])
    requires
        off + src.len() <= old(b).len(),
    ensures
        final(b)@.subrange(off as int, off + src.len()) == src@,
        unchanged(old(b)@, final(b)@, off as int, src.len() as int),
{
    let ghost start = b@;
    let mut i = 0;
    while i < src.len()
        invariant
            i <= src.len(),
            off + src.len() <= b.len(),
            unchanged(start, b@, off as int, i as int),
            forall|k: int| 0 <= k < i ==> #[trigger] b@[off + k] == src@[k],
        decreases src.len() - i,
    {
        b[off + i] = src[i];
        i += 1;
    }
    proof {
        assert forall|k: int| 0 <= k < src.len() implies b@.subrange(off as int, off + src.len())[k]
            == src@[k] by {
            assert(b@[off + k] == src@[k]);
        }
        assert(b@.subrange(off as int, off + src.len()) =~= src@);
    }
}

} // verus!
