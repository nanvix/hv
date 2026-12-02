// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Little-endian field writes, byte copies, and checksums, for the tables that hv builds.
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

#[cfg(verus_only)]
use crate::bytes::spec::{spec_u16, spec_u32};
use crate::sdt::checksum;
#[cfg(verus_only)]
use crate::sdt::spec::spec_checksum;
use vstd::prelude::*;

verus! {

/// Writes `v` to `out[off..off + 2]`, little-endian.
pub(crate) fn write_u16(out: &mut [u8], off: usize, v: u16)
    requires
        off + 2 <= old(out).len(),
    ensures
        spec::same_outside(old(out)@, final(out)@, off as int, off + 2),
        spec_u16(final(out)@, off as int) == v,
{
    proof { proofs::lemma_u16(v) }
    out[off] = (v & 0xff) as u8;
    out[off + 1] = (v >> 8) as u8;
}

/// Writes `v` to `out[off..off + 4]`, little-endian.
pub(crate) fn write_u32(out: &mut [u8], off: usize, v: u32)
    requires
        off + 4 <= old(out).len(),
    ensures
        spec::same_outside(old(out)@, final(out)@, off as int, off + 4),
        spec_u32(final(out)@, off as int) == v,
{
    proof { proofs::lemma_u32(v) }
    write_u16(out, off, (v & 0xffff) as u16);
    write_u16(out, off + 2, (v >> 16) as u16);
}

/// Copies `src` to `out[off..]`.
pub(crate) fn copy(out: &mut [u8], off: usize, src: &[u8])
    requires
        off + src.len() <= old(out).len(),
    ensures
        spec::same_outside(old(out)@, final(out)@, off as int, off + src.len()),
        final(out)@.subrange(off as int, off + src.len()) == src@,
{
    let mut i = 0;
    while i < src.len()
        invariant
            off + src.len() <= out.len(),
            i <= src.len(),
            spec::same_outside(old(out)@, out@, off as int, off + src.len()),
            forall|j: int| 0 <= j < i ==> out@[off + j] == src@[j],
        decreases src.len() - i,
    {
        out[off + i] = src[i];
        i += 1;
    }
    assert(out@.subrange(off as int, off + src.len()) =~= src@);
}

/// Sets `out[at]` so that `out[start..end]` sums to zero.
pub(crate) fn seal(out: &mut [u8], start: usize, end: usize, at: usize)
    requires
        start <= at < end <= old(out).len(),
    ensures
        spec::same_outside(old(out)@, final(out)@, at as int, at + 1),
        spec_checksum(final(out)@.subrange(start as int, end as int)) == 0,
{
    out[at] = 0;
    let ghost zeroed = out@.subrange(start as int, end as int);
    let sum = checksum(&out[start..end]);
    out[at] = 0u8.wrapping_sub(sum);
    proof {
        let sealed = out@.subrange(start as int, end as int);
        assert(sealed =~= zeroed.update(at - start, sealed[at - start]));
        proofs::lemma_seal(zeroed, at - start, sealed);
    }
}

} // verus!
