// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Little-endian field writes, byte copies, and checksums, for the tables that hv builds.
#[cfg(verus_keep_ghost)]
pub(crate) mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

#[cfg(verus_only)]
use crate::bytes::spec::{spec_u16, spec_u32, spec_u64};
#[cfg(verus_only)]
use crate::sdt::HEADER_LEN;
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
        final(out)@.subrange(off as int, off + 2) == spec::le16(v),
        spec_u16(final(out)@, off as int) == v,
{
    proof { proofs::lemma_u16(v) }
    out[off] = (v & 0xff) as u8;
    out[off + 1] = (v >> 8) as u8;
    assert(out@.subrange(off as int, off + 2) =~= spec::le16(v));
}

/// Writes `v` to `out[off..off + 4]`, little-endian.
pub(crate) fn write_u32(out: &mut [u8], off: usize, v: u32)
    requires
        off + 4 <= old(out).len(),
    ensures
        spec::same_outside(old(out)@, final(out)@, off as int, off + 4),
        final(out)@.subrange(off as int, off + 4) == spec::le32(v),
        spec_u32(final(out)@, off as int) == v,
{
    proof { proofs::lemma_u32(v) }
    write_u16(out, off, (v & 0xffff) as u16);
    let ghost low = out@;
    write_u16(out, off + 2, (v >> 16) as u16);
    assert(out@.subrange(off as int, off + 2) =~= low.subrange(off as int, off + 2));
    assert(out@.subrange(off as int, off + 4) =~= spec::le32(v));
}

/// Writes `v` to `out[off..off + 8]`, little-endian.
pub(crate) fn write_u64(out: &mut [u8], off: usize, v: u64)
    requires
        off + 8 <= old(out).len(),
    ensures
        spec::same_outside(old(out)@, final(out)@, off as int, off + 8),
        final(out)@.subrange(off as int, off + 8) == spec::le64(v),
        spec_u64(final(out)@, off as int) == v,
{
    proof { proofs::lemma_u64(v) }
    write_u32(out, off, (v & 0xffff_ffff) as u32);
    let ghost low = out@;
    write_u32(out, off + 4, (v >> 32) as u32);
    assert(out@.subrange(off as int, off + 4) =~= low.subrange(off as int, off + 4));
    assert(out@.subrange(off as int, off + 8) =~= spec::le64(v));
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

/// Sets the `Length` field of the table `out[off..end]`, and then its checksum.
pub(crate) fn finish(out: &mut [u8], off: usize, end: usize)
    requires
        off + HEADER_LEN <= end <= old(out).len(),
        end - off <= u32::MAX,
    ensures
        spec::same_outside(old(out)@, final(out)@, off + 4, off + 10),
        final(out)@[off + 8] == old(out)@[off + 8],
        spec::finished(final(out)@.subrange(off as int, end as int)),
{
    write_u32(out, off + 4, (end - off) as u32);
    let ghost written = out@;
    seal(out, off, end, off + 9);
    proof {
        let t = out@.subrange(off as int, end as int);
        assert forall|i: int| 4 <= i < 8 implies t[i] == written[off + i] by {
            assert(t[i] == out@[off + i]);
        }
        assert(spec_u32(t, 4) == spec_u32(written, off + 4));
    }
}

} // verus!
