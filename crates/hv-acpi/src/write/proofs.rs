// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for field writes and checksums.
use super::spec::{le16, le32, le64, same_outside};
use crate::bytes::proofs::lemma_u32_at;
use crate::bytes::spec::{spec_u16, spec_u32, spec_u64};
use crate::sdt::spec::spec_checksum;
use vstd::arithmetic::div_mod::{lemma_add_mod_noop_right, lemma_small_mod};
use vstd::prelude::*;

verus! {

/// `v`'s low and high bytes fit in a `u8`, and put back together they give `v`.
pub(super) proof fn lemma_u16(v: u16)
    ensures
        v & 0xff <= 0xff,
        v >> 8 <= 0xff,
        (((v & 0xff) as u8) as u16) | ((((v >> 8) as u8) as u16) << 8) == v,
{
    assert(v & 0xff <= 0xff) by (bit_vector);
    assert(v >> 8 <= 0xff) by (bit_vector);
    assert((((v & 0xff) as u8) as u16) | ((((v >> 8) as u8) as u16) << 8) == v) by (bit_vector);
}

/// `v`'s low and high halves fit in a `u16`, and put back together they give `v`.
pub(super) proof fn lemma_u32(v: u32)
    ensures
        v & 0xffff <= 0xffff,
        v >> 16 <= 0xffff,
        (((v & 0xffff) as u16) as u32) | ((((v >> 16) as u16) as u32) << 16) == v,
{
    assert(v & 0xffff <= 0xffff) by (bit_vector);
    assert(v >> 16 <= 0xffff) by (bit_vector);
    assert((((v & 0xffff) as u16) as u32) | ((((v >> 16) as u16) as u32) << 16) == v)
        by (bit_vector);
}

/// `v`'s low and high halves fit in a `u32`, and put back together they give `v`.
pub(super) proof fn lemma_u64(v: u64)
    ensures
        v & 0xffff_ffff <= 0xffff_ffff,
        v >> 32 <= 0xffff_ffff,
        (((v & 0xffff_ffff) as u32) as u64) | ((((v >> 32) as u32) as u64) << 32) == v,
{
    assert(v & 0xffff_ffff <= 0xffff_ffff) by (bit_vector);
    assert(v >> 32 <= 0xffff_ffff) by (bit_vector);
    assert((((v & 0xffff_ffff) as u32) as u64) | ((((v >> 32) as u32) as u64) << 32) == v)
        by (bit_vector);
}

/// Reading back the little-endian bytes of `v` gives `v`.
pub(crate) proof fn lemma_le16(v: u16)
    ensures
        spec_u16(le16(v), 0) == v,
{
    lemma_u16(v);
}

pub(crate) proof fn lemma_le32(v: u32)
    ensures
        spec_u32(le32(v), 0) == v,
{
    let (low, high) = ((v & 0xffff) as u16, (v >> 16) as u16);
    lemma_u32(v);
    lemma_le16(low);
    lemma_le16(high);
    let b = le32(v);
    assert(spec_u16(b, 0) == spec_u16(le16(low), 0));
    assert(spec_u16(b, 2) == spec_u16(le16(high), 0));
}

pub(crate) proof fn lemma_le64(v: u64)
    ensures
        spec_u64(le64(v), 0) == v,
{
    let (low, high) = ((v & 0xffff_ffff) as u32, (v >> 32) as u32);
    lemma_u64(v);
    lemma_le32(low);
    lemma_le32(high);
    let b = le64(v);
    assert forall|x: int| 0 <= x < 4 implies #[trigger] b[0 + x] == le32(low)[0 + x] by {}
    assert forall|x: int| 0 <= x < 4 implies #[trigger] b[4 + x] == le32(high)[0 + x] by {}
    lemma_u32_at(b, 0, le32(low), 0, 4, 0);
    lemma_u32_at(b, 4, le32(high), 0, 4, 0);
}

/// Adding `x` and then `y` modulo 256 is adding `y` and then `x`.
proof fn lemma_add_mod_swap(sum: int, x: int, y: int)
    ensures
        ((sum + x) % 256 + y) % 256 == ((sum + y) % 256 + x) % 256,
{
    lemma_add_mod_noop_right(y, sum + x, 256);
    lemma_add_mod_noop_right(x, sum + y, 256);
}

/// Setting the zero byte `s[at]` to `v` adds `v` to the checksum.
proof fn lemma_checksum_set(s: Seq<u8>, at: int, v: u8)
    requires
        0 <= at < s.len(),
        s[at] == 0,
    ensures
        spec_checksum(s.update(at, v)) == (spec_checksum(s) + v) % 256,
    decreases s.len(),
{
    reveal(spec_checksum);
    let (front, set) = (s.drop_last(), s.update(at, v));
    if at == front.len() {
        assert(set.drop_last() =~= front);
        lemma_small_mod(spec_checksum(front) as nat, 256);
    } else {
        assert(set.drop_last() =~= front.update(at, v));
        lemma_checksum_set(front, at, v);
        lemma_add_mod_swap(spec_checksum(front) as int, v as int, s.last() as int);
    }
}

/// Setting the zero byte `zeroed[at]` to minus the checksum makes the bytes sum to zero.
pub(super) proof fn lemma_seal(zeroed: Seq<u8>, at: int, sealed: Seq<u8>)
    requires
        0 <= at < zeroed.len(),
        zeroed[at] == 0,
        sealed == zeroed.update(at, sealed[at]),
        (spec_checksum(zeroed) + sealed[at]) % 256 == 0,
    ensures
        spec_checksum(sealed) == 0,
{
    lemma_checksum_set(zeroed, at, sealed[at]);
}

/// Writing `chunk` to `before[end..]`, after the bytes `before[start..end]` that some `total`
/// starts with, extends them by `chunk`, and leaves `before[header..start]` alone.
pub(crate) proof fn lemma_append(
    before: Seq<u8>,
    after: Seq<u8>,
    header: int,
    start: int,
    end: int,
    chunk: Seq<u8>,
    rest: Seq<u8>,
    total: Seq<u8>,
)
    requires
        0 <= header <= start <= end,
        end + chunk.len() <= before.len(),
        same_outside(before, after, end, end + chunk.len()),
        after.subrange(end, end + chunk.len()) == chunk,
        before.subrange(start, end) + (chunk + rest) == total,
    ensures
        after.subrange(start, end + chunk.len()) + rest == total,
        after.subrange(header, start) == before.subrange(header, start),
{
    let done = before.subrange(start, end);
    assert(after.subrange(start, end + chunk.len()) =~= done + chunk);
    assert((done + chunk) + rest =~= done + (chunk + rest));
    assert(after.subrange(header, start) =~= before.subrange(header, start));
}

/// After `finish`, the table `sealed[off..end]` has the first `fixed` bytes of `t`, apart from its
/// length and checksum, and then the bytes that `copied` holds after them.
pub(crate) proof fn lemma_finished(
    copied: Seq<u8>,
    sealed: Seq<u8>,
    t: Seq<u8>,
    off: int,
    end: int,
    fixed: int,
)
    requires
        0 <= off,
        10 <= fixed <= t.len(),
        off + fixed <= end <= copied.len(),
        copied.subrange(off, off + fixed) == t.subrange(0, fixed),
        same_outside(copied, sealed, off + 4, off + 10),
        sealed[off + 8] == copied[off + 8],
    ensures
        ({
            let c = sealed.subrange(off, end);
            &&& c.subrange(0, 4) == t.subrange(0, 4)
            &&& c[8] == t[8]
            &&& c.subrange(10, fixed) == t.subrange(10, fixed)
            &&& c.subrange(fixed, c.len() as int) == copied.subrange(off + fixed, end)
        }),
        same_outside(copied, sealed, off, end),
{
    let c = sealed.subrange(off, end);
    assert forall|i: int| 0 <= i < fixed && !(4 <= i < 8) && i != 9 implies #[trigger] c[i]
        == t[i] by {
        assert(c[i] == sealed[off + i]);
        assert(copied.subrange(off, off + fixed)[i] == copied[off + i]);
        assert(t.subrange(0, fixed)[i] == t[i]);
    }
    assert(c.subrange(0, 4) =~= t.subrange(0, 4));
    assert(c.subrange(10, fixed) =~= t.subrange(10, fixed));
    assert(c.subrange(fixed, c.len() as int) =~= copied.subrange(off + fixed, end));
}

} // verus!
