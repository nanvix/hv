// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for field writes and checksums.
use crate::sdt::spec::spec_checksum;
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

/// The checksum of `a + b` is the sum of their checksums.
proof fn lemma_checksum_add(a: Seq<u8>, b: Seq<u8>)
    ensures
        spec_checksum(a + b) == (spec_checksum(a) + spec_checksum(b)) % 256,
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_checksum_add(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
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
    let pre = zeroed.subrange(0, at);
    let post = zeroed.subrange(at + 1, zeroed.len() as int);
    let v = sealed[at];
    assert((pre + seq![0u8]).drop_last() =~= pre);
    assert((pre + seq![v]).drop_last() =~= pre);
    assert(zeroed =~= (pre + seq![0u8]) + post);
    assert(sealed =~= (pre + seq![v]) + post);
    lemma_checksum_add(pre + seq![0u8], post);
    lemma_checksum_add(pre + seq![v], post);
}

} // verus!
