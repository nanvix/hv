// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the page accessors.

use vstd::arithmetic::div_mod::{
    lemma_div_multiples_vanish_fancy, lemma_mod_breakdown, lemma_mod_mod,
};
use vstd::arithmetic::power::{lemma_pow_positive, pow};
use vstd::prelude::*;

use hv_spec::abi::decode::{le_u16, le_u32, le_u64};
use hv_spec::abi::encode;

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

/// The bytes of `v` are hv-spec's 8 little-endian bytes of `v`.
pub proof fn lemma_le_bytes(v: u64)
    ensures
        le_bytes(v) == encode::le_bytes(v as nat, 8),
{
    reveal_with_fuel(encode::le_bytes, 9);
    assert(v as u8 == (v % 256) as u8) by (bit_vector);
    assert((v >> 8u64) as u8 == (v / 256 % 256) as u8) by (bit_vector);
    assert((v >> 16u64) as u8 == (v / 256 / 256 % 256) as u8) by (bit_vector);
    assert((v >> 24u64) as u8 == (v / 256 / 256 / 256 % 256) as u8) by (bit_vector);
    assert((v >> 32u64) as u8 == (v / 256 / 256 / 256 / 256 % 256) as u8) by (bit_vector);
    assert((v >> 40u64) as u8 == (v / 256 / 256 / 256 / 256 / 256 % 256) as u8) by (bit_vector);
    assert((v >> 48u64) as u8 == (v / 256 / 256 / 256 / 256 / 256 / 256 % 256) as u8)
        by (bit_vector);
    assert((v >> 56u64) as u8 == (v / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256) as u8)
        by (bit_vector);
    assert(le_bytes(v) =~= encode::le_bytes(v as nat, 8));
}

/// hv-spec's `n` little-endian bytes of `v` are those of `v` modulo 256^n.
pub proof fn lemma_le_bytes_mod(v: nat, n: nat)
    ensures
        pow(256, n) > 0,
        encode::le_bytes(v, n) == encode::le_bytes((v as int % pow(256, n)) as nat, n),
    decreases n,
{
    lemma_pow_positive(256, n);
    if n > 0 {
        let m = (n - 1) as nat;
        let p = pow(256, m);
        lemma_pow_positive(256, m);
        assert(pow(256, n) == 256 * p) by {
            reveal(pow);
        }
        let w = (v as int % pow(256, n)) as nat;
        lemma_mod_mod(v as int, 256, p);
        lemma_mod_breakdown(v as int, 256, p);
        lemma_div_multiples_vanish_fancy((v as int / 256) % p, v as int % 256, 256);
        assert(w % 256 == v % 256);
        assert(w / 256 == (v / 256) % (p as nat));
        lemma_le_bytes_mod(v / 256, m);
        assert(encode::le_bytes(w, n) == seq![(w % 256) as u8] + encode::le_bytes(w / 256, m));
        assert(encode::le_bytes(v, n) == seq![(v % 256) as u8] + encode::le_bytes(v / 256, m));
    }
}

} // verus!
