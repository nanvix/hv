// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for vector sets.

use vstd::prelude::*;
use vstd::std_specs::bits::u64_leading_zeros;

use hv_hwspec::bits::bit;
use hv_hwspec::lapic::access::vector_word;
use hv_hwspec::lapic::highest;
use hv_hwspec::lapic::proofs::lemma_highest;

use super::VectorSet;
use super::spec::flag;

verus! {

broadcast use vstd::std_specs::bits::axiom_u64_leading_zeros;

/// A set's view holds one flag per vector.
pub broadcast proof fn lemma_view_len(s: VectorSet)
    ensures
        #[trigger] s@.len() == 256,
{
}

/// Setting bit `b` of `x` sets it and keeps every other bit, and clearing it clears it and keeps
/// every other bit.
proof fn lemma_bit(x: u64, b: u64, c: u64)
    requires
        b < 64,
        c < 64,
    ensures
        (x | 1u64 << b) & 1u64 << c != 0 <==> c == b || x & 1u64 << c != 0,
        x & !(1u64 << b) & 1u64 << c != 0 <==> c != b && x & 1u64 << c != 0,
{
    assert((x | 1u64 << b) & 1u64 << c != 0 <==> c == b || x & 1u64 << c != 0) by (bit_vector)
        requires
            b < 64,
            c < 64,
    ;
    assert(x & !(1u64 << b) & 1u64 << c != 0 <==> c != b && x & 1u64 << c != 0) by (bit_vector)
        requires
            b < 64,
            c < 64,
    ;
}

/// Four zero words hold no vector.
pub(super) proof fn lemma_empty(s: VectorSet)
    requires
        s.words@ == seq![0u64, 0u64, 0u64, 0u64],
    ensures
        s@ == Seq::new(256, |_v: int| false),
{
    assert forall|v: int| 0 <= v < 256 implies !flag(s.words, v) by {
        let b = (v % 64) as u64;
        assert(0u64 & 1u64 << b == 0) by (bit_vector);
    }
    assert(s@ =~= Seq::new(256, |_v: int| false));
}

/// Setting or clearing vector `v`'s bit in its word changes only `v`'s flag.
pub(super) proof fn lemma_update(before: VectorSet, after: VectorSet, v: u8, value: bool)
    requires
        after.words@ == before.words@.update(
            v as int / 64,
            if value {
                before.words@[v as int / 64] | 1u64 << (v % 64) as u64
            } else {
                before.words@[v as int / 64] & !(1u64 << (v % 64) as u64)
            },
        ),
    ensures
        after@ == before@.update(v as int, value),
{
    assert forall|w: int| 0 <= w < 256 implies #[trigger] flag(after.words, w) == if w == v {
        value
    } else {
        flag(before.words, w)
    } by {
        if w / 64 == v as int / 64 {
            lemma_bit(before.words@[w / 64], (v % 64) as u64, (w % 64) as u64);
        }
    }
    assert(after@ =~= before@.update(v as int, value));
}

/// A zero word holds none of its 64 vectors.
pub(super) proof fn lemma_zero_word(s: VectorSet, i: int)
    requires
        0 <= i < 4,
        s.words@[i] == 0,
    ensures
        forall|w: int| 64 * i <= w < 64 * (i + 1) ==> !s@[w],
{
    assert forall|w: int| 64 * i <= w < 64 * (i + 1) implies !s@[w] by {
        let b = (w % 64) as u64;
        assert(0u64 & 1u64 << b == 0) by (bit_vector);
    }
}

/// When word `i` is the highest nonzero word, the set's highest vector is its highest set bit,
/// which its leading zeros give.
pub(super) proof fn lemma_highest_in_word(s: VectorSet, i: int)
    requires
        0 <= i < 4,
        s.words@[i] != 0,
        forall|w: int| 64 * (i + 1) <= w < 256 ==> !s@[w],
    ensures
        u64_leading_zeros(s.words@[i]) < 64,
        highest(s@) == Some((64 * i + 63 - u64_leading_zeros(s.words@[i])) as u8),
{
    let word = s.words@[i];
    let top = (63 - u64_leading_zeros(word)) as u64;
    assert((word >> top) & 1u64 != 0u64);
    assert(word & 1u64 << top != 0) by (bit_vector)
        requires
            (word >> top) & 1u64 != 0u64,
    ;
    let v = 64 * i + top;
    assert(s@[v]);
    assert forall|w: int| v < w < 256 implies !s@[w] by {
        if w < 64 * (i + 1) {
            let j = (w % 64) as u64;
            assert((word >> j) & 1u64 == 0u64);
            assert(word & 1u64 << j == 0) by (bit_vector)
                requires
                    (word >> j) & 1u64 == 0u64,
            ;
        }
    }
    lemma_highest(s@);
}

/// A set that holds no vector has no highest one.
pub(super) proof fn lemma_empty_highest(s: VectorSet)
    requires
        forall|w: int| 0 <= w < 256 ==> !s@[w],
    ensures
        highest(s@) is None,
{
    lemma_highest(s@);
}

/// Word `k` of a set, half of its 64-bit word `k / 2`, holds its flags for vectors 32k to
/// 32k + 31.
pub(super) proof fn lemma_word(s: VectorSet, k: u8, r: u32)
    requires
        k < 8,
        r == (s.words@[k as int / 2] >> (32 * (k % 2)) as u64) as u32,
    ensures
        vector_word(s@, k, r as u64),
{
    let word = s.words@[k as int / 2];
    let shift = (32 * (k % 2)) as u64;
    assert((r as u64) >> 32u64 == 0) by (bit_vector);
    assert forall|j: u64| j < 32 implies #[trigger] bit(r as u64, j) == s@[32 * k + j] by {
        assert(bit(r as u64, j) == (word & 1u64 << ((shift + j) as u64) != 0)) by (bit_vector)
            requires
                r == (word >> shift) as u32,
                shift == 0 || shift == 32,
                j < 32,
        ;
        assert((32 * k + j) / 64 == k as int / 2 && (32 * k + j) % 64 == shift + j)
            by (nonlinear_arith)
            requires
                k < 8,
                j < 32,
                shift == 32 * (k % 2),
        ;
    }
}

/// A word packed from two halves gives them back: the low half, and the high half shifted
/// down by 32.
pub(super) proof fn lemma_halves(lo: u32, hi: u32)
    ensures
        ((lo as u64 | (hi as u64) << 32u64) >> 0u64) as u32 == lo,
        ((lo as u64 | (hi as u64) << 32u64) >> 32u64) as u32 == hi,
{
    assert(((lo as u64 | (hi as u64) << 32u64) >> 0u64) as u32 == lo) by (bit_vector);
    assert(((lo as u64 | (hi as u64) << 32u64) >> 32u64) as u32 == hi) by (bit_vector);
}

} // verus!
