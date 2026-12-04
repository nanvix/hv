// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about a slot's event words: how bits join them, how many they hold, and what a read of
//! all of them reports.

use vstd::prelude::*;

use vstd::std_specs::bits::{axiom_u64_leading_zeros, u64_leading_zeros};

use hv_virt::event::spec::highest;

use super::protocol::{grown, within};
use super::spec::{ALL, after, asserted, collected, count, low, ones, quiet, vectors};
use super::{Entry, WORDS};

verus! {

/// A word's bits are within it, and stay within a word that gains bits.
pub proof fn lemma_within(a: u64, b: u64, bits: u64)
    ensures
        within(a, a),
        within(a, b) ==> within(a, b | bits),
{
    assert(a & !a == 0) by (bit_vector);
    assert(a & !b == 0 ==> a & !(b | bits) == 0) by (bit_vector);
}

/// `within` orders words: it's transitive and antisymmetric, and every word is within all ones.
pub proof fn lemma_within_order(a: u64, b: u64, c: u64)
    ensures
        within(a, b) && within(b, c) ==> within(a, c),
        within(a, b) && within(b, a) ==> a == b,
        within(a, ALL),
{
    assert(a & !b == 0 && b & !c == 0 ==> a & !c == 0) by (bit_vector);
    assert(a & !b == 0 && b & !a == 0 ==> a == b) by (bit_vector);
    assert(a & !0xffff_ffff_ffff_ffffu64 == 0) by (bit_vector);
}

/// A word has at most `n` of its bits below bit `n` set, and all ones has all of them.
pub proof fn lemma_ones_bound(w: u64, n: nat)
    requires
        n <= 64,
    ensures
        ones(w, n) <= n,
        ones(ALL, n) == n,
    decreases n,
{
    if n > 0 {
        lemma_ones_bound(w, (n - 1) as nat);
        let k = (n - 1) as u64;
        assert(k < 64 ==> (0xffff_ffff_ffff_ffffu64 >> k) & 1 == 1) by (bit_vector);
    }
}

/// A word within another has no more of its bits below bit `n` set, and as many only if the two
/// agree below bit `n`.
pub proof fn lemma_ones_within(a: u64, b: u64, n: nat)
    requires
        n <= 64,
        within(a, b),
    ensures
        ones(a, n) <= ones(b, n),
        ones(a, n) == ones(b, n) ==> a & low(n) == b & low(n),
    decreases n,
{
    if n == 0 {
        assert(a & !(0xffff_ffff_ffff_ffffu64 << 0u64) == 0 && b & !(0xffff_ffff_ffff_ffffu64
            << 0u64) == 0) by (bit_vector);
    } else {
        let m = (n - 1) as nat;
        let k = m as u64;
        lemma_ones_within(a, b, m);
        assert(k < 64 && a & !b == 0 && (a >> k) & 1 == 1 ==> (b >> k) & 1 == 1) by (bit_vector);
        assert(k < 64 ==> (a >> k) & 1 == 1 || (a >> k) & 1 == 0) by (bit_vector);
        assert(k < 64 ==> (b >> k) & 1 == 1 || (b >> k) & 1 == 0) by (bit_vector);
        if ones(a, n) == ones(b, n) {
            assert((a >> k) & 1 == (b >> k) & 1);
            assert(k < 64 && a & !(0xffff_ffff_ffff_ffffu64 << k) == b & !(0xffff_ffff_ffff_ffffu64
                << k) && (a >> k) & 1 == (b >> k) & 1 ==> a & !(0xffff_ffff_ffff_ffffu64 << add(
                k,
                1,
            )) == b & !(0xffff_ffff_ffff_ffffu64 << add(k, 1))) by (bit_vector);
            assert(add(k, 1) == n as u64);
        }
    }
}

/// A word within another holds no more bits, and as many only if it's the same word.
pub proof fn lemma_word_grown(a: u64, b: u64)
    requires
        within(a, b),
    ensures
        ones(a, 64) <= ones(b, 64) <= 64,
        ones(a, 64) == ones(b, 64) ==> a == b,
        ones(a, 64) == 64 ==> a == ALL,
{
    let all = 0xffff_ffff_ffff_ffffu64;
    lemma_ones_bound(b, 64);
    lemma_ones_within(a, b, 64);
    lemma_within_order(a, all, all);
    lemma_ones_within(a, all, 64);
    assert(a & !(all << 64u64) == a && b & !(all << 64u64) == b && all & !(all << 64u64) == all)
        by (bit_vector);
}

/// Event words within others hold no more bits, and fewer unless they're the same words.
pub proof fn lemma_count_grown(a: Seq<u64>, b: Seq<u64>)
    requires
        grown(a, b),
    ensures
        count(a) <= count(b),
        a != b ==> count(a) < count(b),
{
    assert(within(a[0], b[0]) && within(a[1], b[1]) && within(a[2], b[2]) && within(a[3], b[3])
        && within(a[4], b[4]));
    lemma_word_grown(a[0], b[0]);
    lemma_word_grown(a[1], b[1]);
    lemma_word_grown(a[2], b[2]);
    lemma_word_grown(a[3], b[3]);
    lemma_word_grown(a[4], b[4]);
    if count(a) == count(b) {
        assert forall|i: int| 0 <= i < WORDS implies #[trigger] a[i] == b[i] by {
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
        }
        assert(a =~= b);
    }
}

/// Event words that hold every bit are all ones.
pub proof fn lemma_count_full(v: Seq<u64>)
    requires
        v.len() == WORDS,
        count(v) >= 64 * WORDS,
    ensures
        forall|i: int| 0 <= i < WORDS ==> #[trigger] v[i] == ALL,
{
    lemma_within_order(v[0], ALL, ALL);
    lemma_within_order(v[1], ALL, ALL);
    lemma_within_order(v[2], ALL, ALL);
    lemma_within_order(v[3], ALL, ALL);
    lemma_within_order(v[4], ALL, ALL);
    lemma_word_grown(v[0], ALL);
    lemma_word_grown(v[1], ALL);
    lemma_word_grown(v[2], ALL);
    lemma_word_grown(v[3], ALL);
    lemma_word_grown(v[4], ALL);
    assert forall|i: int| 0 <= i < WORDS implies #[trigger] v[i] == ALL by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
}

/// With word `i` the highest of the external interrupts' words that isn't 0, its highest bit is
/// the highest external interrupt that the words assert, `v`.
pub proof fn lemma_highest(words: Seq<u64>, i: int, v: u8)
    requires
        words.len() == WORDS,
        1 <= i < WORDS,
        words[i] != 0,
        forall|j: int| i < j < WORDS ==> words[j] == 0,
        v as int == (i - 1) * 64 + 63 - u64_leading_zeros(words[i]),
    ensures
        highest(vectors(words), Some(v)),
{
    broadcast use vstd::set_lib::range_set_properties;

    let w = words[i];
    axiom_u64_leading_zeros(w);
    let b = (63 - u64_leading_zeros(w)) as u64;
    assert(b < 64 && sub(63u64, u64_leading_zeros(w) as u64) == b);
    assert((w >> b) & 1 != 0 ==> (w >> b) & 1 == 1) by (bit_vector);
    assert((v as nat) / 64 == i - 1 && (v as nat) % 64 == b);
    assert(asserted(words, v as nat));
    assert forall|u: nat| #[trigger] vectors(words).contains(u) implies u <= v by {
        let j = (1 + u / 64) as int;
        let s = (u % 64) as u64;
        assert(asserted(words, u));
        if j > i {
            let z = words[j];
            assert(z == 0 ==> (z >> s) & 1 == 0) by (bit_vector);
        } else if j == i && s > b {
            assert(64 - u64_leading_zeros(w) <= s < 64);
            assert((w >> s) & 1u64 == 0u64);
        }
    }
}

/// With the external interrupts' words all 0, the words assert no external interrupt.
pub proof fn lemma_none(words: Seq<u64>)
    requires
        words.len() == WORDS,
        forall|j: int| 1 <= j < WORDS ==> words[j] == 0,
    ensures
        highest(vectors(words), None),
{
    assert forall|u: nat| !(#[trigger] vectors(words).contains(u)) by {
        if u < 256 {
            let z = words[(1 + u / 64) as int];
            let s = (u % 64) as u64;
            assert(z == 0 ==> (z >> s) & 1 == 0) by (bit_vector);
        }
    }
    assert(vectors(words) =~= Set::<nat>::empty());
}

/// Event words grow from themselves.
pub proof fn lemma_grown_refl(a: Seq<u64>)
    requires
        a.len() == WORDS,
    ensures
        grown(a, a),
{
    assert forall|i: int| 0 <= i < WORDS implies within(#[trigger] a[i], a[i]) by {
        lemma_within(a[i], a[i], 0);
    }
}

/// Growing is transitive.
pub proof fn lemma_grown_trans(a: Seq<u64>, b: Seq<u64>, c: Seq<u64>)
    requires
        grown(a, b),
        grown(b, c),
    ensures
        grown(a, c),
{
    assert forall|i: int| 0 <= i < WORDS implies within(#[trigger] a[i], c[i]) by {
        lemma_within_order(a[i], b[i], c[i]);
    }
}

/// An entry is after itself.
pub proof fn lemma_after_refl(a: Entry)
    requires
        a.value().words.len() == WORDS,
    ensures
        after(a, a),
{
    lemma_grown_refl(a.value().words);
}

/// `after` is transitive, and with no clearing write between the outer entries, there was none
/// between either pair.
pub proof fn lemma_after_trans(a: Entry, b: Entry, c: Entry)
    requires
        after(a, b),
        after(b, c),
    ensures
        after(a, c),
        quiet(a, c) ==> quiet(a, b) && quiet(b, c),
{
    if quiet(a, c) {
        lemma_grown_trans(a.value().words, b.value().words, c.value().words);
    }
}

/// Reads of the words in order, each at an entry after the one before, found the values that
/// `collected` describes.
pub proof fn lemma_collected(
    e0: Entry,
    e1: Entry,
    e2: Entry,
    e3: Entry,
    e4: Entry,
    values: Seq<u64>,
)
    requires
        values.len() == WORDS,
        after(e0, e1),
        after(e1, e2),
        after(e2, e3),
        after(e3, e4),
        e0.value().words.len() == WORDS && e0.value().words[0] == values[0],
        e1.value().words.len() == WORDS && e1.value().words[1] == values[1],
        e2.value().words.len() == WORDS && e2.value().words[2] == values[2],
        e3.value().words.len() == WORDS && e3.value().words[3] == values[3],
        e4.value().words.len() == WORDS && e4.value().words[4] == values[4],
    ensures
        collected(values, e0, e4),
{
    lemma_after_trans(e0, e1, e2);
    lemma_after_trans(e0, e2, e3);
    lemma_after_trans(e0, e3, e4);
    lemma_after_trans(e1, e2, e3);
    lemma_after_trans(e1, e3, e4);
    lemma_after_trans(e2, e3, e4);
    if quiet(e0, e4) {
        lemma_after_refl(e0);
        lemma_after_refl(e4);
        let (w0, w4) = (e0.value().words, e4.value().words);
        assert(within(w0[0], values[0]) && within(values[0], w4[0]));
        assert(within(w0[1], values[1]) && within(values[1], w4[1]));
        assert(within(w0[2], values[2]) && within(values[2], w4[2]));
        assert(within(w0[3], values[3]) && within(values[3], w4[3]));
        assert(within(w0[4], values[4]) && within(values[4], w4[4]));
        assert forall|i: int| 0 <= i < WORDS implies within(w0[i], #[trigger] values[i]) && within(
            values[i],
            w4[i],
        ) by {
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
        }
    }
}

} // verus!
