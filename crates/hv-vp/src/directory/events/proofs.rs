// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about a slot's event words: how bits join them, how many they hold, what a read of all
//! of them reports, and how they stand for the events that they hold.

use vstd::prelude::*;

use vstd::std_specs::bits::{axiom_u64_leading_zeros, u64_leading_zeros};

use hv_spec::state::{Event, IrqSource};
use hv_virt::event::spec::highest;

use super::protocol::{Words, grown, none, ordered, within};
use super::spec::{
    ALL, after, asserted, cleared, collected, count, covers, has, kept, low, ones, place, quiet,
    standing, storable, stored, vectors, with_stored,
};
use super::{Entry, NMI, WORDS};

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

/// Coming after is transitive.
pub proof fn lemma_after_trans(a: Entry, b: Entry, c: Entry)
    requires
        after(a, b),
        after(b, c),
    ensures
        after(a, c),
{
    if quiet(a, c) {
        lemma_grown_trans(a.value().words, b.value().words, c.value().words);
    }
}

/// Event words within each other are the same.
pub proof fn lemma_grown_same(a: Seq<u64>, b: Seq<u64>)
    requires
        grown(a, b),
        grown(b, a),
    ensures
        a == b,
{
    assert forall|i: int| 0 <= i < WORDS implies #[trigger] a[i] == b[i] by {
        assert(within(a[i], b[i]) && within(b[i], a[i]));
        lemma_within_order(a[i], b[i], a[i]);
    }
    assert(a =~= b);
}

/// Reads of the words in order, each at an entry after the one before, with no write that clears
/// bits between them, found the values that `collected` describes.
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
        after(e0, e1) && quiet(e0, e1),
        after(e1, e2) && quiet(e1, e2),
        after(e2, e3) && quiet(e2, e3),
        after(e3, e4) && quiet(e3, e4),
        e0.value().words.len() == WORDS && e0.value().words[0] == values[0],
        e1.value().words.len() == WORDS && e1.value().words[1] == values[1],
        e2.value().words.len() == WORDS && e2.value().words[2] == values[2],
        e3.value().words.len() == WORDS && e3.value().words[3] == values[3],
        e4.value().words.len() == WORDS && e4.value().words[4] == values[4],
    ensures
        collected(values, e0, e4),
{
    let (w0, w1, w2) = (e0.value().words, e1.value().words, e2.value().words);
    let (w3, w4) = (e3.value().words, e4.value().words);
    lemma_grown_refl(w0);
    lemma_grown_trans(w0, w1, w2);
    lemma_grown_trans(w0, w2, w3);
    lemma_grown_trans(w0, w3, w4);
    lemma_grown_trans(w2, w3, w4);
    lemma_grown_trans(w1, w2, w4);
    lemma_grown_refl(w4);
    assert forall|i: int| 0 <= i < WORDS implies within(#[trigger] w0[i], values[i]) && within(
        #[trigger] values[i],
        w4[i],
    ) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
}

/// Bit `t` of a word that gains bit `s` is set exactly if it was, or it's bit `s`.
pub proof fn lemma_bit_set(w: u64, s: u64, t: u64)
    requires
        s < 64,
        t < 64,
    ensures
        ((w | (1u64 << s)) >> t) & 1 == 1 <==> (w >> t) & 1 == 1 || s == t,
{
    assert(s < 64 && t < 64 ==> (((w | (1u64 << s)) >> t) & 1 == 1 <==> (w >> t) & 1 == 1 || s
        == t)) by (bit_vector);
}

/// Bit `t` of a word that loses the bits of `bits` is set exactly if it was and `bits` doesn't
/// have it, and `bits` meets the word of bit `t` alone exactly if it has bit `t`.
pub proof fn lemma_bit_unset(w: u64, bits: u64, t: u64)
    requires
        t < 64,
    ensures
        ((w & !bits) >> t) & 1 == 1 <==> (w >> t) & 1 == 1 && (bits >> t) & 1 != 1,
        (1u64 << t) & bits != 0 <==> (bits >> t) & 1 == 1,
{
    assert(t < 64 ==> (((w & !bits) >> t) & 1 == 1 <==> (w >> t) & 1 == 1 && (bits >> t) & 1 != 1))
        by (bit_vector);
    assert(t < 64 ==> ((1u64 << t) & bits != 0 <==> (bits >> t) & 1 == 1)) by (bit_vector);
}

/// The NMI's word, 0 or 1, stays 0 or 1: setting its bit makes it 1, and clearing bits makes it 0
/// if they have its bit, and leaves it if not.
pub proof fn lemma_nmi_word(w: u64, bits: u64)
    requires
        w <= 1,
    ensures
        w | 1 == 1,
        w & !bits <= 1,
        1u64 & bits != 0 ==> w & !bits == 0,
        1u64 & bits == 0 ==> w & !bits == w,
{
    assert(w <= 1 ==> w | 1 == 1) by (bit_vector);
    assert(w <= 1 ==> w & !bits <= 1) by (bit_vector);
    assert(w <= 1 && 1u64 & bits != 0 ==> w & !bits == 0) by (bit_vector);
    assert(w <= 1 && 1u64 & bits == 0 ==> w & !bits == w) by (bit_vector);
}

/// With `e` added to the events `a`, giving `b`, an event of `b` has vector `v` exactly if one of
/// `a` has, or `e` has.
pub proof fn lemma_has_insert(a: Set<Event>, b: Set<Event>, e: Event, v: nat)
    requires
        b == a.insert(e),
    ensures
        (exists|f: Event| #[trigger] b.contains(f) && f.vector == v) == ((exists|f: Event|
         #[trigger]
            a.contains(f) && f.vector == v) || e.vector == v),
{
    if exists|f: Event| #[trigger] b.contains(f) && f.vector == v {
        let f = choose|f: Event| #[trigger] b.contains(f) && f.vector == v;
        if f != e {
            assert(a.contains(f));
        }
    }
    if exists|f: Event| #[trigger] a.contains(f) && f.vector == v {
        let f = choose|f: Event| #[trigger] a.contains(f) && f.vector == v;
        assert(b.contains(f));
    }
    assert(b.contains(e));
}

/// With the events `b` that clearing the bits of `bits` in word `i` keeps of `a`, an event of `b`
/// has vector `v` exactly if one of `a` has and the clearing doesn't clear its place.
pub proof fn lemma_has_kept(a: Set<Event>, b: Set<Event>, i: int, bits: u64, v: nat)
    requires
        b == kept(a, i, bits),
    ensures
        (exists|f: Event| #[trigger] b.contains(f) && f.vector == v) == ((exists|f: Event|
         #[trigger]
            a.contains(f) && f.vector == v) && !cleared(i, bits, v)),
{
    if exists|f: Event| #[trigger] b.contains(f) && f.vector == v {
        let f = choose|f: Event| #[trigger] b.contains(f) && f.vector == v;
        assert(a.contains(f));
    }
    if (exists|f: Event| #[trigger] a.contains(f) && f.vector == v) && !cleared(i, bits, v) {
        let f = choose|f: Event| #[trigger] a.contains(f) && f.vector == v;
        assert(b.contains(f));
    }
}

/// Clearing the place of vector `v` clears no other vector's.
proof fn lemma_cleared_place(v: nat, u: nat)
    requires
        v < 256,
        u < 256,
    ensures
        cleared(place(v).0, place(v).1, u) <==> u == v,
{
    let (s, t) = ((v % 64) as u64, (u % 64) as u64);
    assert(s < 64 && t < 64 ==> ((1u64 << t) & (1u64 << s) != 0 <==> s == t)) by (bit_vector);
    assert(1u64 & 1u64 != 0) by (bit_vector);
}

/// Of the words `w`, clearing the place of vector `v` drops the VMM's event with that vector, and no
/// other.
pub proof fn lemma_took(w: Words, v: nat)
    requires
        standing(w),
        v < 256,
    ensures
        kept(w.events, place(v).0, place(v).1) == w.events.remove(
            Event { source: IrqSource::Vmm, vector: v },
        ),
{
    let e = Event { source: IrqSource::Vmm, vector: v };
    assert forall|f: Event| w.events.contains(f) implies cleared(
        place(v).0,
        place(v).1,
        #[trigger] f.vector,
    ) == (f == e) by {
        lemma_cleared_place(v, f.vector);
    }
    assert(kept(w.events, place(v).0, place(v).1) =~= w.events.remove(e));
}

/// Where bits only joined the words `a`, which gave `b`, `b` still holds every event of `a`'s.
pub proof fn lemma_events_grown(a: Words, b: Words)
    requires
        standing(a),
        standing(b),
        grown(a.words, b.words),
    ensures
        a.events.subset_of(b.events),
{
    broadcast use vstd::set_lib::range_set_properties;

    assert forall|e: Event| #[trigger] a.events.contains(e) implies b.events.contains(e) by {
        let v = e.vector;
        if v == 2 {
            let (x, y) = (a.words[NMI as int], b.words[NMI as int]);
            assert(within(x, y));
            assert(x & !y == 0 && x != 0 ==> y != 0) by (bit_vector);
        } else {
            assert(vectors(a.words).contains(v));
            let i = (1 + v / 64) as int;
            let (x, y, t) = (a.words[i], b.words[i], (v % 64) as u64);
            assert(within(x, y));
            assert(t < 64 && x & !y == 0 && (x >> t) & 1 == 1 ==> (y >> t) & 1 == 1)
                by (bit_vector);
            assert(asserted(b.words, v));
            assert(vectors(b.words).contains(v));
        }
        let f = choose|f: Event| #[trigger] b.events.contains(f) && f.vector == v;
        assert(b.events.contains(f) && f.vector == v);
        assert(f == e);
    }
}

/// A read that found `values`, which hold the words of `a` (`grown`), shows every event of `a`'s
/// (`covers`).
pub proof fn lemma_covers(a: Words, values: Seq<u64>, interrupt: Option<u8>)
    requires
        standing(a),
        grown(a.words, values),
        highest(vectors(values), interrupt),
    ensures
        covers(a, values[NMI as int] != 0, interrupt),
{
    broadcast use vstd::set_lib::range_set_properties;

    assert forall|e: Event| #[trigger] a.events.contains(e) implies if e.vector == 2 {
        values[NMI as int] != 0
    } else {
        interrupt matches Some(x) && e.vector <= x as nat
    } by {
        let v = e.vector;
        if v == 2 {
            let (x, y) = (a.words[NMI as int], values[NMI as int]);
            assert(within(x, y));
            assert(x & !y == 0 && x != 0 ==> y != 0) by (bit_vector);
        } else {
            assert(vectors(a.words).contains(v));
            let i = (1 + v / 64) as int;
            let (x, y, t) = (a.words[i], values[i], (v % 64) as u64);
            assert(within(x, y));
            assert(t < 64 && x & !y == 0 && (x >> t) & 1 == 1 ==> (y >> t) & 1 == 1)
                by (bit_vector);
            assert(asserted(values, v));
            assert(vectors(values).contains(v));
        }
    }
}

/// The words `b`, which hold what a read found, `values` (`grown`), have the events that it shows
/// (`has`).
pub proof fn lemma_has(values: Seq<u64>, b: Words, interrupt: Option<u8>)
    requires
        standing(b),
        grown(values, b.words),
        highest(vectors(values), interrupt),
    ensures
        has(b, values[NMI as int] != 0, interrupt),
{
    broadcast use vstd::set_lib::range_set_properties;

    if values[NMI as int] != 0 {
        let (x, y) = (values[NMI as int], b.words[NMI as int]);
        assert(within(x, y));
        assert(x & !y == 0 && x != 0 ==> y != 0) by (bit_vector);
        let f = choose|f: Event| #[trigger] b.events.contains(f) && f.vector == 2;
        assert(f == Event { source: IrqSource::Vmm, vector: 2 });
    }
    if let Some(w) = interrupt {
        let v = w as nat;
        assert(vectors(values).contains(v));
        let i = (1 + v / 64) as int;
        let (x, y, t) = (values[i], b.words[i], (v % 64) as u64);
        assert(within(x, y));
        assert(t < 64 && x & !y == 0 && (x >> t) & 1 == 1 ==> (y >> t) & 1 == 1) by (bit_vector);
        assert(asserted(b.words, v));
        assert(vectors(b.words).contains(v));
        let f = choose|f: Event| #[trigger] b.events.contains(f) && f.vector == v;
        assert(f == Event { source: IrqSource::Vmm, vector: v });
    }
}

/// The words before any write stand for no event.
pub proof fn lemma_standing_none()
    ensures
        standing(none()),
{
    lemma_none(none().words);
}

/// Setting the place of an event `e`, which joins the events, keeps the words standing for them.
pub proof fn lemma_standing_set(a: Words, b: Words, i: int, bits: u64, e: Event)
    requires
        standing(a),
        e.source is Vmm,
        e.vector < 256,
        place(e.vector) == (i, bits),
        b.words == a.words.update(i, a.words[i] | bits),
        b.events == a.events.insert(e),
    ensures
        standing(b),
{
    broadcast use vstd::set_lib::range_set_properties;

    let w = a.words[i];
    lemma_has_insert(a.events, b.events, e, 2);
    if e.vector == 2 {
        lemma_nmi_word(w, bits);
    }
    assert forall|v: nat| #[trigger]
        vectors(b.words).contains(v) == (v != 2 && exists|f: Event| #[trigger]
            b.events.contains(f) && f.vector == v) by {
        lemma_has_insert(a.events, b.events, e, v);
        // `a`'s words stand for its events at `v`.
        assert(vectors(a.words).contains(v) == (v != 2 && exists|f: Event| #[trigger]
            a.events.contains(f) && f.vector == v));
        if v < 256 {
            if (1 + v / 64) as int == i {
                // `e` is an external interrupt's, whose bit `e.vector % 64` word `i` gains.
                lemma_bit_set(w, (e.vector % 64) as u64, (v % 64) as u64);
            }
            assert(vectors(a.words).contains(v) == asserted(a.words, v));
            assert(vectors(b.words).contains(v) == asserted(b.words, v));
        }
    }
}

/// Clearing the bits of `bits` in word `i`, which drops the events whose places they clear, keeps
/// the words standing for the events.
pub proof fn lemma_standing_unset(a: Words, b: Words, i: int, bits: u64)
    requires
        standing(a),
        0 <= i < WORDS,
        b.words == a.words.update(i, a.words[i] & !bits),
        b.events == kept(a.events, i, bits),
    ensures
        standing(b),
{
    broadcast use vstd::set_lib::range_set_properties;

    let w = a.words[i];
    lemma_nmi_word(a.words[NMI as int], bits);
    lemma_has_kept(a.events, b.events, i, bits, 2);
    assert forall|v: nat| #[trigger]
        vectors(b.words).contains(v) == (v != 2 && exists|f: Event| #[trigger]
            b.events.contains(f) && f.vector == v) by {
        lemma_has_kept(a.events, b.events, i, bits, v);
        // `a`'s words stand for its events at `v`.
        assert(vectors(a.words).contains(v) == (v != 2 && exists|f: Event| #[trigger]
            a.events.contains(f) && f.vector == v));
        if v < 256 {
            if (1 + v / 64) as int == i {
                lemma_bit_unset(w, bits, (v % 64) as u64);
            }
            assert(vectors(a.words).contains(v) == asserted(a.words, v));
            assert(vectors(b.words).contains(v) == asserted(b.words, v));
        }
    }
}

/// With word `i` made to hold `v`, an event with vector `n` is among the words' events exactly if
/// `v` has its place there, or its place is in another word and one was before.
proof fn lemma_has_stored(a: Words, i: int, v: u64, n: nat)
    ensures
        (exists|f: Event| #[trigger] with_stored(a, i, v).events.contains(f) && f.vector == n) == (
        if place(n).0 == i {
            n < 256 && place(n).1 & v != 0
        } else {
            exists|f: Event| #[trigger] a.events.contains(f) && f.vector == n
        }),
{
    broadcast use {vstd::set::Set::lemma_map_by_contains, vstd::set_lib::range_set_properties};

    let after = with_stored(a, i, v).events;
    if exists|f: Event| #[trigger] after.contains(f) && f.vector == n {
        let f = choose|f: Event| #[trigger] after.contains(f) && f.vector == n;
        if !stored(i, v).contains(f) {
            assert(a.events.contains(f));
        }
    }
    if place(n).0 == i {
        if n < 256 && place(n).1 & v != 0 {
            assert(stored(i, v).contains(Event { source: IrqSource::Vmm, vector: n }));
            assert(after.contains(Event { source: IrqSource::Vmm, vector: n }));
        }
    } else if exists|f: Event| #[trigger] a.events.contains(f) && f.vector == n {
        let f = choose|f: Event| #[trigger] a.events.contains(f) && f.vector == n;
        assert(after.contains(f));
    }
}

/// Making word `i` hold no bit leaves the events with places in the other words, and no others.
pub proof fn lemma_cleared(w: Words, i: int)
    ensures
        forall|f: Event| #[trigger]
            with_stored(w, i, 0).events.contains(f) <==> w.events.contains(f) && place(f.vector).0
                != i,
{
    broadcast use {vstd::set::Set::lemma_map_by_contains, vstd::set_lib::range_set_properties};

    assert forall|n: nat| #[trigger] place(n).1 & 0 == 0 by {
        let bits = place(n).1;
        assert(bits & 0 == 0) by (bit_vector);
    }
    assert(stored(i, 0) =~= Set::<Event>::empty());
}

/// Making word `i` hold `v`, whose places' events replace the word's, keeps the words standing for
/// the events.
pub proof fn lemma_standing_store(a: Words, b: Words, i: int, v: u64)
    requires
        standing(a),
        0 <= i < WORDS,
        storable(i, v),
        b == with_stored(a, i, v),
    ensures
        standing(b),
{
    broadcast use {vstd::set::Set::lemma_map_by_contains, vstd::set_lib::range_set_properties};

    lemma_has_stored(a, i, v, 2);
    assert(v <= 1 ==> (1u64 & v != 0 <==> v != 0)) by (bit_vector);
    assert forall|n: nat| #[trigger]
        vectors(b.words).contains(n) == (n != 2 && exists|f: Event| #[trigger]
            b.events.contains(f) && f.vector == n) by {
        lemma_has_stored(a, i, v, n);
        // `a`'s words stand for its events at `n`.
        assert(vectors(a.words).contains(n) == (n != 2 && exists|f: Event| #[trigger]
            a.events.contains(f) && f.vector == n));
        if n < 256 {
            let s = (n % 64) as u64;
            if (1 + n / 64) as int == i {
                lemma_bit_unset(v, v, s);
                assert(v & 4 == 0 ==> (v >> 2) & 1 != 1) by (bit_vector);
            }
            assert(vectors(a.words).contains(n) == asserted(a.words, n));
            assert(vectors(b.words).contains(n) == asserted(b.words, n));
        }
    }
}

/// Words that gain bits grow.
pub proof fn lemma_grown_set(a: Seq<u64>, i: int, bits: u64)
    requires
        a.len() == WORDS,
        0 <= i < WORDS,
    ensures
        grown(a, a.update(i, a[i] | bits)),
{
    assert forall|j: int| 0 <= j < WORDS implies within(
        #[trigger] a[j],
        a.update(i, a[i] | bits)[j],
    ) by {
        lemma_within(a[j], a[j], bits);
    }
}

/// History `h` until time `time` stays `ordered` in `next`, which has the next write's words too:
/// the write only adds bits, or it's one that clears bits.
pub proof fn lemma_recorded(h: Map<nat, Words>, next: Map<nat, Words>, time: nat)
    requires
        ordered(h, time),
        forall|t: nat| #![trigger h[t]] #![trigger next[t]] t <= time ==> next[t] == h[t],
        next[time + 1].words.len() == WORDS,
        h[time].clears <= next[time + 1].clears,
        h[time].clears == next[time + 1].clears ==> grown(h[time].words, next[time + 1].words),
    ensures
        ordered(next, time + 1),
{
    assert forall|t1: nat, t2: nat| #![trigger next[t1], next[t2]] t1 <= t2 <= time + 1 implies {
        &&& next[t1].clears <= next[t2].clears
        &&& next[t1].clears == next[t2].clears ==> grown(next[t1].words, next[t2].words)
    } by {
        if t2 <= time {
            assert(next[t1] == h[t1] && next[t2] == h[t2]);
        } else if t1 == t2 {
            lemma_grown_refl(next[t2].words);
        } else {
            assert(next[t1] == h[t1] && next[time] == h[time]);
            assert(h[t1].clears <= h[time].clears);
            if next[t1].clears == next[t2].clears {
                lemma_grown_trans(h[t1].words, h[time].words, next[t2].words);
            }
        }
    }
}

} // verus!
