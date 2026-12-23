// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the held events' registers and the event words that hold the same events: a register
//! joins two words (`lemma_low`, `lemma_high`), and storing its halves in the words replaces the
//! events that hv-spec's write of the register replaces (`lemma_set_low`, `lemma_set_high`).
use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_partition::ports::spec::held_regs;
use hv_spec::abi::apic::pending;
use hv_spec::abi::held::proofs::{lemma_bits, lemma_same_bits};
use hv_spec::abi::held::{bit, bits, holdable, name_of, names, write, writes};
use hv_spec::abi::reg;
use hv_spec::state::{Event, IrqSource};

use super::super::super::events::protocol::Words;
use super::super::super::events::spec::{asserted, place, standing, stored, vectors, with_stored};

verus! {

/// Bit `j` of the value that joins words `a`, its low half, and `b`, its high one, is the bit of
/// the half that has it.
proof fn lemma_joined(a: u64, b: u64, j: nat)
    requires
        j < 128,
    ensures
        bit(a as u128 | (b as u128) << 64, j) <==> if j < 64 {
            (a >> (j as u64)) & 1 == 1
        } else {
            (b >> ((j - 64) as u64)) & 1 == 1
        },
{
    let k = j as u128;
    if j < 64 {
        let s = j as u64;
        assert(k == s as u128);
        assert((((a as u128) | ((b as u128) << 64u128)) & (1u128 << k) != 0u128) <==> ((a >> s)
            & 1u64 == 1u64)) by (bit_vector)
            requires
                s < 64,
                k == s as u128,
        ;
    } else {
        let s = (j - 64) as u64;
        assert(k == s as u128 + 64);
        assert((((a as u128) | ((b as u128) << 64u128)) & (1u128 << k) != 0u128) <==> ((b >> s)
            & 1u64 == 1u64)) by (bit_vector)
            requires
                s < 64,
                k == add(s as u128, 64u128),
        ;
    }
}

/// Bit `j` of a value once its reserved bits are clear and bit 2 is `nmi`'s, 4 or 0.
proof fn lemma_masked(x: u128, nmi: u128, j: nat)
    requires
        j < 128,
        nmi == 0 || nmi == 4,
        !bit(x, 2),
    ensures
        bit(x & !0xfffb | nmi, j) <==> if j == 2 {
            nmi == 4
        } else {
            j >= 16 && bit(x, j)
        },
{
    let k = j as u128;
    assert(((x & !0xfffbu128 | nmi) & (1u128 << k) != 0u128) <==> if k == 2 {
        nmi == 4
    } else {
        k >= 16 && x & (1u128 << k) != 0u128
    }) by (bit_vector)
        requires
            k < 128,
            nmi == 0 || nmi == 4,
            x & (1u128 << 2u128) == 0u128,
    ;
}

/// The words of `w` assert vector `v`, one that isn't the NMI's, exactly if an event with that
/// vector is among those that they stand for.
proof fn lemma_asserted(w: Words, v: nat)
    requires
        standing(w),
        v < 256,
    ensures
        asserted(w.words, v) == (v != 2 && pending(w.events, v)),
{
    broadcast use vstd::set_lib::range_set_properties;

    assert(vectors(w.words).contains(v) == asserted(w.words, v));
}

/// The first register of the events that the words of `w` stand for.
pub proof fn lemma_low(w: Words, low: u128, nmi: u128)
    requires
        standing(w),
        nmi == if w.words[0] != 0 {
            4u128
        } else {
            0u128
        },
        low == (w.words[1] as u128 | (w.words[2] as u128) << 64) & !0xfffb | nmi,
    ensures
        low == bits(w.events, 0, 128),
{
    let x = w.words[1] as u128 | (w.words[2] as u128) << 64;
    lemma_bits(w.events, 0, 128);
    lemma_joined(w.words[1], w.words[2], 2);
    lemma_asserted(w, 2);
    assert forall|j: nat| j < 128 implies #[trigger] bit(low, j) == bit(
        bits(w.events, 0, 128),
        j,
    ) by {
        lemma_masked(x, nmi, j);
        lemma_joined(w.words[1], w.words[2], j);
        lemma_asserted(w, j);
    }
    lemma_same_bits(low, bits(w.events, 0, 128));
}

/// The second register of the events that the words of `w` stand for.
pub proof fn lemma_high(w: Words, high: u128)
    requires
        standing(w),
        high == w.words[3] as u128 | (w.words[4] as u128) << 64,
    ensures
        high == bits(w.events, 128, 128),
{
    lemma_bits(w.events, 128, 128);
    assert forall|j: nat| j < 128 implies #[trigger] bit(high, j) == bit(
        bits(w.events, 128, 128),
        j,
    ) by {
        lemma_joined(w.words[3], w.words[4], j);
        lemma_asserted(w, 128 + j);
    }
    lemma_same_bits(high, bits(w.events, 128, 128));
}

/// The halves of the first register's value `v` have its bits, but for the NMI's, which has a word
/// of its own.
proof fn lemma_halves(v: u128, n: nat)
    requires
        n < 128,
    ensures
        n < 64 && n != 2 ==> ((1u64 << (n as u64)) & (v as u64 & !4) != 0 <==> bit(v, n)),
        n < 64 ==> ((1u64 << (n as u64)) & (v as u64) != 0 <==> bit(v, n)),
        n >= 64 ==> ((1u64 << ((n - 64) as u64)) & ((v >> 64) as u64) != 0 <==> bit(v, n)),
        1u64 & (((v >> 2) & 1) as u64) != 0 <==> bit(v, 2),
        ((v >> 2) & 1) as u64 <= 1,
        (v as u64 & !4) & 4 == 0,
{
    let k = n as u128;
    assert((v as u64 & !4u64) & 4u64 == 0u64) by (bit_vector);
    assert(((v >> 2u128) & 1u128) as u64 <= 1u64) by (bit_vector);
    assert((1u64 & (((v >> 2u128) & 1u128) as u64) != 0u64) <==> (v & (1u128 << 2u128) != 0u128))
        by (bit_vector);
    if n < 64 {
        let s = n as u64;
        assert(k == s as u128);
        assert(((1u64 << s) & (v as u64) != 0u64) <==> (v & (1u128 << k) != 0u128)) by (bit_vector)
            requires
                s < 64,
                k == s as u128,
        ;
        assert(s != 2 ==> (((1u64 << s) & (v as u64 & !4u64) != 0u64) <==> (v & (1u128 << k)
            != 0u128))) by (bit_vector)
            requires
                s < 64,
                k == s as u128,
        ;
    } else {
        let s = (n - 64) as u64;
        assert(k == s as u128 + 64);
        assert(((1u64 << s) & ((v >> 64u128) as u64) != 0u64) <==> (v & (1u128 << k) != 0u128))
            by (bit_vector)
            requires
                s < 64,
                k == add(s as u128, 64u128),
        ;
    }
}

/// Storing the first register's value `v` in the NMI's word and the first two of the external
/// interrupts' replaces the events that hv-spec's write of it replaces.
pub proof fn lemma_set_low(w: Words, v: u128)
    ensures
        ({
            let (nmi, w1, w2) = (((v >> 2) & 1) as u64, v as u64 & !4, (v >> 64) as u64);
            let after = with_stored(with_stored(with_stored(w, 0, nmi), 1, w1), 2, w2);
            &&& nmi <= 1
            &&& w1 & 4 == 0
            &&& after.events == write(w.events, held_regs(Some(v), None))
        }),
{
    broadcast use {vstd::set::Set::lemma_map_by_contains, vstd::set_lib::range_set_properties};

    let (nmi, w1, w2) = (((v >> 2) & 1) as u64, v as u64 & !4, (v >> 64) as u64);
    let after = with_stored(with_stored(with_stored(w, 0, nmi), 1, w1), 2, w2);
    let r = held_regs(Some(v), None);
    lemma_halves(v, 0);
    assert(names().contains(reg(name::HELD_EVENTS0)) && r.dom().contains(reg(name::HELD_EVENTS0)));
    assert forall|e: Event| #[trigger]
        after.events.contains(e) == write(w.events, r).contains(e) by {
        let n = e.vector;
        if n < 128 {
            lemma_halves(v, n);
            assert(writes(r, n));
        } else {
            assert(!writes(r, n));
        }
    }
    assert(after.events =~= write(w.events, r));
}

/// Storing the second register's value `v` in the last two words replaces the events that
/// hv-spec's write of it replaces.
pub proof fn lemma_set_high(w: Words, v: u128)
    ensures
        with_stored(with_stored(w, 3, v as u64), 4, (v >> 64) as u64).events == write(
            w.events,
            held_regs(None, Some(v)),
        ),
{
    broadcast use {vstd::set::Set::lemma_map_by_contains, vstd::set_lib::range_set_properties};

    let after = with_stored(with_stored(w, 3, v as u64), 4, (v >> 64) as u64);
    let r = held_regs(None, Some(v));
    assert(names().contains(reg(name::HELD_EVENTS1)) && r.dom().contains(reg(name::HELD_EVENTS1)));
    assert forall|e: Event| #[trigger]
        after.events.contains(e) == write(w.events, r).contains(e) by {
        let n = e.vector;
        if 128 <= n < 256 {
            lemma_halves(v, (n - 128) as nat);
            assert(writes(r, n));
        } else {
            assert(!writes(r, n));
        }
    }
    assert(after.events =~= write(w.events, r));
}

/// Writing the two registers one after the other is writing them together.
pub proof fn lemma_write_both(events: Set<Event>, low: Option<u128>, high: Option<u128>)
    ensures
        ({
            let first = if low is Some {
                write(events, held_regs(low, None))
            } else {
                events
            };
            let both = if high is Some {
                write(first, held_regs(None, high))
            } else {
                first
            };
            both == write(events, held_regs(low, high))
        }),
{
    broadcast use {vstd::set::Set::lemma_map_by_contains, vstd::set_lib::range_set_properties};

    let (a, b, c) = (held_regs(low, None), held_regs(None, high), held_regs(low, high));
    assert(names().contains(reg(name::HELD_EVENTS0)) && names().contains(reg(name::HELD_EVENTS1)));
    if low is Some {
        assert(a.dom().contains(reg(name::HELD_EVENTS0)));
        assert(c.dom().contains(reg(name::HELD_EVENTS0)));
    }
    if high is Some {
        assert(b.dom().contains(reg(name::HELD_EVENTS1)));
        assert(c.dom().contains(reg(name::HELD_EVENTS1)));
    }
    let first = if low is Some {
        write(events, a)
    } else {
        events
    };
    let both = if high is Some {
        write(first, b)
    } else {
        first
    };
    assert(both =~= write(events, c));
}

} // verus!
