// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the `APIC` state: the registers report exactly one.

use vstd::prelude::*;

use hv_hwspec::bits::bit;
use hv_hwspec::lapic::access::{Apic, read_allows, vector_word};
use hv_hwspec::lapic::regs::Reg;

use super::spec::state_allows;

verus! {

/// Two 32-bit words with the same bits are the same word.
proof fn lemma_bits_equal(a: u64, b: u64)
    requires
        a >> 32u64 == 0,
        b >> 32u64 == 0,
        forall|j: u64| j < 32 ==> #[trigger] bit(a, j) == bit(b, j),
    ensures
        a == b,
{
    assert(bit(a, 0u64) == bit(b, 0u64));
    assert(bit(a, 1u64) == bit(b, 1u64));
    assert(bit(a, 2u64) == bit(b, 2u64));
    assert(bit(a, 3u64) == bit(b, 3u64));
    assert(bit(a, 4u64) == bit(b, 4u64));
    assert(bit(a, 5u64) == bit(b, 5u64));
    assert(bit(a, 6u64) == bit(b, 6u64));
    assert(bit(a, 7u64) == bit(b, 7u64));
    assert(bit(a, 8u64) == bit(b, 8u64));
    assert(bit(a, 9u64) == bit(b, 9u64));
    assert(bit(a, 10u64) == bit(b, 10u64));
    assert(bit(a, 11u64) == bit(b, 11u64));
    assert(bit(a, 12u64) == bit(b, 12u64));
    assert(bit(a, 13u64) == bit(b, 13u64));
    assert(bit(a, 14u64) == bit(b, 14u64));
    assert(bit(a, 15u64) == bit(b, 15u64));
    assert(bit(a, 16u64) == bit(b, 16u64));
    assert(bit(a, 17u64) == bit(b, 17u64));
    assert(bit(a, 18u64) == bit(b, 18u64));
    assert(bit(a, 19u64) == bit(b, 19u64));
    assert(bit(a, 20u64) == bit(b, 20u64));
    assert(bit(a, 21u64) == bit(b, 21u64));
    assert(bit(a, 22u64) == bit(b, 22u64));
    assert(bit(a, 23u64) == bit(b, 23u64));
    assert(bit(a, 24u64) == bit(b, 24u64));
    assert(bit(a, 25u64) == bit(b, 25u64));
    assert(bit(a, 26u64) == bit(b, 26u64));
    assert(bit(a, 27u64) == bit(b, 27u64));
    assert(bit(a, 28u64) == bit(b, 28u64));
    assert(bit(a, 29u64) == bit(b, 29u64));
    assert(bit(a, 30u64) == bit(b, 30u64));
    assert(bit(a, 31u64) == bit(b, 31u64));
    assert(a == b) by (bit_vector)
        requires
            a >> 32u64 == 0,
            b >> 32u64 == 0,
            (a & (1u64 << 0u64) != 0) == (b & (1u64 << 0u64) != 0),
            (a & (1u64 << 1u64) != 0) == (b & (1u64 << 1u64) != 0),
            (a & (1u64 << 2u64) != 0) == (b & (1u64 << 2u64) != 0),
            (a & (1u64 << 3u64) != 0) == (b & (1u64 << 3u64) != 0),
            (a & (1u64 << 4u64) != 0) == (b & (1u64 << 4u64) != 0),
            (a & (1u64 << 5u64) != 0) == (b & (1u64 << 5u64) != 0),
            (a & (1u64 << 6u64) != 0) == (b & (1u64 << 6u64) != 0),
            (a & (1u64 << 7u64) != 0) == (b & (1u64 << 7u64) != 0),
            (a & (1u64 << 8u64) != 0) == (b & (1u64 << 8u64) != 0),
            (a & (1u64 << 9u64) != 0) == (b & (1u64 << 9u64) != 0),
            (a & (1u64 << 10u64) != 0) == (b & (1u64 << 10u64) != 0),
            (a & (1u64 << 11u64) != 0) == (b & (1u64 << 11u64) != 0),
            (a & (1u64 << 12u64) != 0) == (b & (1u64 << 12u64) != 0),
            (a & (1u64 << 13u64) != 0) == (b & (1u64 << 13u64) != 0),
            (a & (1u64 << 14u64) != 0) == (b & (1u64 << 14u64) != 0),
            (a & (1u64 << 15u64) != 0) == (b & (1u64 << 15u64) != 0),
            (a & (1u64 << 16u64) != 0) == (b & (1u64 << 16u64) != 0),
            (a & (1u64 << 17u64) != 0) == (b & (1u64 << 17u64) != 0),
            (a & (1u64 << 18u64) != 0) == (b & (1u64 << 18u64) != 0),
            (a & (1u64 << 19u64) != 0) == (b & (1u64 << 19u64) != 0),
            (a & (1u64 << 20u64) != 0) == (b & (1u64 << 20u64) != 0),
            (a & (1u64 << 21u64) != 0) == (b & (1u64 << 21u64) != 0),
            (a & (1u64 << 22u64) != 0) == (b & (1u64 << 22u64) != 0),
            (a & (1u64 << 23u64) != 0) == (b & (1u64 << 23u64) != 0),
            (a & (1u64 << 24u64) != 0) == (b & (1u64 << 24u64) != 0),
            (a & (1u64 << 25u64) != 0) == (b & (1u64 << 25u64) != 0),
            (a & (1u64 << 26u64) != 0) == (b & (1u64 << 26u64) != 0),
            (a & (1u64 << 27u64) != 0) == (b & (1u64 << 27u64) != 0),
            (a & (1u64 << 28u64) != 0) == (b & (1u64 << 28u64) != 0),
            (a & (1u64 << 29u64) != 0) == (b & (1u64 << 29u64) != 0),
            (a & (1u64 << 30u64) != 0) == (b & (1u64 << 30u64) != 0),
            (a & (1u64 << 31u64) != 0) == (b & (1u64 << 31u64) != 0),
    ;
}

/// A vector register's word holds one value for its flags.
pub proof fn lemma_word_unique(s: Seq<bool>, k: u8, a: u64, b: u64)
    requires
        vector_word(s, k, a),
        vector_word(s, k, b),
    ensures
        a == b,
{
    assert forall|j: u64| j < 32 implies #[trigger] bit(a, j) == bit(b, j) by {
        assert(bit(a, j) == s[32 * k + j]);
        assert(bit(b, j) == s[32 * k + j]);
    }
    lemma_bits_equal(a, b);
}

/// The registers report one `APIC` state for each pending NMI (`state_allows`): two states that
/// both report them are the same.
pub proof fn lemma_state_unique(a: Apic, x2apic: bool, nmi: bool, s1: Seq<u32>, s2: Seq<u32>)
    requires
        state_allows(a, x2apic, nmi, s1),
        state_allows(a, x2apic, nmi, s2),
    ensures
        s1 == s2,
{
    assert forall|j: int| 0 <= j < 44 implies s1[j] == s2[j] by {
        if 5 <= j < 13 {
            lemma_word_unique(a.ints.isr, (j - 5) as u8, s1[j] as u64, s2[j] as u64);
        } else if 13 <= j < 21 {
            lemma_word_unique(a.ints.tmr, (j - 13) as u8, s1[j] as u64, s2[j] as u64);
        } else if 22 <= j < 29 {
            lemma_word_unique(a.ints.irr, (j - 21) as u8, s1[j] as u64, s2[j] as u64);
        } else if j == 21 {
            let w1 = choose|w: u32|
                #![trigger read_allows(a, Reg::Irr(0), x2apic, w as u64)]
                read_allows(a, Reg::Irr(0), x2apic, w as u64) && s1[21] == if nmi {
                    w | 4
                } else {
                    w
                };
            let w2 = choose|w: u32|
                #![trigger read_allows(a, Reg::Irr(0), x2apic, w as u64)]
                read_allows(a, Reg::Irr(0), x2apic, w as u64) && s2[21] == if nmi {
                    w | 4
                } else {
                    w
                };
            lemma_word_unique(a.ints.irr, 0, w1 as u64, w2 as u64);
        }
    }
    assert(s1 =~= s2);
}

} // verus!
