// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Filling the bitmaps builds the policy's filter.

use hv_hwspec::bits::bit;
use hv_virt::filter::spec as virt;
use vstd::prelude::*;

use super::spec::*;

pub mod lookup;

verus! {

/// No bit of 0 is set.
pub(super) proof fn lemma_no_bits()
    ensures
        forall|j: u64| j < 64 ==> !#[trigger] bit(0, j),
{
    assert forall|j: u64| j < 64 implies !#[trigger] bit(0, j) by {
        assert(0u64 & (1u64 << j) == 0) by (bit_vector);
    }
}

/// Setting bit `k` of `word` leaves the other bits alone.
pub(super) proof fn lemma_set_bit(word: u64, k: u64)
    requires
        k < 64,
    ensures
        forall|j: u64| j < 64 ==> #[trigger] bit(word | (1u64 << k), j) == (bit(word, j) || j == k),
{
    assert forall|j: u64| j < 64 implies #[trigger] bit(word | (1u64 << k), j) == (bit(word, j) || j
        == k) by {
        assert((word | (1u64 << k)) & (1u64 << j) != 0 <==> (word & (1u64 << j) != 0 || j == k))
            by (bit_vector)
            requires
                j < 64,
                k < 64,
        ;
    }
}

/// Storing `word` as word `w` changes only the bits that it holds.
pub(super) proof fn lemma_store_word(words: Seq<u64>, w: int, word: u64)
    requires
        0 <= w < words.len(),
    ensures
        forall|i: int|
            0 <= i < 64 * words.len() ==> #[trigger] bit_set(words.update(w, word), i) == if i / 64
                == w {
                bit(word, (i % 64) as u64)
            } else {
                bit_set(words, i)
            },
{
}

/// An MSR is covered iff its bits above bit 12 are those of 0 or of C000_0000h.
pub(super) proof fn lemma_covered(msr: u32)
    ensures
        covered(msr) == (msr >> 13 == 0 || msr >> 13 == 0x6_0000),
{
    assert(covered(msr) == (msr >> 13 == 0 || msr >> 13 == 0x6_0000)) by (bit_vector);
}

/// The bit of an access to a covered MSR decides that access.
pub(super) proof fn lemma_msr_bit(msr: u32, write: bool)
    requires
        covered(msr),
    ensures
        0 <= msr_bit(msr, write) < 0x8000,
        msr_at(msr_bit(msr, write)) == msr,
        (msr_bit(msr, write) >= 0x4000) == write,
{
    let w: int = if write {
        0x4000
    } else {
        0
    };
    if msr >= 0xc000_0000 {
        let low = msr as int - 0xc000_0000;
        assert(msr as int % 0x2000 == low);
        let i = w + 0x2000 + low;
        assert(i / 0x2000 == w / 0x2000 + 1 && i % 0x2000 == low);
    } else {
        let i = w + msr as int;
        assert(i / 0x2000 == w / 0x2000 && i % 0x2000 == msr as int);
    }
}

/// I/O and MSR bitmaps whose every bit decides as `policy` does hold `policy`'s filter.
pub proof fn lemma_filled(io: Seq<u64>, msr: Seq<u64>, policy: virt::Filter)
    requires
        io_filled(io, policy),
        msr_filled(msr, policy),
    ensures
        view_of(io, msr) == built(policy),
{
    let (v, p) = (view_of(io, msr), built(policy));
    assert forall|port: u16| #[trigger] (v.port)(port) == (p.port)(port) by {
        assert(bit_set(io, port as int) == (policy.port)(port));
    }
    assert forall|m: u32, write: bool| #[trigger] (v.msr)(m, write) == (p.msr)(m, write) by {
        if covered(m) {
            lemma_msr_bit(m, write);
            assert(bit_set(msr, msr_bit(m, write)) == (policy.msr)(m, write));
        }
    }
    assert(v.port =~= p.port);
    assert(v.msr =~= p.msr);
}

/// Bit 48 of word 120h of an MSR bitmap decides the guest's writes of the x2APIC ICR
/// (`icr_exits`).
pub proof fn lemma_icr_word(msr: Seq<u64>)
    ensures
        icr_exits(msr) == bit(msr[0x120], 48),
{
    assert(msr_bit(0x830, true) == 0x4830 && 0x4830int / 64 == 0x120 && 0x4830int % 64 == 48);
}

} // verus!
