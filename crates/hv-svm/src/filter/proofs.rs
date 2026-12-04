// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Filling a map decides each of its bits as the policy does, and so each access.

use hv_hwspec::bits::bit;
use hv_virt::filter::spec as virt;
use vstd::prelude::*;

use super::spec::*;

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

/// Every bit of `u64::MAX` is set.
pub(super) proof fn lemma_all_bits()
    ensures
        forall|j: u64| j < 64 ==> #[trigger] bit(u64::MAX, j),
{
    assert forall|j: u64| j < 64 implies #[trigger] bit(u64::MAX, j) by {
        assert(0xffff_ffff_ffff_ffffu64 & (1u64 << j) != 0) by (bit_vector)
            requires
                j < 64,
        ;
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

/// The bit of an access to a mapped MSR numbers that access, in the first two ranges iff the MSR
/// is covered.
pub(super) proof fn lemma_msr_bit(msr: u32, write: bool)
    requires
        mapped(msr),
    ensures
        0 <= msr_bit(msr, write) < 0xc000,
        msr_at(msr_bit(msr, write)) == msr,
        (msr_bit(msr, write) % 2 == 1) == write,
        (msr_bit(msr, write) < 0x8000) == covered(msr),
{
    let w: int = if write {
        1
    } else {
        0
    };
    let r = range_of(msr);
    let low = msr as int - range_base(r);
    assert(0 <= low < 0x2000 && msr as int % 0x2000 == low);
    let i = 0x4000 * r + 2 * low + w;
    assert(i / 0x4000 == r && i % 0x4000 == 2 * low + w && (2 * low + w) / 2 == low);
}

/// An MSRPM that decides every bit as `policy` does decides every access to a covered MSR but
/// IA32_EFER as `policy` does, and intercepts the others' and IA32_EFER's.
pub(super) proof fn lemma_msr_decides(msr: Seq<u64>, policy: virt::Filter)
    requires
        msr_filled(msr, policy),
    ensures
        msr_decides(msr, policy),
        guarded(msr),
{
    assert forall|m: u32, write: bool| covered(m) && m != super::EFER implies #[trigger] bit_set(
        msr,
        msr_bit(m, write),
    ) == (policy.msr)(m, write) by {
        lemma_msr_bit(m, write);
        assert(bit_set(msr, msr_bit(m, write)) == filled_msr_bit(policy, msr_bit(m, write)));
    }
    assert forall|m: u32, write: bool|
        m == super::EFER || (mapped(m) && !covered(m)) implies #[trigger] bit_set(
        msr,
        msr_bit(m, write),
    ) by {
        lemma_msr_bit(m, write);
        assert(bit_set(msr, msr_bit(m, write)) == filled_msr_bit(policy, msr_bit(m, write)));
    }
}

} // verus!
