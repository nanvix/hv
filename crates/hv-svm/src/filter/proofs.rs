// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Filling the maps decides each bit, and so each access, as the policy does, but for the accesses
//! that hv guards: they hold the policy's filter. Every filter's MSRPM intercepts the x2APIC ICR's
//! writes (`lemma_icr_exits`).

use hv_hwspec::bits::bit;
use hv_virt::filter::spec as virt;
use vstd::prelude::*;

use super::spec::*;
use super::{Filter, ICR, Kept};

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

/// The bit of the MSRPM that decides an access to `msr`, a write if `write`, from the range that holds
/// the MSR, one of the two that a policy decides, and the range's first MSR.
pub(super) proof fn lemma_msr_bit_from(msr: u32, write: bool, range: usize, base: u32)
    requires
        range == 0 && base == 0 || range == 1 && base == 0xc000_0000,
        base <= msr < base + 0x2000,
    ensures
        msr_bit(msr, write) == 0x4000 * range + 2 * (msr - base) + if write {
            1int
        } else {
            0
        },
        0 <= msr_bit(msr, write) < 0x8000,
{
    assert(msr % 0x2000 == msr - base) by (bit_vector)
        requires
            base == 0 || base == 0xc000_0000,
            base <= msr,
            msr < base + 0x2000,
    ;
}

/// An MSRPM that decides every bit as `policy` does decides every access to a covered MSR but
/// those that it keeps as `policy` does, and intercepts the others' and the kept ones.
pub(super) proof fn lemma_msr_decides(msr: Seq<u64>, policy: virt::Filter)
    requires
        msr_filled(msr, policy),
    ensures
        msr_decides(msr, policy),
        guarded(msr),
{
    assert forall|m: u32, write: bool| covered(m) && !keeps(m, write) implies #[trigger] bit_set(
        msr,
        msr_bit(m, write),
    ) == (policy.msr)(m, write) by {
        lemma_msr_bit(m, write);
        assert(bit_set(msr, msr_bit(m, write)) == filled_msr_bit(policy, msr_bit(m, write)));
    }
    assert forall|m: u32, write: bool|
        keeps(m, write) || (mapped(m) && !covered(m)) implies #[trigger] bit_set(
        msr,
        msr_bit(m, write),
    ) by {
        lemma_msr_bit(m, write);
        assert(bit_set(msr, msr_bit(m, write)) == filled_msr_bit(policy, msr_bit(m, write)));
    }
}

/// Filter `f`'s MSRPM, as every filter's (`Filter::inv`), intercepts the x2APIC ICR's writes with
/// bit 33 of the word that holds their bit (`Filter::icr_word`).
pub proof fn lemma_icr_exits(f: Filter)
    requires
        f.inv(),
    ensures
        bit(f.icr_word(), 33),
{
    assert(msr_bit(ICR, true) == 0x1061);
}

/// A filled IOPM makes every access that wraps past port FFFFh exit.
pub(super) proof fn lemma_wraps(io: Seq<u64>, policy: virt::Filter)
    requires
        io_filled(io, policy),
    ensures
        wraps(io),
{
    assert forall|i: int| 0x1_0000 <= i < 0x1_0003 implies #[trigger] bit_set(io, i) by {
        assert(bit_set(io, i) == filled_io_bit(policy, i));
    }
}

/// An IOPM and an MSRPM that decide each port and each access to a covered MSR but those that the
/// MSRPM keeps as `policy` does, with `policy`'s decisions for the kept ones, hold `policy`'s
/// filter.
pub(super) proof fn lemma_filled(io: Seq<u64>, msr: Seq<u64>, kept: Kept, policy: virt::Filter)
    requires
        io_filled(io, policy),
        msr_decides(msr, policy),
        kept == kept_of(policy),
    ensures
        view_of(io, msr, kept) == built(policy),
{
    let (v, p) = (view_of(io, msr, kept), built(policy));
    assert forall|port: u16| #[trigger] (v.port)(port) == (p.port)(port) by {
        assert(bit_set(io, port as int) == filled_io_bit(policy, port as int));
    }
    assert forall|m: u32, write: bool| #[trigger] (v.msr)(m, write) == (p.msr)(m, write) by {
        if covered(m) && !keeps(m, write) {
            assert(bit_set(msr, msr_bit(m, write)) == (policy.msr)(m, write));
        }
    }
    assert(v.port =~= p.port);
    assert(v.msr =~= p.msr);
}

} // verus!
