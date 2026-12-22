// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Bit facts about the ICR values that hv composes.

use vstd::prelude::*;

verus! {

/// The fields of an NMI to `d`.
#[verifier::bit_vector]
pub(super) proof fn lemma_nmi(d: u64)
    requires
        d <= 0xffff_ffff,
    ensures
        ((d << 32) | 0x400) & 0xfff3_2000 == 0,
        (((d << 32) | 0x400) >> 11) & 1 == 0,
        (((d << 32) | 0x400) >> 18) & 3 == 0,
        ((d << 32) | 0x400) >> 32 == d,
        (((d << 32) | 0x400) >> 8) & 7 == 4,
{
}

/// The fields of an asserted, level-triggered INIT to `d`.
#[verifier::bit_vector]
pub(super) proof fn lemma_init(d: u64)
    requires
        d <= 0xffff_ffff,
    ensures
        ((d << 32) | 0xc500) & 0xfff3_2000 == 0,
        (((d << 32) | 0xc500) >> 11) & 1 == 0,
        (((d << 32) | 0xc500) >> 18) & 3 == 0,
        ((d << 32) | 0xc500) >> 32 == d,
        (((d << 32) | 0xc500) >> 8) & 7 == 5,
        ((d << 32) | 0xc500) & 0xc000 == 0xc000,
{
}

/// The fields of a start-up IPI to `d` at `page`.
#[verifier::bit_vector]
pub(super) proof fn lemma_startup(d: u64, page: u64)
    requires
        d <= 0xffff_ffff,
        page <= 0xff,
    ensures
        ((d << 32) | 0x600 | page) & 0xfff3_2000 == 0,
        (((d << 32) | 0x600 | page) >> 11) & 1 == 0,
        (((d << 32) | 0x600 | page) >> 18) & 3 == 0,
        ((d << 32) | 0x600 | page) >> 32 == d,
        (((d << 32) | 0x600 | page) >> 8) & 7 == 6,
        ((d << 32) | 0x600 | page) & 0xff == page,
{
}

/// The fields of a fixed, edge-triggered IPI to `d` with vector `v`.
#[verifier::bit_vector]
pub(super) proof fn lemma_fixed(d: u64, v: u64)
    requires
        d <= 0xffff_ffff,
        v <= 0xff,
    ensures
        ((d << 32) | v) & 0xfff3_2000 == 0,
        (((d << 32) | v) >> 11) & 1 == 0,
        (((d << 32) | v) >> 18) & 3 == 0,
        ((d << 32) | v) >> 32 == d,
        (((d << 32) | v) >> 8) & 7 == 0,
        ((d << 32) | v) & 0xff == v,
        ((d << 32) | v) & 0x8000 == 0,
{
}

} // verus!
