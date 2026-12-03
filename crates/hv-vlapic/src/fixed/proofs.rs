// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the vLAPIC's fixed interrupts.

use vstd::prelude::*;

use hv_hwspec::lapic::*;

use super::Fixed;

verus! {

broadcast use crate::vectors::proofs::lemma_view_len;

/// A vLAPIC's vector registers hold one flag per vector.
pub broadcast proof fn lemma_fixed_wf(f: Fixed)
    ensures
        #[trigger] lapic_wf(f@),
{
}

/// Comparing bits 7:4 of two vectors in place compares their classes, and keeping only those
/// bits keeps the class with a zero sub-class.
proof fn lemma_class_bits(a: u8, b: u8)
    ensures
        (a & 0xf0 >= b & 0xf0) == (class(a) >= class(b)),
        class(b & 0xf0) == class(b),
        b & 0xf0 & 0xf == 0,
{
    assert((a & 0xf0 >= b & 0xf0) == (a >> 4u8 >= b >> 4u8)) by (bit_vector);
    assert((b & 0xf0) >> 4u8 == b >> 4u8) by (bit_vector);
    assert(b & 0xf0 & 0xf == 0) by (bit_vector);
}

/// The PPR that `Fixed::ppr` computes from ISRV is one that the model allows.
pub(super) proof fn lemma_ppr(l: Lapic, isrv_value: u8, r: u8)
    requires
        isrv_value == isrv(l),
        r == if l.tpr & 0xf0 >= isrv_value & 0xf0 {
            l.tpr
        } else {
            isrv_value & 0xf0
        },
    ensures
        ppr_allows(l, r),
{
    lemma_class_bits(l.tpr, isrv_value);
}

} // verus!
