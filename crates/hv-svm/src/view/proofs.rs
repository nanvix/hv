// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Segment attributes round-trip exactly between hv-virt's view and the VMCB, with bits 11:8
//! beside it.

use vstd::prelude::*;

use super::spec::*;

verus! {

/// Encoding a segment's attributes in hv-virt's view, keeping bits 11:8 beside the VMCB, and
/// decoding them gives them back.
pub proof fn lemma_attributes(a: u64)
    requires
        a <= 0xffff,
    ensures
        attributes(vmcb_attributes(a), reserved(a)) == a,
{
    let (v, r) = (vmcb_attributes(a), reserved(a));
    assert((v & 0xff) | ((v & 0xf00) << 4) | ((r & 0xf) << 8) == a) by (bit_vector)
        requires
            a <= 0xffff,
            v == (a & 0xff) | ((a >> 4) & 0xf00),
            r == (a >> 8) & 0xf,
    ;
}

/// Decoding VMCB attributes `v` with bits 11:8 `r` and encoding them gives back both.
pub proof fn lemma_vmcb_attributes(v: u64, r: u64)
    requires
        v <= 0xfff,
        r <= 0xf,
    ensures
        vmcb_attributes(attributes(v, r)) == v,
        reserved(attributes(v, r)) == r,
        attributes(v, r) <= 0xffff,
{
    let a = attributes(v, r);
    assert((a & 0xff) | ((a >> 4) & 0xf00) == v && (a >> 8) & 0xf == r && a <= 0xffff)
        by (bit_vector)
        requires
            v <= 0xfff,
            r <= 0xf,
            a == (v & 0xff) | ((v & 0xf00) << 4) | ((r & 0xf) << 8),
    ;
}

} // verus!
