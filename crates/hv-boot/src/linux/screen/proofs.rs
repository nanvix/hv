// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The arithmetic of masks and of the framebuffer's size.

use vstd::prelude::*;

verus! {

broadcast use {
    vstd::std_specs::bits::axiom_u32_trailing_zeros,
    vstd::std_specs::bits::axiom_u32_leading_zeros,
};

/// A nonempty mask's lowest set bit isn't above its highest one.
pub proof fn lemma_bits(mask: u32)
    requires
        mask != 0,
    ensures
        mask.leading_zeros() < 32,
        mask.trailing_zeros() + mask.leading_zeros() <= 31,
{
    let low = mask.trailing_zeros();
    assert((mask >> low) & 1u32 == 1u32);
}

/// A line of `stride` pixels of `depth` bits each has fewer than 2^48 bits.
pub proof fn lemma_line(stride: u32, depth: u16)
    ensures
        stride * depth <= 0xffff_ffff * 0xffff,
{
    assert(stride * depth <= 0xffff_ffff * 0xffff) by (nonlinear_arith)
        requires
            stride <= 0xffff_ffff,
            depth <= 0xffff,
    ;
}

/// `height` lines of `linelength` bytes each, both 16-bit numbers, span fewer than 2^32 bytes.
pub proof fn lemma_frame(linelength: u64, height: u32)
    requires
        linelength <= 0xffff,
        height <= 0xffff,
    ensures
        linelength * height <= 0xffff * 0xffff,
{
    assert(linelength * height <= 0xffff * 0xffff) by (nonlinear_arith)
        requires
            linelength <= 0xffff,
            height <= 0xffff,
    ;
}

} // verus!
