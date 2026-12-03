// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about where the fault-recording registers lie.

use vstd::prelude::*;

use crate::regs::WINDOW;

verus! {

/// `count` registers of 16 bytes from `offset`, a multiple of 16, end within the window.
pub proof fn lemma_records_fit(offset: u64, count: u64)
    requires
        offset & 0xf == 0,
        offset <= WINDOW,
        count <= (WINDOW - offset) / 16,
    ensures
        offset % 16 == 0,
        offset + 16 * count <= WINDOW,
{
    assert(offset % 16 == 0) by (bit_vector)
        requires
            offset & 0xf == 0,
    ;
    assert(16 * count <= WINDOW - offset) by (nonlinear_arith)
        requires
            count <= (WINDOW - offset) / 16,
            offset <= WINDOW,
    ;
}

/// Register `index` of `count` registers of 16 bytes from `offset`, which end within the window,
/// does too, and starts 16 × `index` bytes in.
pub proof fn lemma_record_fits(offset: u64, count: u64, index: u64)
    requires
        offset % 16 == 0,
        offset + 16 * count <= WINDOW,
        index < count,
    ensures
        (offset + 16 * index) % 16 == 0,
        offset + 16 * index + 16 <= WINDOW,
        offset + 16 * index < offset + 16 * count,
        (16 * index) % 16 == 0,
{
    assert(16 * index + 16 <= 16 * count) by (nonlinear_arith)
        requires
            index < count,
    ;
    assert((offset + 16 * index) % 16 == 0) by (nonlinear_arith)
        requires
            offset % 16 == 0,
    ;
    assert((16 * index) % 16 == 0) by (nonlinear_arith);
}

} // verus!
