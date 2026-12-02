// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the layout of the MSR and I/O bitmaps.

use vstd::prelude::*;

use super::*;

verus! {

/// The four MSR bitmaps start at offsets 0, 400H, 800H, and C00H of the MSR-bitmap page.
pub proof fn lemma_msr_bitmap_offsets()
    ensures
        msr_bitmap_offset(0x10, false) == 0,
        msr_bitmap_offset(0xc000_0080, false) == 0x400,
        msr_bitmap_offset(0x10, true) == 0x800,
        msr_bitmap_offset(0xc000_0080, true) == 0xc00,
{
}

/// The bit of an MSR that the bitmaps cover lies in the 1-KByte bitmap for its range and kind of
/// access, so the four bitmaps tile the MSR-bitmap page.
pub proof fn lemma_msr_bit_in_bitmap(msr: u32, write: bool)
    requires
        msr_in_bitmaps(msr),
    ensures
        msr_bitmap_offset(msr, write) % 0x400 == 0,
        msr_bitmap_offset(msr, write) < 0x1000,
        (msr & 0x1fff) as u64 / 64 * 8 + 8 <= 0x400,
{
    assert(msr & 0x1fff <= 0x1fff) by (bit_vector);
}

/// The bit of every I/O port lies in its 4-KByte I/O bitmap.
pub proof fn lemma_io_bit_in_bitmap(port: u16)
    ensures
        port < 0x8000 ==> port as u64 / 64 * 8 + 8 <= 0x1000,
        port >= 0x8000 ==> (port - 0x8000) as u64 / 64 * 8 + 8 <= 0x1000,
{
}

} // verus!
