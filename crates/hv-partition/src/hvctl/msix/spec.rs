// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-ctl's MSI-X table and PBA as hv-ctl.md gives them.
use vstd::prelude::*;

use super::*;
#[cfg(verus_only)]
use hv_abi_verus::hvctl::BAR0_SIZE;

verus! {

/// The table and the PBA as values, and N.
pub struct MsixView {
    pub table: Seq<u32>,
    pub pending: Seq<u32>,
    pub entries: u16,
}

impl View for Msix {
    type V = MsixView;

    open(super) spec fn view(&self) -> MsixView {
        MsixView { table: self.table@, pending: self.pending@, entries: self.entries }
    }
}

/// The table and the PBA have their sizes, and N is from 1 to `MAX_ENTRIES`.
pub open spec fn wf(m: MsixView) -> bool {
    &&& m.table.len() == TABLE_DWORDS
    &&& m.pending.len() == PBA_DWORDS
    &&& 1 <= m.entries <= MAX_ENTRIES
}

/// The doubleword at BAR0 offset `4 * i`, as the root reads it: the N entries' doublewords, the
/// PBA's, and 0 everywhere else.
pub open spec fn dword(m: MsixView, i: int) -> u32 {
    if 0 <= i < 4 * m.entries {
        m.table[i]
    } else if PBA_START <= i < PBA_START + PBA_DWORDS {
        m.pending[i - PBA_START]
    } else {
        0
    }
}

/// What the doubleword at BAR0 offset `4 * i` reads at reset, with N `entries`: each entry's
/// Vector Control masks it, and every other doubleword is 0.
pub open spec fn initial(entries: u16, i: int) -> u32 {
    if 0 <= i < 4 * entries && i % 4 == 3 {
        MASKED
    } else {
        0
    }
}

/// An access of `size` bytes at `offset` in BAR0: 4 or 8 bytes, naturally aligned.
pub open spec fn valid(offset: u16, size: u8) -> bool {
    &&& size == 4 || size == 8
    &&& offset < BAR0_SIZE
    &&& offset % (size as u16) == 0
}

/// What an access of `size` bytes at `offset` reads.
pub open spec fn value(m: MsixView, offset: u16, size: u8) -> u64 {
    let i = (offset / 4) as int;
    if size == 4 {
        dword(m, i) as u64
    } else {
        dword(m, i) as u64 | (dword(m, i + 1) as u64) << 32
    }
}

/// Whether a write of `size` bytes at `offset` reaches the doubleword at `4 * i`: one of the
/// table's that the access covers.
pub open spec fn written(m: MsixView, offset: u16, size: u8, i: int) -> bool {
    &&& 0 <= i < 4 * m.entries
    &&& offset / 4 <= i < offset / 4 + size / 4
}

/// The doubleword of `value` that a write at `offset` puts at `4 * i`: its low half first.
pub open spec fn part(value: u64, offset: u16, i: int) -> u32 {
    if i == offset / 4 {
        value as u32
    } else {
        (value >> 32) as u32
    }
}

/// What the table's doubleword `i` keeps of `v`, written to it: all of it, but only the mask of a
/// Vector Control, whose other bits are reserved.
pub open spec fn stored(i: int, v: u32) -> u32 {
    if i % 4 == 3 {
        v & MASKED
    } else {
        v
    }
}

/// An 8-byte access starts at an even doubleword, so it stays within one entry.
pub proof fn lemma_even(offset: u16, size: u8)
    requires
        valid(offset, size),
    ensures
        size == 8 ==> (offset / 4) % 2 == 0,
{
    if size == 8 {
        assert((offset / 4) % 2 == 0) by (bit_vector)
            requires
                offset % 8 == 0,
        ;
    }
}

} // verus!
