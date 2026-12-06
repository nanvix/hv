// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-ctl's MSI-X table and PBA as hv-ctl.md gives them.
use vstd::prelude::*;

use super::*;
use crate::hvctl::message::Ipi;
use crate::hvctl::message::spec::ipi_for;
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

/// The table and the PBA have their sizes, N is from 1 to `MAX_ENTRIES`, and no entry past N is
/// pending: of the PBA's 256 bits, only the first N are ever set.
pub open spec fn wf(m: MsixView) -> bool {
    &&& m.table.len() == TABLE_DWORDS
    &&& m.pending.len() == PBA_DWORDS
    &&& 1 <= m.entries <= MAX_ENTRIES
    &&& forall|k: int| m.entries <= k < 256 ==> !(#[trigger] pending_bit(m.pending, k))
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

/// Entry `k`'s bit in its PBA doubleword, `k / 32`.
pub open spec fn bit(k: int) -> u32 {
    1u32 << ((k % 32) as u32)
}

/// Whether bit `k` of the PBA's doublewords `pba`, entry `k`'s, is set.
pub open spec fn pending_bit(pba: Seq<u32>, k: int) -> bool {
    pba[k / 32] & bit(k) != 0
}

/// Whether entry `k` has a message pending: its bit in the PBA.
pub open spec fn pending(m: MsixView, k: int) -> bool {
    pending_bit(m.pending, k)
}

/// Whether entry `k`'s Vector Control masks it.
pub open spec fn masked(m: MsixView, k: int) -> bool {
    m.table[4 * k + 3] & MASKED != 0
}

/// Whether entry `k` may send, with the function's gates `open`: MSI-X Enable and Bus Master
/// Enable set, and the Function Mask clear (`config::spec::gates_open`). The entry's own mask is
/// the last gate.
pub open spec fn unmasked(m: MsixView, open: bool, k: int) -> bool {
    open && !masked(m, k)
}

/// What hv delivers for entry `k`, its message read now: the IPI that the message rule gives, or
/// `None` for a message that hv drops.
pub open spec fn delivery(m: MsixView, k: int, cpus: Seq<Option<u32>>) -> Option<Ipi> {
    ipi_for(m.table[4 * k] as u64 | (m.table[4 * k + 1] as u64) << 32, m.table[4 * k + 2], cpus)
}

/// `m` with entry `k`'s pending bit set if `on`, and clear otherwise.
pub open spec fn with_pending(m: MsixView, k: int, on: bool) -> MsixView {
    let w = m.pending[k / 32];
    MsixView {
        table: m.table,
        pending: m.pending.update(
            k / 32,
            if on {
                w | bit(k)
            } else {
                w & !bit(k)
            },
        ),
        entries: m.entries,
    }
}

/// What a flush delivers for the first `n` entries, with the function's gates `open`: for each
/// entry, in order, that is pending and may send, its delivery.
pub open spec fn flushed(m: MsixView, open: bool, cpus: Seq<Option<u32>>, n: int) -> Seq<
    Option<Ipi>,
>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else if pending(m, n - 1) && unmasked(m, open, n - 1) {
        flushed(m, open, cpus, n - 1).push(delivery(m, n - 1, cpus))
    } else {
        flushed(m, open, cpus, n - 1)
    }
}

/// No entry waits that may send, with the function's gates `open`: what `raise` keeps, and what a
/// flush leaves.
pub open spec fn settled(m: MsixView, open: bool) -> bool {
    forall|k: int| 0 <= k < m.entries ==> !(#[trigger] pending(m, k) && unmasked(m, open, k))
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
