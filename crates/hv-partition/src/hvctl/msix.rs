// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-ctl's MSI-X table and pending bit array (docs/architecture/hv-ctl.md, "Its registers"), in
//! BAR0's two pages: the table's N entries of 16 bytes from offset 0, and the PBA's N bits from
//! offset 1000h. An entry's Message Address (low and high) and Message Data are read and written as
//! stored. Its Vector Control keeps only bit 0, the mask, which reset sets: the other bits are
//! reserved, so they read 0 and ignore writes. The PBA is read-only, and every other offset reads 0
//! and ignores writes. An access is 4 or 8 bytes, naturally aligned.
//!
//! hv raises an entry when it has news for the root on it (hv-ctl.md, "Delivery"): `raise` sends
//! the entry's message at once if nothing masks it, and sets its pending bit otherwise, and
//! `flush` sends what's pending once nothing masks it any more. Each message is read when it's
//! sent, and the message rule (`message`) says what hv sends for it.

use vstd::prelude::*;

use super::message::{self, Delivery};
use crate::root::cpus::RootCpus;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use hv_abi_verus::hvctl::MAX_ENTRIES;
#[cfg(verus_only)]
use proofs::*;
#[cfg(verus_only)]
use spec::*;

verus! {

/// The table's doublewords: 4 for each of at most `MAX_ENTRIES` entries.
pub const TABLE_DWORDS: u16 = 1020;

/// Where the PBA's doublewords start in BAR0, in doublewords (`PBA_OFFSET`), and how many there
/// are: a bit for each of at most `MAX_ENTRIES` entries.
pub const PBA_START: u16 = 0x400;

pub const PBA_DWORDS: u16 = 8;

/// Vector Control's Mask Bit (bit 0).
pub const MASKED: u32 = 1;

/// The MSI-X table and PBA, and the table's size, N.
pub struct Msix {
    table: [u32; 1020],
    pending: [u32; 8],
    entries: u16,
}

impl Msix {
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        wf(self@)
    }

    /// The table and PBA at reset, for `entries` entries: every entry masked, with its address and
    /// data 0, and no message pending.
    pub fn new(entries: u16) -> (r: Msix)
        requires
            1 <= entries <= MAX_ENTRIES,
        ensures
            r@.entries == entries,
            forall|i: int| #[trigger] dword(r@, i) == initial(entries, i),
    {
        let mut table = [0u32;1020];
        let mut k: u16 = 0;
        while k < entries
            invariant
                k <= entries <= MAX_ENTRIES,
                forall|i: int|
                    0 <= i < TABLE_DWORDS ==> #[trigger] table@[i] == if i < 4 * k && i % 4 == 3 {
                        MASKED
                    } else {
                        0
                    },
            decreases entries - k,
        {
            table[(4 * k + 3) as usize] = MASKED;
            k += 1;
        }
        let pending = [0u32;8];
        proof {
            assert forall|j: int| entries <= j < 256 implies pending@[j / 32] & bit(j) == 0 by {
                lemma_zero(bit(j));
            }
        }
        Msix { table, pending, entries }
    }

    /// The `size` bytes at `offset` in BAR0.
    pub fn read(&self, offset: u16, size: u8) -> (r: u64)
        requires
            valid(offset, size),
        ensures
            r == value(self@, offset, size),
    {
        let i = offset / 4;
        let low = self.dword(i) as u64;
        if size == 4 {
            low
        } else {
            low | (self.dword(i + 1) as u64) << 32
        }
    }

    /// Writes `size` bytes of `value` at `offset` in BAR0: the table's doublewords take them, but
    /// for Vector Control's reserved bits, and every other offset ignores them.
    pub fn write(&mut self, offset: u16, size: u8, value: u64)
        requires
            valid(offset, size),
        ensures
            final(self)@.entries == old(self)@.entries,
            final(self)@.pending == old(self)@.pending,
            forall|i: int| #[trigger]
                dword(final(self)@, i) == if written(old(self)@, offset, size, i) {
                    stored(i, part(value, offset, i))
                } else {
                    dword(old(self)@, i)
                },
    {
        proof {
            use_type_invariant(&*self);
            lemma_even(offset, size);
        }
        let i = offset / 4;
        if i < 4 * self.entries {
            self.table[i as usize] = keep(i, value as u32);
            if size == 8 {
                self.table[(i + 1) as usize] = keep(i + 1, (value >> 32) as u32);
            }
        }
    }

    /// Raises entry `k`, as hv does when it has news for the root on it, with the function's gates
    /// `open` (`Config::open`). If they are, and the entry's mask is clear, hv delivers its message
    /// now, read now, through `out`: the IPI that the message rule gives for it among the root's
    /// vCPUs `cpus`, or a dropped message. Otherwise it sets the entry's pending bit. hv ignores an
    /// entry past N.
    pub fn raise<D: Delivery>(&mut self, k: u16, open: bool, cpus: &RootCpus, out: &mut D)
        ensures
            final(self)@ == if k < old(self)@.entries {
                with_pending(old(self)@, k as int, !unmasked(old(self)@, open, k as int))
            } else {
                old(self)@
            },
            final(out).delivered() == if k < old(self)@.entries && unmasked(
                old(self)@,
                open,
                k as int,
            ) {
                old(out).delivered().push(delivery(old(self)@, k as int, cpus@))
            } else {
                old(out).delivered()
            },
            settled(old(self)@, open) ==> settled(final(self)@, open),
    {
        proof {
            use_type_invariant(&*self);
        }
        if k >= self.entries {
            return;
        }
        let ghost before = self@;
        let send = open && !self.is_masked(k);
        if send {
            let ipi = self.delivery_of(k, cpus);
            self.set_pending(k, false);
            out.deliver(ipi);
        } else {
            self.set_pending(k, true);
        }
        proof {
            assert forall|j: int| 0 <= j < 256 implies #[trigger] pending(self@, j) == if j
                == k as int {
                !send
            } else {
                pending(before, j)
            } by {
                lemma_with_pending(before, k as int, !send, j);
            }
        }
    }

    /// Delivers, through `out`, what's pending and may now be sent, with the function's gates
    /// `open`, as hv does after each write that may open a gate: each pending entry that nothing
    /// masks, in order, with its message read now, and its pending bit cleared. Every other bit
    /// stays, so no entry is left waiting that may send (`spec::settled`).
    pub fn flush<D: Delivery>(&mut self, open: bool, cpus: &RootCpus, out: &mut D)
        ensures
            final(self)@.table == old(self)@.table,
            final(self)@.entries == old(self)@.entries,
            forall|k: int|
                0 <= k < old(self)@.entries ==> #[trigger] pending(final(self)@, k) == (pending(
                    old(self)@,
                    k,
                ) && !unmasked(old(self)@, open, k)),
            final(out).delivered() == old(out).delivered() + flushed(
                old(self)@,
                open,
                cpus@,
                old(self)@.entries as int,
            ),
            settled(final(self)@, open),
    {
        proof {
            use_type_invariant(&*self);
        }
        let ghost m = self@;
        let ghost first = out.delivered();
        proof {
            assert(first + flushed(m, open, cpus@, 0) =~= first);
        }
        let n = self.entries;
        let mut k: u16 = 0;
        while k < n
            invariant
                k <= n,
                n == m.entries,
                wf(m),
                self@.table == m.table,
                self@.entries == n,
                forall|j: int|
                    0 <= j < 256 ==> #[trigger] pending(self@, j) == if j < k {
                        pending(m, j) && !unmasked(m, open, j)
                    } else {
                        pending(m, j)
                    },
                out.delivered() == first + flushed(m, open, cpus@, k as int),
            decreases n - k,
        {
            let ghost before = self@;
            let ghost sent = out.delivered();
            if open && self.is_pending(k) && !self.is_masked(k) {
                let ipi = self.delivery_of(k, cpus);
                self.set_pending(k, false);
                out.deliver(ipi);
                proof {
                    assert(first + flushed(m, open, cpus@, k + 1) =~= sent.push(ipi));
                    assert forall|j: int| 0 <= j < 256 implies #[trigger] pending(self@, j) == if j
                        == k as int {
                        false
                    } else {
                        pending(before, j)
                    } by {
                        lemma_with_pending(before, k as int, false, j);
                    }
                }
            }
            k += 1;
        }
    }

    /// Whether entry `k`'s pending bit is set.
    fn is_pending(&self, k: u16) -> (r: bool)
        requires
            k < 256,
        ensures
            r == pending(self@, k as int),
    {
        proof {
            use_type_invariant(self);
        }
        self.pending[(k / 32) as usize] & (1u32 << ((k % 32) as u32)) != 0
    }

    /// Whether entry `k`'s Vector Control masks it.
    fn is_masked(&self, k: u16) -> (r: bool)
        requires
            k < self@.entries,
        ensures
            r == masked(self@, k as int),
    {
        proof {
            use_type_invariant(self);
        }
        self.table[(4 * k + 3) as usize] & MASKED != 0
    }

    /// What hv delivers for entry `k`, its message read now (`spec::delivery`).
    fn delivery_of(&self, k: u16, cpus: &RootCpus) -> (r: Option<message::Ipi>)
        requires
            k < self@.entries,
        ensures
            r == delivery(self@, k as int, cpus@),
    {
        proof {
            use_type_invariant(self);
        }
        let e = (4 * k) as usize;
        let address = self.table[e] as u64 | (self.table[e + 1] as u64) << 32;
        message::ipi(address, self.table[e + 2], cpus)
    }

    /// Sets entry `k`'s pending bit if `on`, and clears it otherwise.
    fn set_pending(&mut self, k: u16, on: bool)
        requires
            k < old(self)@.entries,
        ensures
            final(self)@ == with_pending(old(self)@, k as int, on),
    {
        proof {
            use_type_invariant(&*self);
        }
        let i = (k / 32) as usize;
        let b = 1u32 << ((k % 32) as u32);
        let w = if on {
            self.pending[i] | b
        } else {
            self.pending[i] & !b
        };
        proof {
            let after = with_pending(self@, k as int, on);
            assert(self@.pending.update(i as int, w) == after.pending);
            assert forall|j: int| after.entries <= j < 256 implies !(#[trigger] pending_bit(
                after.pending,
                j,
            )) by {
                lemma_with_pending(self@, k as int, on, j);
            }
        }
        self.pending[i] = w;
    }

    /// The doubleword at BAR0 offset `4 * i`.
    fn dword(&self, i: u16) -> (r: u32)
        ensures
            r == dword(self@, i as int),
    {
        proof {
            use_type_invariant(self);
        }
        if i < 4 * self.entries {
            self.table[i as usize]
        } else if i >= PBA_START && i - PBA_START < PBA_DWORDS {
            self.pending[(i - PBA_START) as usize]
        } else {
            0
        }
    }
}

/// What the table's doubleword `i` keeps of `v`.
fn keep(i: u16, v: u32) -> (r: u32)
    ensures
        r == stored(i as int, v),
{
    if i % 4 == 3 {
        v & MASKED
    } else {
        v
    }
}

} // verus!
