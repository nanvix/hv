// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-ctl's configuration space (docs/architecture/hv-ctl.md, "Its configuration space"): the type
//! 0 header of 256 bytes that hv synthesizes for the function, then zeros up to 1000h, the end of
//! its ECAM page. An access is 1, 2, or 4 bytes, naturally aligned, and reaches the bytes of the
//! doubleword that it covers. A write keeps only the bits that the contract lets the root set
//! (`spec::writable`), and every other bit reads as the contract gives it (`spec::fixed`).

use hv_abi_verus::hvctl::{CLASS, DEVICE_ID, PBA_OFFSET, REVISION, TABLE_OFFSET, VENDOR_ID};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use hv_abi_verus::hvctl::{BAR0_SIZE, MAX_ENTRIES};
#[cfg(verus_only)]
use proofs::*;
#[cfg(verus_only)]
use spec::*;

verus! {

/// The function's configuration space, in bytes: its ECAM page.
pub const SPACE: u16 = 0x1000;

/// The doublewords of the header up to the MSI-X capability's last, the PBA's offset. Every
/// doubleword after them reads 0 and ignores writes.
pub const REGS: u16 = 19;

/// Command's Memory Space Enable (bit 1), Bus Master Enable (bit 2), and INTx Disable (bit 10):
/// the bits of Command that a write keeps.
pub const COMMAND_BITS: u32 = 0x0406;

/// Command's Bus Master Enable (bit 2), without which the function sends no message.
pub const BUS_MASTER: u32 = 0x4;

/// Command's Memory Space Enable (bit 1), without which BAR0 decodes nothing.
pub const MEMORY_SPACE: u32 = 0x2;

/// Status's Capabilities List (bit 4), at bit 20 of its doubleword: the function has a
/// capability, MSI-X's.
pub const CAPABILITIES_LIST: u32 = 1 << 20;

/// BAR0's low bits, which read 4h: a 64-bit, non-prefetchable memory BAR. A write keeps its
/// address bits from 13 on, so that a write of all ones reads back the BAR's size, `BAR0_SIZE`.
pub const BAR0_TYPE: u32 = 0x4;

pub const BAR0_LOW: u32 = 0xffff_e000;

/// Where the MSI-X capability lies, which the capabilities pointer names, and its ID.
pub const MSIX_CAP: u32 = 0x40;

pub const MSIX_ID: u32 = 0x11;

/// Message Control's Function Mask (bit 14) and MSI-X Enable (bit 15), at bits 30 and 31 of the
/// capability's first doubleword: the bits of it that a write keeps.
pub const FUNCTION_MASK: u32 = 1 << 30;

pub const MSIX_ENABLE: u32 = 1 << 31;

/// The configuration space: the header's doublewords as the root reads them, and the MSI-X
/// table's size, N.
pub struct Config {
    regs: [u32; 19],
    entries: u16,
}

impl Config {
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        wf(self@)
    }

    /// The configuration space at reset, for a device whose register window is at `window`, which
    /// BAR0 holds, and whose MSI-X table has `entries` entries. Command, the cache line size, the
    /// interrupt line, and Message Control's bits are clear.
    pub fn new(window: u64, entries: u16) -> (r: Config)
        requires
            window % BAR0_SIZE == 0,
            1 <= entries <= MAX_ENTRIES,
        ensures
            r@.entries == entries,
            forall|i: int| #[trigger] dword(r@, i) & writable(i) == initial(window, i),
    {
        let mut regs = [0u32;19];
        let mut i: u16 = 0;
        while i < REGS
            invariant
                i <= REGS,
                1 <= entries <= MAX_ENTRIES,
                window % BAR0_SIZE == 0,
                forall|j: int|
                    0 <= j < i ==> #[trigger] regs@[j] == fixed(j, entries) | initial(window, j),
            decreases REGS - i,
        {
            let start = if i == 4 {
                window as u32
            } else if i == 5 {
                (window >> 32) as u32
            } else {
                0
            };
            regs[i as usize] = fixed_bits(i, entries) | start;
            i += 1;
        }
        proof {
            lemma_reset(window, entries, ConfigView { regs: regs@, entries });
        }
        Config { regs, entries }
    }

    /// The `size` bytes at `offset`, in the result's low bytes.
    pub fn read(&self, offset: u16, size: u8) -> (r: u32)
        requires
            valid(offset, size),
        ensures
            r == (dword(self@, (offset / 4) as int) >> shift(offset)) & mask(size),
    {
        let i = offset / 4;
        let d = if i < REGS {
            self.regs[i as usize]
        } else {
            0
        };
        (d >> lane_shift(offset)) & size_mask(size)
    }

    /// Writes the low `size` bytes of `value` at `offset`: the bits of the doubleword there that
    /// the access covers, and that the contract lets the root set, take the value's.
    pub fn write(&mut self, offset: u16, size: u8, value: u32)
        requires
            valid(offset, size),
        ensures
            final(self)@.entries == old(self)@.entries,
            forall|i: int| #[trigger]
                dword(final(self)@, i) == if i == (offset / 4) as int {
                    merge(
                        dword(old(self)@, i),
                        (value & mask(size)) << shift(offset),
                        lanes(offset, size) & writable(i),
                    )
                } else {
                    dword(old(self)@, i)
                },
    {
        proof {
            use_type_invariant(&*self);
        }
        let i = offset / 4;
        let lanes = size_mask(size) << lane_shift(offset);
        let v = (value & size_mask(size)) << lane_shift(offset);
        let ghost before = self@;
        if i < REGS {
            let m = lanes & writable_bits(i);
            let d = self.regs[i as usize];
            let merged = (d & !m) | (v & m);
            proof {
                lemma_merge_keeps(d, v, lanes, writable(i as int));
                let regs = before.regs.update(i as int, merged);
                assert forall|j: int| 0 <= j < REGS implies #[trigger] regs[j] & !writable(j)
                    == fixed(j, before.entries) by {
                    if j != i {
                        assert(regs[j] == before.regs[j]);
                    }
                }
            }
            self.regs[i as usize] = merged;
        } else {
            proof {
                lemma_merge_none(0, v, lanes);
            }
        }
    }

    /// The MSI-X table's size, N.
    pub fn entries(&self) -> (r: u16)
        ensures
            r == self@.entries,
            1 <= r <= MAX_ENTRIES,
    {
        proof {
            use_type_invariant(self);
        }
        self.entries
    }

    /// Whether the function's gates for its messages are open (`spec::gates_open`): MSI-X Enable
    /// and Bus Master Enable are set, and the Function Mask is clear. Each entry's own mask is the
    /// table's.
    pub fn open(&self) -> (r: bool)
        ensures
            r == gates_open(self@),
    {
        proof {
            use_type_invariant(self);
        }
        self.regs[16] & MSIX_ENABLE != 0 && self.regs[1] & BUS_MASTER != 0 && self.regs[16]
            & FUNCTION_MASK == 0
    }

    /// Whether BAR0 decodes the register window at `window` (`spec::decodes`): it holds the
    /// window's address, and Memory Space Enable is set.
    pub fn decodes(&self, window: u64) -> (r: bool)
        ensures
            r == decodes(self@, window),
    {
        proof {
            use_type_invariant(self);
        }
        let bar0 = (self.regs[5] as u64) << 32 | (self.regs[4] & BAR0_LOW) as u64;
        bar0 == window && self.regs[1] & MEMORY_SPACE != 0
    }
}

/// `spec::writable(i)`, for a doubleword of the header.
fn writable_bits(i: u16) -> (r: u32)
    ensures
        r == writable(i as int),
{
    if i == 1 {
        COMMAND_BITS
    } else if i == 3 || i == 15 {
        0xff
    } else if i == 4 {
        BAR0_LOW
    } else if i == 5 {
        0xffff_ffff
    } else if i == 16 {
        FUNCTION_MASK | MSIX_ENABLE
    } else {
        0
    }
}

/// `spec::fixed(i, entries)`, for a doubleword of the header.
fn fixed_bits(i: u16, entries: u16) -> (r: u32)
    requires
        1 <= entries <= MAX_ENTRIES,
    ensures
        r == fixed(i as int, entries),
{
    if i == 0 || i == 11 {
        VENDOR_ID as u32 | (DEVICE_ID as u32) << 16
    } else if i == 1 {
        CAPABILITIES_LIST
    } else if i == 2 {
        REVISION as u32 | CLASS << 8
    } else if i == 4 {
        BAR0_TYPE
    } else if i == 13 {
        MSIX_CAP
    } else if i == 16 {
        MSIX_ID | ((entries - 1) as u32) << 16
    } else if i == 17 {
        TABLE_OFFSET
    } else if i == 18 {
        PBA_OFFSET
    } else {
        0
    }
}

/// How far an access at `offset` shifts within its doubleword, in bits.
fn lane_shift(offset: u16) -> (r: u32)
    ensures
        r == shift(offset),
{
    ((offset % 4) * 8) as u32
}

/// The low `size` bytes of a doubleword.
fn size_mask(size: u8) -> (r: u32)
    requires
        size == 1 || size == 2 || size == 4,
    ensures
        r == mask(size),
{
    if size == 1 {
        0xff
    } else if size == 2 {
        0xffff
    } else {
        0xffff_ffff
    }
}

} // verus!
