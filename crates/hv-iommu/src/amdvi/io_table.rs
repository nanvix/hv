// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The format of AMD's I/O page tables, the host page tables (§2.2.3, Tables 16 to 18), for
//! hv-paging's table engine. hv sets only the bits it uses: PR, Next Level, the address, IR, and
//! IW. It references each table with Next Level naming the level just below, so that no walk skips
//! a level, and with IR and IW set, so that a translation grants the rights of its page's entry.
//! An absent entry is zero, which the IOMMU may cache as a fault that grants nothing.

use hv_paging::format::{Entry, Format};
use vstd::prelude::*;

use crate::second_stage::Rights;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// AMD's I/O page table format.
pub struct AmdIo;

/// IR (bit 61): the entry grants DMA reads.
pub const IR: u64 = 0x2000_0000_0000_0000;

/// IW (bit 62): the entry grants DMA writes.
pub const IW: u64 = 0x4000_0000_0000_0000;

/// The address field of an entry at `level` that maps a page: bits 51:12, 51:21, or 51:30.
fn page_addr_mask(level: u64) -> (m: u64)
    requires
        1 <= level <= 3,
    ensures
        m == spec::page_addr_mask(level as nat),
{
    proof {
        hv_hwspec::bits::proofs::lemma_address_masks();
    }
    if level == 1 {
        0x000f_ffff_ffff_f000
    } else if level == 2 {
        0x000f_ffff_ffe0_0000
    } else {
        0x000f_ffff_c000_0000
    }
}

impl Format for AmdIo {
    type Attrs = Rights;

    open spec fn interp(entry: u64, level: nat) -> Entry<Rights> {
        spec::interp(entry, level)
    }

    open spec fn wf(entry: u64, level: nat) -> bool {
        spec::wf(entry, level)
    }

    open spec fn attrs_wf(attrs: Rights) -> bool {
        attrs.read || attrs.write
    }

    fn decode(entry: u64, level: u64) -> (e: Entry<Rights>) {
        proof {
            proofs::lemma_entry_bits(entry);
        }
        if entry & 1 == 0 {
            Entry::Absent
        } else if entry & 0xe00 == 0 && level <= 3 {
            Entry::Page {
                addr: entry & page_addr_mask(level),
                attrs: Rights { read: entry & IR != 0, write: entry & IW != 0 },
            }
        } else {
            Entry::Table { addr: entry & 0x000f_ffff_ffff_f000 }
        }
    }

    fn encode(e: Entry<Rights>, level: u64) -> (entry: u64) {
        match e {
            Entry::Absent => {
                proof {
                    proofs::lemma_encode_absent(level as nat);
                }
                0
            },
            Entry::Table { addr } => {
                proof {
                    proofs::lemma_encode_table(addr, level);
                }
                addr | ((level - 1) << 9u64) | IR | IW | 1
            },
            Entry::Page { addr, attrs } => {
                let read: u64 = if attrs.read {
                    IR
                } else {
                    0
                };
                let write: u64 = if attrs.write {
                    IW
                } else {
                    0
                };
                proof {
                    proofs::lemma_encode_page(addr, level, read, write);
                }
                addr | read | write | 1
            },
        }
    }
}

} // verus!
