// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The format of second-stage tables in legacy mode (§3.7, Tables 41 to 47), for hv-paging's
//! table engine. hv sets only the bits it uses (R, W, PS, and the address), and references
//! tables with R and W set, so that a translation grants the rights of its page's entry.

use hv_paging::format::{Entry, Format};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The DMA rights that a page grants; DMA has no execute right (§3.7.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rights {
    pub read: bool,
    pub write: bool,
}

/// The second-stage table format.
pub struct SecondStage;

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

impl Format for SecondStage {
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
        if entry & 3 == 0 {
            Entry::Absent
        } else if level == 1 || ((level == 2 || level == 3) && entry & 0x80 != 0) {
            Entry::Page {
                addr: entry & page_addr_mask(level),
                attrs: Rights { read: entry & 1 != 0, write: entry & 2 != 0 },
            }
        } else {
            Entry::Table { addr: entry & 0x000f_ffff_ffff_f000 }
        }
    }

    fn encode(e: Entry<Rights>, level: u64) -> (entry: u64) {
        match e {
            Entry::Absent => {
                proof {
                    assert(0u64 & 3 == 0) by (bit_vector);
                }
                0
            },
            Entry::Table { addr } => {
                proof {
                    proofs::lemma_encode_table(addr, level as nat);
                }
                addr | 3
            },
            Entry::Page { addr, attrs } => {
                let ps: u64 = if level == 1 {
                    0
                } else {
                    0x80
                };
                let read: u64 = if attrs.read {
                    1
                } else {
                    0
                };
                let write: u64 = if attrs.write {
                    2
                } else {
                    0
                };
                proof {
                    proofs::lemma_encode_page(addr, level as nat, ps, read, write);
                }
                addr | ps | read | write
            },
        }
    }
}

} // verus!
