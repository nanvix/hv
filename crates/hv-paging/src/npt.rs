// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The NPT format: the entries of AMD's nested page tables (AMD64 APM Vol. 2 §15.25), which the
//! address spaces of hv's partitions use under SVM. A nested walk runs in the host's paging mode,
//! so NPT entries are the entries of 4-level x86-64 paging, as hv runs it (`x64`, APM Vol. 2
//! §5.4), and the walk treats every access as a user access.

use vstd::prelude::*;

use crate::format::{Entry, Format};
use crate::hv::PAT;
use crate::nested::{MemType, Nested, Rights};

#[cfg(verus_keep_ghost)]
pub mod cache;
pub mod fault;
#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// What an NPT entry that maps a page says besides the page's address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Attrs {
    /// R/W (bit 1): writes may use the page.
    pub writable: bool,
    /// NX (bit 63): instruction fetches may not use the page.
    pub no_execute: bool,
    /// The entry of the host's PAT that selects the page's memory type, 0 to 7: 4 * PAT + 2 * PCD
    /// + PWT.
    pub pat: u8,
    /// Bit 11, one of the bits that the processor ignores: a mark that software keeps in the
    /// page's entry, such as the one that tells a large mapping's pages from 4 KiB mappings.
    pub mark: bool,
}

/// The entries of NPT. Every entry sets U/S, since nested walks are user accesses, and entries
/// that reference a table set R/W, so that a page's rights are those of its own entry. Every
/// entry sets the accessed flag and bit 6, a page's dirty flag, so that the processor never writes
/// them: an entry that references a table sets bit 6 too, which the processor ignores there (APM
/// Vol. 2 §5.4.1), since §15.25.5 says that the walks of a guest's tables set the dirty bits of
/// the nested entries that they touch. G stays clear.
pub struct Npt;

/// P, R/W, U/S, A, and bit 6, which the processor ignores here: an entry that references a table.
const TABLE: u64 = 0x67;

/// Bits 51:12, the address of a table or of a 4 KiB page.
const ADDR: u64 = 0x000f_ffff_ffff_f000;

/// The address field of a page's entry at `level`.
fn page_addr_mask(level: u64) -> (mask: u64)
    ensures
        mask == spec::page_addr_mask(level as nat),
{
    if level == 2 {
        0x000f_ffff_ffe0_0000
    } else if level == 3 {
        0x000f_ffff_c000_0000
    } else {
        ADDR
    }
}

/// The flags of an entry at `level` that maps a page with `attrs`.
fn page_flags(attrs: Attrs, level: u64) -> (flags: u64)
    requires
        attrs.pat < 8,
    ensures
        flags == spec::page_flags(attrs, level as nat),
{
    let pat = attrs.pat as u64;
    let writable: u64 = if attrs.writable {
        0x2
    } else {
        0
    };
    let size: u64 = if level == 1 {
        (pat & 4) << 5
    } else {
        0x80 | ((pat & 4) << 10)
    };
    let mark: u64 = if attrs.mark {
        0x800
    } else {
        0
    };
    let no_execute: u64 = if attrs.no_execute {
        0x8000_0000_0000_0000
    } else {
        0
    };
    0x65 | writable | ((pat & 3) << 3) | size | mark | no_execute
}

impl Format for Npt {
    type Attrs = Attrs;

    open spec fn interp(entry: u64, level: nat) -> Entry<Attrs> {
        spec::interp(entry, level)
    }

    /// hv's encoding of what the entry means (`spec::encoding`).
    open spec fn wf(entry: u64, level: nat) -> bool {
        entry == spec::encoding(spec::interp(entry, level), level)
    }

    open spec fn attrs_wf(attrs: Attrs) -> bool {
        attrs.pat < 8
    }

    fn decode(entry: u64, level: u64) -> (e: Entry<Attrs>) {
        if entry & 1 == 0 {
            Entry::Absent
        } else if level == 1 || ((level == 2 || level == 3) && entry & 0x80 != 0) {
            let high: u64 = if level == 1 {
                (entry >> 7) & 1
            } else {
                (entry >> 12) & 1
            };
            let attrs = Attrs {
                writable: entry & 0x2 != 0,
                no_execute: entry >> 63 != 0,
                pat: (((entry >> 3) & 3) | (high << 2)) as u8,
                mark: entry & 0x800 != 0,
            };
            Entry::Page { addr: entry & page_addr_mask(level), attrs }
        } else {
            Entry::Table { addr: entry & ADDR }
        }
    }

    fn encode(e: Entry<Attrs>, level: u64) -> (entry: u64) {
        let entry = match e {
            Entry::Absent => 0,
            Entry::Table { addr } => addr | TABLE,
            Entry::Page { addr, attrs } => addr | page_flags(attrs, level),
        };
        proof {
            proofs::lemma_encoding(e, level as nat);
        }
        entry
    }
}

/// The entry of hv's PAT that holds `memtype`.
fn pat_for(memtype: MemType) -> (pat: u8)
    ensures
        pat == spec::pat_of(memtype),
{
    match memtype {
        MemType::WriteBack => 0,
        MemType::WriteThrough => 1,
        MemType::Uncacheable => 3,
        MemType::WriteCombining => 4,
        MemType::WriteProtected => 5,
    }
}

/// NPT as a nested format: a page allows reads when it's present, writes when R/W is set, and
/// execution unless NX is set. Its PAT index selects the entry of hv's PAT (`hv::PAT`) that holds
/// its memory type, and the guest's PAT, which the VMCB holds, always combines with that type,
/// since NPT can't override it. Software's mark is bit 11.
impl Nested for Npt {
    open spec fn rights(attrs: Attrs) -> Rights {
        Rights { read: true, write: attrs.writable, execute: !attrs.no_execute }
    }

    open spec fn memtype(attrs: Attrs) -> Option<MemType> {
        MemType::of_code(spec::pat_code(attrs.pat))
    }

    open spec fn guest_pat(attrs: Attrs) -> bool {
        true
    }

    open spec fn mark(attrs: Attrs) -> bool {
        attrs.mark
    }

    open spec fn overrides_pat() -> bool {
        false
    }

    open spec fn page(rights: Rights, memtype: MemType, guest_pat: bool, mark: bool) -> Attrs {
        Attrs {
            writable: rights.write,
            no_execute: !rights.execute,
            pat: spec::pat_of(memtype),
            mark,
        }
    }

    proof fn lemma_page(rights: Rights, memtype: MemType, guest_pat: bool, mark: bool) {
        proofs::lemma_pat_of(memtype);
    }

    /// The guest's PAT always combines with the type, as `make_page`'s precondition
    /// (`guest_pat`) asks, so the entry has nothing to say about it.
    fn make_page(rights: Rights, memtype: MemType, _guest_pat: bool, mark: bool) -> (attrs: Attrs) {
        Attrs { writable: rights.write, no_execute: !rights.execute, pat: pat_for(memtype), mark }
    }

    fn rights_of(attrs: Attrs) -> (rights: Rights) {
        Rights { read: true, write: attrs.writable, execute: !attrs.no_execute }
    }

    /// The type that entry `pat` of hv's PAT holds (`pat_code`), or None for UC-, which MTRRs
    /// don't have. Past the PAT's eight entries, `pat_code` reads code 0, UC.
    fn memtype_of(attrs: Attrs) -> (m: Option<MemType>) {
        let shift: u64 = 8 * attrs.pat as u64;
        let code: u8 = if shift < 64 {
            ((PAT >> shift) & 0xff) as u8
        } else {
            0
        };
        proof {
            assert(code == ((PAT >> shift) & 0xff) as u8) by (bit_vector)
                requires
                    shift < 64 ==> code == ((0x0007_0501_0007_0406u64 >> shift) & 0xff) as u8,
                    shift >= 64 ==> code == 0,
                    PAT == 0x0007_0501_0007_0406u64,
            ;
            assert(code == spec::pat_code(attrs.pat));
        }
        MemType::from_code(code)
    }

    fn marked(attrs: Attrs) -> (mark: bool) {
        attrs.mark
    }
}

} // verus!
