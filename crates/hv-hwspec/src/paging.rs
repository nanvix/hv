// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! 4-level and 5-level paging (SDM Vol. 3A §5.5–§5.8).
//!
//! The model is ordinary paging; HLAT paging, shadow-stack accesses, and linear-address
//! pre-processing (§4) are not modeled. `pkeys` models protection keys. On AMD's and Hygon's
//! processors, whose long mode also reserves bit 8 of a PML5E and of a PML4E (APM Vol. 2
//! §5.4.1), `PagingMode::amd` adds that bit to the reserved ones.

use crate::addr::*;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::table::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The paging-mode controls and features that 4-level and 5-level paging depend on.
pub struct PagingMode {
    /// CR4.LA57: 5-level paging rather than 4-level paging.
    pub la57: bool,
    /// IA32_EFER.NXE: bit 63 of an entry is the execute-disable flag (XD) rather than reserved.
    pub nxe: bool,
    /// CR0.WP: supervisor-mode writes honor the R/W flags.
    pub wp: bool,
    /// CR4.SMEP.
    pub smep: bool,
    /// CR4.SMAP.
    pub smap: bool,
    /// MAXPHYADDR, or with EPT the width that CPUID.80000008H:EAX\[7:0\] reports: bits
    /// 51:MAXPHYADDR of a present entry are reserved (§5.1.4, §5.5.4).
    pub maxphyaddr: u64,
    /// Whether 1-GByte pages are supported (CPUID.80000001H:EDX.Page1GB\[bit 26\]).
    pub page_1g: bool,
    /// The processor is AMD's or Hygon's: bit 8 of a PML5E and of a PML4E is reserved, as their
    /// long mode reserves it (APM Vol. 2 §5.4.1, Figures 5-19 and 5-20), where Intel's processors
    /// ignore it (Tables 5-14 and 5-15).
    pub amd: bool,
}

/// The access rights that the entries used by a translation determine (§5.6.1).
pub struct Rights {
    /// R/W is 1 in every entry.
    pub writable: bool,
    /// U/S is 1 in every entry: the address is a user-mode address.
    pub user: bool,
    /// XD is 1 in some entry.
    pub execute_disable: bool,
}

impl Rights {
    /// The rights before any entry is used.
    pub open spec fn unrestricted() -> Rights {
        Rights { writable: true, user: true, execute_disable: false }
    }

    /// The rights after also using `other`.
    pub open spec fn and(self, other: Rights) -> Rights {
        Rights {
            writable: self.writable && other.writable,
            user: self.user && other.user,
            execute_disable: self.execute_disable || other.execute_disable,
        }
    }
}

/// A translation: the information that a TLB entry caches for a page (§5.10.2.2).
pub struct Translation {
    /// The physical address of the page.
    pub page: PhysAddr,
    pub size: PageSize,
    pub rights: Rights,
    /// The PAT entry that selects the page's memory type: 4 * PAT + 2 * PCD + PWT (§5.9.2).
    pub pat_index: u64,
    /// The G flag (§5.10.2.4).
    pub global: bool,
    /// The protection key: bits 62:59 of the entry that maps the page (§5.6.2). It matters only
    /// with 4-level and 5-level paging, and with CR4.PKE = 1 or CR4.PKS = 1 (`pkeys`).
    pub pkey: u64,
}

/// The outcome of translating a linear address.
pub enum WalkResult {
    Translated(Translation),
    /// An entry has P = 0: a page fault (§5.7).
    NotPresent,
    /// A present entry sets a reserved bit: a page fault with RSVD = 1 (§5.7).
    ReservedBit,
    /// The address is not canonical: a general-protection or stack fault, not a page fault.
    NonCanonical,
}

/// An access through a linear address (§5.6.1).
pub struct Access {
    pub kind: AccessKind,
    /// CPL = 3.
    pub cpl3: bool,
    /// An implicit supervisor-mode data access, such as to the GDT or the IDT, at any CPL.
    pub implicit: bool,
    /// EFLAGS.AC.
    pub ac: bool,
}

impl Access {
    /// A supervisor-mode access; the others are user-mode accesses.
    pub open spec fn supervisor(self) -> bool {
        !self.cpl3 || self.implicit
    }
}

/// The number of levels: a PML5 table at the top with 5-level paging, a PML4 table otherwise.
pub open spec fn levels(mode: PagingMode) -> nat {
    if mode.la57 {
        5
    } else {
        4
    }
}

/// Whether `la` is canonical: bits 63:47, or 63:56 with 5-level paging, are all equal.
pub open spec fn is_canonical(mode: PagingMode, la: LinearAddr) -> bool {
    let top: u64 = if mode.la57 {
        56
    } else {
        47
    };
    la >> top == 0 || la >> top == u64::MAX >> top
}

/// Whether a present entry at `level` maps a page: a PTE, or a PDE or PDPTE with PS = 1.
pub open spec fn is_leaf(entry: u64, level: nat) -> bool {
    level == 1 || ((level == 2 || level == 3) && bit(entry, 7))
}

/// Whether a present entry at `level` sets a reserved bit (§5.5.4): on AMD's processors, bit 8 of
/// a PML5E or PML4E too (`PagingMode::amd`).
pub open spec fn reserved_bit_set(mode: PagingMode, entry: u64, level: nat) -> bool {
    ||| mode.maxphyaddr < 52 && entry & mask(51, mode.maxphyaddr) != 0
    ||| !mode.nxe && bit(entry, 63)
    ||| level >= 4 && bit(entry, 7)
    ||| mode.amd && level >= 4 && bit(entry, 8)
    ||| level == 3 && bit(entry, 7) && (!mode.page_1g || entry & mask(29, 13) != 0)
    ||| level == 2 && bit(entry, 7) && entry & mask(20, 13) != 0
}

/// The access rights of one entry: R/W, U/S, and XD.
pub open spec fn entry_rights(entry: u64) -> Rights {
    Rights { writable: bit(entry, 1), user: bit(entry, 2), execute_disable: bit(entry, 63) }
}

/// The translation that a leaf entry at `level` produces (Tables 5-16, 5-18, and 5-20).
pub open spec fn leaf_translation(entry: u64, level: nat, rights: Rights) -> Translation {
    let size = PageSize::from_level(level);
    let pat_bit: u64 = if level == 1 {
        7
    } else {
        12
    };
    Translation {
        page: entry & mask(51, size.shift()),
        size,
        rights,
        pat_index: bits(entry, 4, 3) | (bits(entry, pat_bit, pat_bit) << 2),
        global: bit(entry, 8),
        pkey: bits(entry, 62, 59),
    }
}

/// The translation of `la` that continues in the table at `table`, at `level`, with the rights
/// of the entries above it (§5.5.4). The processor checks that `la` is canonical before it
/// translates it at all, from its caches or from memory, so callers that resume a walk check that
/// first, as `walk` does.
pub open spec fn walk_from(
    mem: PhysMem,
    mode: PagingMode,
    la: LinearAddr,
    level: nat,
    table: PhysAddr,
    rights: Rights,
) -> WalkResult
    recommends
        is_canonical(mode, la),
    decreases level,
{
    let entry = mem(entry_addr(table, la, level));
    let rights = rights.and(entry_rights(entry));
    if level == 0 || !bit(entry, 0) {
        WalkResult::NotPresent
    } else if reserved_bit_set(mode, entry, level) {
        WalkResult::ReservedBit
    } else if is_leaf(entry, level) {
        WalkResult::Translated(leaf_translation(entry, level, rights))
    } else {
        walk_from(mem, mode, la, (level - 1) as nat, entry & mask(51, 12), rights)
    }
}

/// The translation of `la` through the paging structures that CR3 locates: bits 51:12 of `cr3`
/// address the top table (§5.5.2).
pub open spec fn walk(mem: PhysMem, mode: PagingMode, cr3: u64, la: LinearAddr) -> WalkResult {
    if !is_canonical(mode, la) {
        WalkResult::NonCanonical
    } else {
        walk_from(mem, mode, la, levels(mode), cr3, Rights::unrestricted())
    }
}

/// The physical address that `la` translates to.
pub open spec fn phys_addr(t: Translation, la: LinearAddr) -> PhysAddr {
    t.page | t.size.offset(la)
}

/// Whether the access rights of translation `t` permit access `a` (§5.6.1).
pub open spec fn access_allowed(mode: PagingMode, t: Translation, a: Access) -> bool {
    let r = t.rights;
    let smap_allows = !mode.smap || (a.ac && !a.implicit);
    let xd_allows = !mode.nxe || !r.execute_disable;
    match a.kind {
        AccessKind::Read => if a.supervisor() {
            !r.user || smap_allows
        } else {
            r.user
        },
        AccessKind::Write => if a.supervisor() {
            (!r.user || smap_allows) && (!mode.wp || r.writable)
        } else {
            r.user && r.writable
        },
        AccessKind::Execute => if a.supervisor() {
            (!r.user || !mode.smep) && xd_allows
        } else {
            r.user && xd_allows
        },
    }
}

/// The accessed (bit 5) and dirty (bit 6) flags (§5.8).
pub spec const ACCESSED_DIRTY: u64 = 0x60;

/// Whether `after` differs from `before` only by accessed and dirty flags that were set. Paging
/// writes to paging-structure entries satisfy this: it writes them only to set these flags, and
/// it never clears them (§5.8).
pub open spec fn sets_accessed_dirty_only(before: PhysMem, after: PhysMem) -> bool {
    forall|a: PhysAddr|
        #![trigger after(a)]
        after(a) & !ACCESSED_DIRTY == before(a) & !ACCESSED_DIRTY && before(a) & ACCESSED_DIRTY
            & !after(a) == 0
}

} // verus!
