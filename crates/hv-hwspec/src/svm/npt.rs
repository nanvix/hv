// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Nested paging's translation of guest-physical addresses (APM Vol. 2 §15.25): the nested walk
//! through the tables that N_CR3 locates, in the host's long-mode paging format (§5.3, §5.4); the
//! accessed and dirty bits that it sets; and the nested page faults that exit with #VMEXIT(NPF)
//! (§15.25.7).
//!
//! The model covers nested paging as `svm::vmrun::vmcb_modeled` enables it: the guest-mode execute
//! trap, supervisor shadow-stack checks, read-only guest page tables, paging-write, verify
//! paging-write, and SEV are off, so that every nested access is a user access. The host runs with
//! CR4.PKE = 0, so that bits 62:52 of an entry are available to software, and without memory
//! encryption, so that no address bit is an encryption bit.
//!
//! *Reading:* a walk with 4 levels translates bits 47:0 of a guest-physical address, and one with 5
//! levels bits 56:0. Where the processor has more than 48 physical address bits, a guest can form
//! addresses beyond the first's reach, and the APM doesn't say what the walk does with them. The
//! model reads it so: the access faults with #VMEXIT(NPF), or the walk ignores the bits beyond its
//! reach, as `npt_walk` does. Linux's KVM says that "hardware processes bits 51:48 only when
//! walking the fifth level page table", which fits both, and speaks against a walk that uses them
//! otherwise. Either way, such an address reaches nothing that its bits within the reach don't
//! (`proofs::lemma_npt_walk_within`).

use crate::addr::*;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::table::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The host's features that nested walks depend on.
pub struct NptCaps {
    /// Fn8000_0001_EDX[Page1GB] (bit 26): a PDPE may map a 1-GByte page (§5.3.5).
    pub page_1g: bool,
    /// The maximum supported physical address size in bits, as `svm::caps::SvmCaps` has it: bits
    /// 51:phys_width of a present entry are reserved (§5.4.1).
    pub phys_width: u64,
    /// The host's EFER.NXE: bit 63 of an entry is NX rather than reserved (§5.4.1).
    pub nxe: bool,
    /// The host's CR4.LA57: nested walks have 5 levels rather than 4, since they use the host's
    /// paging mode at its last VMRUN (§15.25.3).
    pub la57: bool,
}

/// The number of levels of a nested walk: a PML5 table at the top with 5-level paging, and a PML4
/// table otherwise.
pub open spec fn npt_levels(caps: NptCaps) -> nat {
    if caps.la57 {
        5
    } else {
        4
    }
}

/// The guest-physical address bits that a nested walk translates: those below 48 with 4 levels,
/// and below 57 with 5.
pub open spec fn npt_reach(caps: NptCaps) -> u64 {
    (level_shift(npt_levels(caps)) + 9) as u64
}

/// The guest-physical address that a nested walk translates for `gpa`: its bits within the walk's
/// reach.
pub open spec fn npt_within(caps: NptCaps, gpa: GuestPhysAddr) -> GuestPhysAddr {
    gpa & mask((npt_reach(caps) - 1) as u64, 0)
}

/// Whether an entry is present: P, bit 0, is set (§5.4.1).
pub open spec fn npt_present(entry: u64) -> bool {
    bit(entry, 0)
}

/// Whether a present entry at `level` maps a page: a PTE, or a PDE or PDPE with PS, bit 7, set
/// (§5.4.1).
pub open spec fn npt_is_leaf(entry: u64, level: nat) -> bool {
    level == 1 || ((level == 2 || level == 3) && bit(entry, 7))
}

/// Whether a present entry at `level` sets a reserved bit, so that the walk faults with RSV
/// (§5.4.1, Figures 5-19 to 5-34): any of bits 51:phys_width; NX, bit 63, without EFER.NXE; bits
/// 8:7 of a PML5E or PML4E; PS in a PDPE without 1-GByte pages, or bits 29:13 of a PDPE that maps
/// a 1-GByte page; and bits 20:13 of a PDE that maps a 2-MByte page.
pub open spec fn npt_reserved(caps: NptCaps, entry: u64, level: nat) -> bool {
    ||| caps.phys_width < 52 && entry & mask(51, caps.phys_width) != 0
    ||| !caps.nxe && bit(entry, 63)
    ||| level >= 4 && entry & mask(8, 7) != 0
    ||| level == 3 && bit(entry, 7) && (!caps.page_1g || entry & mask(29, 13) != 0)
    ||| level == 2 && bit(entry, 7) && entry & mask(20, 13) != 0
}

/// The accesses that one entry permits, all nested accesses being user accesses (§15.25.5,
/// §15.25.8): any access needs U/S, bit 2; a write also needs R/W, bit 1; and with EFER.NXE, an
/// instruction fetch also needs NX, bit 63, clear. The host's CR0.WP doesn't matter.
pub open spec fn npt_entry_perms(caps: NptCaps, entry: u64) -> Perms {
    let user = bit(entry, 2);
    Perms {
        read: user,
        write: user && bit(entry, 1),
        execute: user && !(caps.nxe && bit(entry, 63)),
    }
}

/// A nested translation of a guest-physical page.
pub struct NptTranslation {
    /// The system-physical address of the page.
    pub page: PhysAddr,
    pub size: PageSize,
    /// The accesses that every entry used permits.
    pub perms: Perms,
    /// The host PAT entry that selects the page's nested memory type: 4 * PAT + 2 * PCD + PWT,
    /// where PAT is bit 7 of a PTE, and bit 12 of an entry that maps a larger page (§5.4.1,
    /// §7.8.2).
    pub pat_index: u64,
}

/// The outcome of a nested walk.
pub enum NptResult {
    Translated(NptTranslation),
    /// An entry isn't present: a nested page fault with P clear.
    NotPresent,
    /// A present entry sets a reserved bit: a nested page fault with RSV set.
    Reserved,
}

/// The translation that a leaf entry at `level` produces, where `perms` are the permissions of
/// the entries used.
pub open spec fn npt_leaf_translation(entry: u64, level: nat, perms: Perms) -> NptTranslation {
    let size = PageSize::from_level(level);
    let pat_bit: u64 = if level == 1 {
        7
    } else {
        12
    };
    NptTranslation {
        page: entry & mask(51, size.shift()),
        size,
        perms,
        pat_index: bits(entry, 4, 3) | (bits(entry, pat_bit, pat_bit) << 2),
    }
}

/// The nested translation of `gpa` that continues in the table at `table`, at `level`, with the
/// permissions `perms` of the entries above it (§5.3, §15.25.5).
pub open spec fn npt_walk_from(
    mem: PhysMem,
    caps: NptCaps,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
) -> NptResult
    decreases level,
{
    let entry = mem(entry_addr(table, gpa, level));
    let perms = perms.and(npt_entry_perms(caps, entry));
    if level == 0 || !npt_present(entry) {
        NptResult::NotPresent
    } else if npt_reserved(caps, entry, level) {
        NptResult::Reserved
    } else if npt_is_leaf(entry, level) {
        NptResult::Translated(npt_leaf_translation(entry, level, perms))
    } else {
        npt_walk_from(mem, caps, gpa, (level - 1) as nat, entry & mask(51, 12), perms)
    }
}

/// The nested translation of `gpa` through the tables that N_CR3 `ncr3` locates: bits 51:12 of
/// `ncr3` address the top table (§15.25.4). For an address beyond the walk's reach, it's that of
/// `npt_within`, the outcome of a processor that ignores the other bits, where another may fault
/// (the module's reading).
pub open spec fn npt_walk(mem: PhysMem, caps: NptCaps, ncr3: u64, gpa: GuestPhysAddr) -> NptResult {
    npt_walk_from(mem, caps, gpa, npt_levels(caps), ncr3, Perms::all())
}

/// The system-physical address that `gpa` translates to.
pub open spec fn npt_phys_addr(t: NptTranslation, gpa: GuestPhysAddr) -> PhysAddr {
    t.page | t.size.offset(gpa)
}

/// The kind of the nested access that a guest access of `kind` makes: for its final guest-physical
/// address, `kind` itself; for a guest page-table entry, which the processor reads and whose
/// accessed and dirty bits it sets, a write, even for an instruction fetch (§15.25.5, §15.25.7).
pub open spec fn nested_kind(kind: AccessKind, final_gpa: bool) -> AccessKind {
    if final_gpa {
        kind
    } else {
        AccessKind::Write
    }
}

/// Whether a nested access of `kind` faults with #VMEXIT(NPF), where `r` is the outcome of its
/// walk: an entry isn't present or sets a reserved bit, or the entries don't permit the access
/// (§15.25.7, §15.25.8).
pub open spec fn npt_faults(r: NptResult, kind: AccessKind) -> bool {
    match r {
        NptResult::Translated(t) => !t.perms.allows(kind),
        _ => true,
    }
}

/// The bits of #VMEXIT(NPF)'s EXITINFO1 that the model describes: P, RW, US, RSV, and ID (bits
/// 4:0), and bits 32 and 33 (§15.25.7). It leaves out the others, such as SS (bit 6), which a
/// shadow-stack access sets, and those that report the features that it keeps off.
pub open spec fn npf_info1_modeled() -> u64 {
    mask(4, 0) | mask(33, 32)
}

/// The bits within `npf_info1_modeled` of EXITINFO1 of the #VMEXIT(NPF) of a guest access of
/// `kind`, for its final guest-physical address if `final_gpa` and for a guest page-table entry
/// otherwise, whose nested walk faults with outcome `r` (§15.25.7): P (bit 0) unless an entry
/// isn't present; RW (1) for a nested write; US (2), since every nested access is a user access;
/// RSV (3) for a reserved bit; ID (4) for an instruction fetch of the final guest-physical address;
/// and bit 32 for the final guest-physical address, or bit 33 for a guest page-table entry.
/// EXITINFO2 holds the faulting guest-physical address.
pub open spec fn npf_exit_info1(r: NptResult, kind: AccessKind, final_gpa: bool) -> u64 {
    let nested = nested_kind(kind, final_gpa);
    let p: u64 = if r is NotPresent {
        0
    } else {
        1
    };
    let rw: u64 = if nested is Write {
        2
    } else {
        0
    };
    let rsv: u64 = if r is Reserved {
        8
    } else {
        0
    };
    let id: u64 = if nested is Execute {
        0x10
    } else {
        0
    };
    let walk: u64 = if final_gpa {
        1u64 << 32
    } else {
        1u64 << 33
    };
    p | rw | 4 | rsv | id | walk
}

/// Whether the nested walk of `gpa` that continues in the table at `table`, at `level`, reads the
/// entry at `addr` at level `at` (§15.25.5): it reads one entry per level, from `level` down, and
/// stops at an entry that isn't present, sets a reserved bit, or maps a page.
pub open spec fn npt_walk_reads(
    mem: PhysMem,
    caps: NptCaps,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    addr: PhysAddr,
    at: nat,
) -> bool
    decreases level,
{
    let a = entry_addr(table, gpa, level);
    let entry = mem(a);
    level > 0 && ((a == addr && at == level) || (npt_present(entry) && !npt_reserved(
        caps,
        entry,
        level,
    ) && !npt_is_leaf(entry, level) && npt_walk_reads(
        mem,
        caps,
        gpa,
        (level - 1) as nat,
        entry & mask(51, 12),
        addr,
        at,
    )))
}

/// Whether the processor may change the nested page-table entry `before`, which a nested walk
/// read at `level`, into `after` (§5.4.1, §5.4.2, §15.25.5): only if it's present, and then only
/// by setting the accessed bit (5), and in an entry that maps a page, the dirty bit (6). It never
/// clears them. A nested walk for a guest page-table entry sets both in the leaf.
pub open spec fn npt_ad_update(before: u64, level: nat, after: u64) -> bool {
    let set: u64 = if npt_is_leaf(before, level) {
        0x60
    } else {
        0x20
    };
    &&& npt_present(before) || after == before
    &&& after & !set == before & !set
    &&& before & set & !after == 0
}

/// Whether nested walks of `gpa` through the tables that `ncr3` locates may change memory `before`
/// into `after`: only in the entries that the walk reads, as `npt_ad_update` allows. The processor
/// may walk at any time, speculatively too (§5.4.2).
pub open spec fn npt_walk_writes(
    before: PhysMem,
    after: PhysMem,
    caps: NptCaps,
    ncr3: u64,
    gpa: GuestPhysAddr,
) -> bool {
    forall|a: PhysAddr|
        #![trigger after(a)]
        after(a) != before(a) ==> exists|at: nat| #[trigger]
            npt_walk_reads(before, caps, gpa, npt_levels(caps), ncr3, a, at) && npt_ad_update(
                before(a),
                at,
                after(a),
            )
}

} // verus!
