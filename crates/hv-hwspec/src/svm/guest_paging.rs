// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A guest's own paging under nested paging (APM Vol. 2 §15.25.1, §15.25.2, §15.25.5, §15.25.7,
//! §15.25.8; §5.3, §5.4). A guest's page tables are in guest-physical memory, so before it reads a
//! guest table entry, the processor translates the entry's guest-physical address through the
//! nested tables, as a user write. Once the guest's walk gives a guest-physical address and the
//! guest's permissions allow the access, the processor translates that address through the nested
//! tables too, as an access of the guest's kind. The faults come in that order (§15.25.7): a nested
//! page fault for a guest table entry; a guest page fault for an entry that isn't present or sets a
//! reserved bit; a guest page fault for the guest's permissions; and a nested page fault for the
//! final guest-physical address.
//!
//! The model covers a guest with paging off, whose linear addresses are its guest-physical
//! addresses (§15.25.5), and a guest in long mode, with 4-level or 5-level paging. It leaves out
//! legacy 32-bit and PAE paging, whose PDPEs a nested-paging guest reads on demand (§15.25.11).
//! What a walk through the tables in memory writes, the accessed and dirty bits of the guest's
//! entries and of the nested entries, is `guest_walk_writes`: only in entries that the walk read,
//! the guest's through nested translations that permit a write. What walks that resume below cached
//! paging-structure entries write is `svm::tlb`'s. Of the guest's own controls that x64 paging's
//! walk leaves out (`paging`), it excludes CET's shadow-stack accesses and Upper Address Ignore
//! (`guest_paging_modeled`), and leaves out protection keys, which only add guest page faults
//! (§5.6.7): with CR4.PKE, `guest_access` over-approximates what the guest reaches.
//!
//! *Reading:* the address bits that are reserved in a guest's entries start at the processor's
//! PhysAddrSize (Fn8000_0008_EAX[7:0]), as in the host's (§5.4.1), and memory encryption doesn't
//! reduce that for a guest (§15.34.6), so the guest's MAXPHYADDR is that size. The APM also has a
//! "maximum guest physical address size", GuestPhysAddrSize, which "applies only to guests using
//! nested paging" (Fn8000_0008_EAX[23:16], Vol. 3 §E.4.7), but doesn't say what it does to a
//! guest's walk. AMD told KVM's developers that the field is for software's use, and that real
//! hardware always returns 0 (Linux commit b628cb523c65).
//!
//! The processor may refuse other addresses too, with a page fault in the guest that reports a
//! reserved bit. AMD's processors do so in the 12 GBytes that HyperTransport has, at the top of the
//! physical address space or, before family 17h, just below 1 TByte: the range is reserved "even
//! for GPAs", as AMD told KVM's developers, though the APM doesn't say so. `guest_may_access`
//! allows a fault in the guest for every access (permissive), since it reaches no memory.
//!
//! Where PhysAddrSize is more than 48, a guest can form guest-physical addresses beyond the reach
//! of a nested walk with 4 levels. By `svm::npt`'s reading, the access then faults with
//! #VMEXIT(NPF), or goes where the address's bits within the reach lead: `guest_access` gives the
//! second outcome, and `guest_may_access` allows both. Where `gpa_in_reach` holds, the access forms
//! no such address (`proofs::lemma_access_in_reach`): with paging off, for a linear address below
//! the reach, and otherwise with a MAXPHYADDR at most the reach, and gCR3's table base below
//! 2^MAXPHYADDR. So on such a processor, it holds for no guest that has paging on.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::addr::*;
#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::paging::*;
#[cfg(verus_only)]
use crate::svm::npt::*;
#[cfg(verus_only)]
use crate::svm::vmcb::Save;
#[cfg(verus_only)]
use crate::svm::vmrun::long_mode;
#[cfg(verus_only)]
use crate::table::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// Whether guest state `s`'s paging is within the model: off, with CR0.PG clear, or long mode; and
/// neither CR4.CET (bit 23), whose shadow-stack accesses have their own checks (§5.7.3), nor
/// EFER.UAIE (bit 20), with which some references skip the canonical check of bits 63:57 (§5.10).
pub open spec fn guest_paging_modeled(s: Save) -> bool {
    &&& !bit(s.cr0, 31) || long_mode(s)
    &&& !bit(s.cr4, 23)
    &&& !bit(s.efer, 20)
}

/// The paging mode of a guest in long mode with state-save area `s`, whose CR0, CR4, and EFER are
/// the guest's own copies (§15.25.2), on a processor whose PhysAddrSize is `width` and that
/// supports 1-GByte pages if `page_1g`: 5-level paging with CR4.LA57 (bit 12), NX with EFER.NXE
/// (bit 11), CR0.WP (bit 16), CR4.SMEP (bit 20), CR4.SMAP (bit 21), MAXPHYADDR `width`, the
/// model's reading, and AMD's reserved bits, with bit 8 of a PML5E or PML4E (§5.4.1, Figures 5-19
/// and 5-20).
pub open spec fn guest_mode(s: Save, width: u64, page_1g: bool) -> PagingMode {
    PagingMode {
        la57: bit(s.cr4, 12),
        nxe: bit(s.efer, 11),
        wp: bit(s.cr0, 16),
        smep: bit(s.cr4, 20),
        smap: bit(s.cr4, 21),
        maxphyaddr: width,
        page_1g,
        amd: true,
    }
}

/// The guest's paging for `guest_access`: `None` with paging off, and `guest_mode`'s otherwise.
pub open spec fn guest_paging(s: Save, width: u64, page_1g: bool) -> Option<PagingMode> {
    if bit(s.cr0, 31) {
        Some(guest_mode(s, width, page_1g))
    } else {
        None
    }
}

/// The guest's translation of `la` that continues in the guest table at guest-physical address
/// `table`, at `level`, with the rights `rights` of the entries above it, under the nested tables
/// that `ncr3` locates on a host with features `ncaps` (§15.25.5, §15.25.7). It's `Err(gpa)` if
/// the nested walk of the guest-physical address `gpa` of the entry that it reads doesn't permit a
/// write; otherwise it reads that entry at the system-physical address that the nested walk gives,
/// and continues as `paging::walk_from` does.
pub open spec fn guest_walk_from(
    mem: PhysMem,
    ncaps: NptCaps,
    ncr3: u64,
    mode: PagingMode,
    la: LinearAddr,
    level: nat,
    table: u64,
    rights: Rights,
) -> Result<WalkResult, u64>
    decreases level,
{
    let gpa = entry_addr(table, la, level);
    if level == 0 {
        Ok(WalkResult::NotPresent)
    } else {
        match npt_walk(mem, ncaps, ncr3, gpa) {
            NptResult::Translated(n) => if !n.perms.allows(AccessKind::Write) {
                Err(gpa)
            } else {
                let entry = mem(npt_phys_addr(n, gpa));
                let rights = rights.and(entry_rights(entry));
                if !bit(entry, 0) {
                    Ok(WalkResult::NotPresent)
                } else if reserved_bit_set(mode, entry, level) {
                    Ok(WalkResult::ReservedBit)
                } else if is_leaf(entry, level) {
                    Ok(WalkResult::Translated(leaf_translation(entry, level, rights)))
                } else {
                    guest_walk_from(
                        mem,
                        ncaps,
                        ncr3,
                        mode,
                        la,
                        (level - 1) as nat,
                        entry & mask(51, 12),
                        rights,
                    )
                }
            },
            _ => Err(gpa),
        }
    }
}

/// The outcome of a guest access under nested paging (§15.25.7).
pub enum GuestResult {
    /// The access reaches the system-physical address that the nested walk gives for this final
    /// guest-physical address.
    Reached(u64),
    /// A fault in the guest, from its own tables: a page fault for an entry that isn't present or
    /// sets a reserved bit, or for rights that don't permit the access, or a #GP or #SS for a
    /// non-canonical address.
    GuestFault,
    /// A #VMEXIT(NPF) for the nested walk of this guest-physical address: the final one if the flag
    /// is set, and a guest table entry's otherwise. `svm::npt::npf_exit_info1` gives EXITINFO1, and
    /// EXITINFO2 holds the address. The model doesn't say what they hold for an address beyond the
    /// nested walk's reach.
    NestedFault(u64, bool),
}

/// The outcome of access `a` to linear address `la` by a guest whose paging is `paging`, as
/// `guest_paging` gives it, with gCR3 `gcr3`, under the nested tables that `ncr3` locates on a host
/// with features `ncaps` (§15.25.5, §15.25.7). With paging off, the final guest-physical address
/// is `la`. Otherwise the guest's walk gives it, from gCR3's bits 51:12, after its own faults and
/// the guest's permission check (`paging::access_allowed`). Then the final guest-physical address
/// goes through a nested walk, as an access of `a`'s kind. Each nested walk ignores the bits of its
/// guest-physical address beyond its reach (`svm::npt::npt_walk`); `guest_may_access` has the
/// other outcome that the processor may give such an address.
pub open spec fn guest_access(
    mem: PhysMem,
    ncaps: NptCaps,
    ncr3: u64,
    paging: Option<PagingMode>,
    gcr3: u64,
    la: LinearAddr,
    a: Access,
) -> GuestResult {
    let gpa: Result<u64, GuestResult> = match paging {
        None => Ok(la),
        Some(m) => if !is_canonical(m, la) {
            Err(GuestResult::GuestFault)
        } else {
            match guest_walk_from(
                mem,
                ncaps,
                ncr3,
                m,
                la,
                levels(m),
                gcr3,
                Rights::unrestricted(),
            ) {
                Err(g) => Err(GuestResult::NestedFault(g, false)),
                Ok(WalkResult::Translated(t)) => if access_allowed(m, t, a) {
                    Ok(phys_addr(t, la))
                } else {
                    Err(GuestResult::GuestFault)
                },
                Ok(_) => Err(GuestResult::GuestFault),
            }
        },
    };
    match gpa {
        Err(r) => r,
        Ok(g) => if npt_faults(npt_walk(mem, ncaps, ncr3, g), a.kind) {
            GuestResult::NestedFault(g, true)
        } else {
            GuestResult::Reached(g)
        },
    }
}

/// Whether `r` may be the outcome of access `a` to linear address `la` by a guest, for
/// `guest_access`'s arguments (the module's readings): what `guest_access` gives; a fault in the
/// guest, as for an address that the processor refuses (permissive); or, unless `gpa_in_reach` says
/// that the access forms no guest-physical address beyond the nested walk's reach, a #VMEXIT(NPF),
/// whatever it reports (permissive).
pub open spec fn guest_may_access(
    mem: PhysMem,
    ncaps: NptCaps,
    ncr3: u64,
    paging: Option<PagingMode>,
    gcr3: u64,
    la: LinearAddr,
    a: Access,
    r: GuestResult,
) -> bool {
    ||| r == guest_access(mem, ncaps, ncr3, paging, gcr3, la, a)
    ||| r is GuestFault
    ||| r is NestedFault && !gpa_in_reach(ncaps, paging, gcr3, la)
}

/// Whether the guest's walk of `la` that continues in the guest table at guest-physical address
/// `table`, at `level`, reads the guest entry at system-physical address `addr` at level `at`
/// (§15.25.5, §15.25.7). It reads one entry per level, from `level` down, each at the address that
/// the nested walk of the entry's guest-physical address gives once that walk permits a write, and
/// stops at an entry that isn't present, sets a reserved bit, or maps a page.
pub open spec fn guest_walk_reads(
    mem: PhysMem,
    ncaps: NptCaps,
    ncr3: u64,
    mode: PagingMode,
    la: LinearAddr,
    level: nat,
    table: u64,
    addr: PhysAddr,
    at: nat,
) -> bool
    decreases level,
{
    let gpa = entry_addr(table, la, level);
    if level == 0 {
        false
    } else {
        match npt_walk(mem, ncaps, ncr3, gpa) {
            NptResult::Translated(n) => {
                let a = npt_phys_addr(n, gpa);
                let entry = mem(a);
                &&& n.perms.allows(AccessKind::Write)
                &&& (a == addr && at == level) || (bit(entry, 0) && !reserved_bit_set(
                    mode,
                    entry,
                    level,
                ) && !is_leaf(entry, level) && guest_walk_reads(
                    mem,
                    ncaps,
                    ncr3,
                    mode,
                    la,
                    (level - 1) as nat,
                    entry & mask(51, 12),
                    addr,
                    at,
                ))
            },
            _ => false,
        }
    }
}

/// Whether the walks of `la` by a guest in paging mode `mode` with gCR3 `gcr3` may change memory
/// `before` into `after` (§5.4.2, §15.25.5, §15.25.7). They change only the guest entries that a
/// walk reads, by setting their accessed and dirty bits as `npt_ad_update` allows of an entry in
/// the long-mode format, and the nested entries that nested walks read, which they may change as
/// `npt_walk_writes` says. The processor may walk at any time, speculatively too. It covers walks
/// through the tables in memory, from gCR3 and from N_CR3. Walks that resume below a cached
/// paging-structure entry are `svm::tlb`'s: a cached guest entry is a guest-linear mapping through
/// which the processor may set the accessed and dirty bits of the guest table that it locates
/// (`LinearCached`, `svm_may_access`).
pub open spec fn guest_walk_writes(
    before: PhysMem,
    after: PhysMem,
    ncaps: NptCaps,
    ncr3: u64,
    mode: PagingMode,
    gcr3: u64,
    la: LinearAddr,
) -> bool {
    forall|a: PhysAddr|
        #![trigger after(a)]
        after(a) != before(a) ==> {
            ||| exists|at: nat| #[trigger]
                guest_walk_reads(before, ncaps, ncr3, mode, la, levels(mode), gcr3, a, at)
                    && npt_ad_update(before(a), at, after(a))
            ||| exists|gpa: u64, at: nat| #[trigger]
                npt_walk_reads(before, ncaps, gpa, npt_levels(ncaps), ncr3, a, at) && npt_ad_update(
                    before(a),
                    at,
                    after(a),
                )
        }
}

/// A condition under which every guest-physical address that access to linear address `la` forms,
/// by a guest whose paging is `paging` with gCR3 `gcr3`, lies within the reach of the nested walk
/// on a host with features `ncaps` (`proofs::lemma_access_in_reach`): with paging off, `la` is
/// below the reach; otherwise the guest's MAXPHYADDR, of 30 to 52 bits, is at most the reach, and
/// gCR3's table base is below 2^MAXPHYADDR. It is sufficient, not necessary: a guest's tables may
/// keep its walks within the reach without it.
pub open spec fn gpa_in_reach(
    ncaps: NptCaps,
    paging: Option<PagingMode>,
    gcr3: u64,
    la: LinearAddr,
) -> bool {
    match paging {
        None => la >> npt_reach(ncaps) == 0,
        Some(m) => {
            &&& 30 <= m.maxphyaddr <= 52
            &&& m.maxphyaddr <= npt_reach(ncaps)
            &&& (gcr3 & mask(51, 12)) >> m.maxphyaddr == 0
        },
    }
}

} // verus!
