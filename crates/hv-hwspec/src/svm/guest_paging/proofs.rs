// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about a guest's paging under nested paging: an access reaches memory only through a
//! nested translation that permits it, beyond the nested walk's reach too; the walk's reads and
//! writes of guest entries lie in pages that nested translations map writable; and, under the
//! model's reading of the guest's MAXPHYADDR, every guest-physical address that a guest's walk
//! forms stays below 2^MAXPHYADDR, so within a nested walk's reach when that is.

use vstd::prelude::*;

use super::*;

verus! {

/// A guest access reaches memory only through a nested translation of its final guest-physical
/// address `g` that permits it (§15.25.8), whether or not `g` is within the nested walk's reach.
pub proof fn lemma_reached_permitted(
    mem: PhysMem,
    ncaps: NptCaps,
    ncr3: u64,
    paging: Option<PagingMode>,
    gcr3: u64,
    la: LinearAddr,
    a: Access,
    g: u64,
)
    requires
        guest_may_access(mem, ncaps, ncr3, paging, gcr3, la, a, GuestResult::Reached(g)),
    ensures
        npt_walk(mem, ncaps, ncr3, g) matches NptResult::Translated(n) && n.perms.allows(a.kind),
{
}

/// Bits 51:`s` of a guest entry that sets none of bits 51:`w`, the guest's reserved address bits
/// with MAXPHYADDR `w`, form an address below 2^`w`.
proof fn lemma_entry_below(entry: u64, w: u64, s: u64)
    requires
        12 <= s <= w <= 52,
        w < 52 ==> entry & mask(51, w) == 0,
    ensures
        (entry & mask(51, s)) >> w == 0,
{
    let mw = mask(51, w);
    let ms = mask(51, s);
    assert(mw == (u64::MAX >> 12u64) & (u64::MAX << w));
    assert(ms == (u64::MAX >> 12u64) & (u64::MAX << s));
    assert((entry & ms) >> w == 0) by (bit_vector)
        requires
            12 <= s && s <= w && w <= 52,
            w < 52 ==> entry & mw == 0,
            mw == (u64::MAX >> 12u64) & (u64::MAX << w),
            ms == (u64::MAX >> 12u64) & (u64::MAX << s),
    ;
}

/// The guest-physical address of an entry of a guest table below 2^`w` is below 2^`w`.
proof fn lemma_entry_addr_below(table: u64, la: u64, level: nat, w: u64)
    requires
        12 <= w <= 52,
        (table & mask(51, 12)) >> w == 0,
    ensures
        entry_addr(table, la, level) >> w == 0,
{
    let t = table & mask(51, 12);
    let x = la >> level_shift(level);
    let i = table_index(la, level);
    assert(i == x & 0x1ff);
    assert((t | (i << 3u64)) >> w == 0) by (bit_vector)
        requires
            12 <= w,
            t >> w == 0,
            i == x & 0x1ff,
    ;
}

/// The guest-physical address that a translation to a page below 2^`w`, of at most 1 GByte, gives
/// `la` is below 2^`w`, for `w` of at least 30.
proof fn lemma_phys_below(t: Translation, la: u64, w: u64)
    requires
        30 <= w <= 52,
        t.page >> w == 0,
        12 <= t.size.shift() <= 30,
    ensures
        phys_addr(t, la) >> w == 0,
{
    let s = t.size.shift();
    let m = mask((s - 1) as u64, 0);
    let p = t.page;
    assert(m == (u64::MAX >> ((64 - s) as u64)) & (u64::MAX << 0u64));
    assert((p | (la & m)) >> w == 0) by (bit_vector)
        requires
            12 <= s && s <= 30 && 30 <= w && w <= 52,
            p >> w == 0,
            m == (u64::MAX >> ((64 - s) as u64)) & (u64::MAX << 0u64),
    ;
}

/// Under the model's reading, a guest walk that continues in a table below 2^`w`, `w` the guest's
/// MAXPHYADDR, forms only guest-physical addresses below 2^`w`: those of the entries that it reads,
/// and the pages that it translates to.
proof fn lemma_walk_below(
    mem: PhysMem,
    ncaps: NptCaps,
    ncr3: u64,
    mode: PagingMode,
    la: LinearAddr,
    level: nat,
    table: u64,
    rights: Rights,
)
    requires
        30 <= mode.maxphyaddr <= 52,
        level <= 5,
        (table & mask(51, 12)) >> mode.maxphyaddr == 0,
    ensures
        match guest_walk_from(mem, ncaps, ncr3, mode, la, level, table, rights) {
            Ok(WalkResult::Translated(t)) => t.page >> mode.maxphyaddr == 0 && 12 <= t.size.shift()
                <= 30,
            Err(g) => g >> mode.maxphyaddr == 0,
            _ => true,
        },
    decreases level,
{
    let w = mode.maxphyaddr;
    if level > 0 {
        let gpa = entry_addr(table, la, level);
        lemma_entry_addr_below(table, la, level, w);
        match npt_walk(mem, ncaps, ncr3, gpa) {
            NptResult::Translated(n) => {
                if n.perms.allows(AccessKind::Write) {
                    let entry = mem(npt_phys_addr(n, gpa));
                    let rights2 = rights.and(entry_rights(entry));
                    if bit(entry, 0) && !reserved_bit_set(mode, entry, level) {
                        if is_leaf(entry, level) {
                            lemma_entry_below(entry, w, PageSize::from_level(level).shift());
                        } else {
                            let next = entry & mask(51, 12);
                            let m = mask(51, 12);
                            lemma_entry_below(entry, w, 12);
                            assert(next & m == next) by (bit_vector)
                                requires
                                    next == entry & m,
                            ;
                            lemma_walk_below(
                                mem,
                                ncaps,
                                ncr3,
                                mode,
                                la,
                                (level - 1) as nat,
                                next,
                                rights2,
                            );
                        }
                    }
                }
            },
            _ => {},
        }
    }
}

/// Under the model's reading of the guest's MAXPHYADDR as the processor's PhysAddrSize, a guest in
/// long mode whose gCR3 holds an address below 2^MAXPHYADDR forms only guest-physical addresses
/// below it, for its table entries and for its final accesses: within a nested walk's reach, when
/// the size is.
pub proof fn lemma_access_below(
    mem: PhysMem,
    ncaps: NptCaps,
    ncr3: u64,
    m: PagingMode,
    gcr3: u64,
    la: LinearAddr,
    a: Access,
)
    requires
        30 <= m.maxphyaddr <= 52,
        (gcr3 & mask(51, 12)) >> m.maxphyaddr == 0,
    ensures
        match guest_access(mem, ncaps, ncr3, Some(m), gcr3, la, a) {
            GuestResult::Reached(g) => g >> m.maxphyaddr == 0,
            GuestResult::NestedFault(g, _) => g >> m.maxphyaddr == 0,
            GuestResult::GuestFault => true,
        },
{
    if is_canonical(m, la) {
        let walk = guest_walk_from(
            mem,
            ncaps,
            ncr3,
            m,
            la,
            levels(m),
            gcr3,
            Rights::unrestricted(),
        );
        lemma_walk_below(mem, ncaps, ncr3, m, la, levels(m), gcr3, Rights::unrestricted());
        match walk {
            Ok(WalkResult::Translated(t)) => {
                lemma_phys_below(t, la, m.maxphyaddr);
            },
            _ => {},
        }
    }
}

/// Every guest entry that a guest's walk reads lies in a page that a nested translation maps with
/// write permission (§15.25.5).
pub proof fn lemma_walk_reads_permitted(
    mem: PhysMem,
    ncaps: NptCaps,
    ncr3: u64,
    mode: PagingMode,
    la: LinearAddr,
    level: nat,
    table: u64,
    addr: PhysAddr,
    at: nat,
)
    requires
        guest_walk_reads(mem, ncaps, ncr3, mode, la, level, table, addr, at),
    ensures
        exists|gpa: u64, n: NptTranslation|
            #![trigger npt_phys_addr(n, gpa)]
            npt_walk(mem, ncaps, ncr3, gpa) == NptResult::Translated(n) && n.perms.write && addr
                == npt_phys_addr(n, gpa),
    decreases level,
{
    if level > 0 {
        let gpa = entry_addr(table, la, level);
        match npt_walk(mem, ncaps, ncr3, gpa) {
            NptResult::Translated(n) => {
                let a = npt_phys_addr(n, gpa);
                if !(a == addr && at == level) {
                    lemma_walk_reads_permitted(
                        mem,
                        ncaps,
                        ncr3,
                        mode,
                        la,
                        (level - 1) as nat,
                        mem(a) & mask(51, 12),
                        addr,
                        at,
                    );
                }
            },
            _ => {},
        }
    }
}

/// A guest's walks change memory only in guest entries that they read, which lie in pages that
/// nested translations map with write permission, and in nested entries that nested walks read
/// (§15.25.5, §15.25.7). So what a guest's own walks write stays within its nested-writable memory
/// and hv's nested tables, which hv presets so that walks never write them
/// (`svm::npt::proofs::lemma_npt_preset_unwritten`).
pub proof fn lemma_walk_writes_permitted(
    before: PhysMem,
    after: PhysMem,
    ncaps: NptCaps,
    ncr3: u64,
    mode: PagingMode,
    gcr3: u64,
    la: LinearAddr,
    a: PhysAddr,
)
    requires
        guest_walk_writes(before, after, ncaps, ncr3, mode, gcr3, la),
        after(a) != before(a),
    ensures
        (exists|gpa: u64, n: NptTranslation|
            #![trigger npt_phys_addr(n, gpa)]
            npt_walk(before, ncaps, ncr3, gpa) == NptResult::Translated(n) && n.perms.write && a
                == npt_phys_addr(n, gpa)) || (exists|gpa: u64, at: nat|
            #![trigger npt_walk_reads(before, ncaps, gpa, npt_levels(ncaps), ncr3, a, at)]
            npt_walk_reads(before, ncaps, gpa, npt_levels(ncaps), ncr3, a, at)),
{
    if exists|at: nat|
        #![trigger guest_walk_reads(before, ncaps, ncr3, mode, la, levels(mode), gcr3, a, at)]
        guest_walk_reads(before, ncaps, ncr3, mode, la, levels(mode), gcr3, a, at) {
        let at = choose|at: nat|
            #![trigger guest_walk_reads(before, ncaps, ncr3, mode, la, levels(mode), gcr3, a, at)]
            guest_walk_reads(before, ncaps, ncr3, mode, la, levels(mode), gcr3, a, at);
        lemma_walk_reads_permitted(before, ncaps, ncr3, mode, la, levels(mode), gcr3, a, at);
    }
}

/// Within `gpa_in_reach`'s domain, the guest-physical address that a guest access ends with, at a
/// nested page fault or at its final access, lies within the nested walk's reach, and
/// `guest_access` alone gives the access's outcome.
pub proof fn lemma_access_in_reach(
    mem: PhysMem,
    ncaps: NptCaps,
    ncr3: u64,
    paging: Option<PagingMode>,
    gcr3: u64,
    la: LinearAddr,
    a: Access,
)
    requires
        gpa_in_reach(ncaps, paging, gcr3, la),
    ensures
        match guest_access(mem, ncaps, ncr3, paging, gcr3, la, a) {
            GuestResult::Reached(g) => g >> npt_reach(ncaps) == 0,
            GuestResult::NestedFault(g, _) => g >> npt_reach(ncaps) == 0,
            GuestResult::GuestFault => true,
        },
        forall|r: GuestResult| #[trigger]
            guest_may_access(mem, ncaps, ncr3, paging, gcr3, la, a, r) ==> r == guest_access(
                mem,
                ncaps,
                ncr3,
                paging,
                gcr3,
                la,
                a,
            ),
{
    assert(npt_reach(ncaps) == 48 || npt_reach(ncaps) == 57);
    match paging {
        None => {},
        Some(m) => {
            lemma_access_below(mem, ncaps, ncr3, m, gcr3, la, a);
            let s = m.maxphyaddr;
            let r = npt_reach(ncaps);
            assert(0u64 >> s == 0u64) by (bit_vector);
            assert(0u64 >> r == 0u64) by (bit_vector);
            match guest_access(mem, ncaps, ncr3, paging, gcr3, la, a) {
                GuestResult::Reached(g) => crate::iotlb::proofs::lemma_shift_more(g, 0, s, r),
                GuestResult::NestedFault(g, _) => crate::iotlb::proofs::lemma_shift_more(
                    g,
                    0,
                    s,
                    r,
                ),
                GuestResult::GuestFault => {},
            }
        },
    }
}

} // verus!
