// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about 32-bit paging.

use vstd::prelude::*;

use super::*;

verus! {

/// Whether the walk of `la` through the paging structures that `cr3` locates reads an entry in
/// the 8-byte word at `gpa`.
pub open spec fn walk_reads(mem: PhysMem, mode: Paging32Mode, cr3: u64, la: u64, gpa: u64) -> bool {
    let pde = entry32(mem, pde_addr(cr3, la));
    ||| gpa == pde_addr(cr3, la) & !7u64
    ||| bit(pde, 0) && !(mode.pse && bit(pde, 7)) && gpa == pte_addr(pde, la) & !7u64
}

/// A 4-byte entry has no bits above bit 31, so in particular no execute-disable flag.
pub proof fn lemma_entry32_width(mem: PhysMem, addr: PhysAddr)
    ensures
        entry32(mem, addr) >> 32 == 0,
        !bit(entry32(mem, addr), 63),
{
    let w = mem(addr & !7u64);
    let e = entry32(mem, addr);
    assert((w >> 32u64) >> 32u64 == 0) by (bit_vector);
    assert((w & 0xffff_ffffu64) >> 32u64 == 0) by (bit_vector);
    assert(e >> 32u64 == 0 ==> e & (1u64 << 63u64) == 0) by (bit_vector);
}

/// The 4-MByte page that a PDE without reserved bits maps is 4-MByte aligned and lies below
/// 2^M.
pub proof fn lemma_translation_4m(mode: Paging32Mode, pde: u64)
    requires
        pde >> 32 == 0,
        !pde_4m_reserved(mode, pde),
    ensures
        translation_4m(pde).page & mask(21, 0) == 0,
        translation_4m(pde).page >> pse_width(mode) == 0,
{
    let m = pse_width(mode);
    let lo = (m - 19) as u64;
    let page = translation_4m(pde).page;
    assert(mask(21, lo) == (u64::MAX >> 42u64) & (u64::MAX << lo));
    assert(mask(21, 0) == (u64::MAX >> 42u64) & (u64::MAX << 0u64));
    assert(mask(31, 22) == (u64::MAX >> 32u64) & (u64::MAX << 22u64));
    assert(mask(20, 13) == (u64::MAX >> 43u64) & (u64::MAX << 13u64));
    assert(page & ((u64::MAX >> 42u64) & (u64::MAX << 0u64)) == 0 && page >> m == 0) by (bit_vector)
        requires
            page == (pde & ((u64::MAX >> 32u64) & (u64::MAX << 22u64))) | ((pde & ((u64::MAX
                >> 43u64) & (u64::MAX << 13u64))) << 19u64),
            pde >> 32u64 == 0,
            pde & ((u64::MAX >> 42u64) & (u64::MAX << lo)) == 0,
            lo == m - 19,
            32 <= m <= 40,
    ;
}

} // verus!
