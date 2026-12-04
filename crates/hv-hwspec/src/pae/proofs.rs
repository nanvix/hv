// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about PAE paging.

use vstd::prelude::*;

use super::*;

verus! {

/// Whether a present PDE or PTE sets a reserved bit, as `reserved(mode)(entry, level)`.
pub open spec fn reserved(mode: PaeMode) -> spec_fn(u64, nat) -> bool {
    |entry: u64, level: nat| pae_reserved_bit_set(mode, entry, level)
}

/// Whether the walk of `la` through the PDPTE registers `pdptes` reads the entry at `gpa`.
pub open spec fn walk_reads(
    mem: PhysMem,
    mode: PaeMode,
    pdptes: Seq<u64>,
    la: u64,
    gpa: u64,
) -> bool {
    let pdpte = pdptes[bits(la, 31, 30) as int];
    &&& bit(pdpte, 0)
    &&& !pdpte_reserved_bit_set(mode, pdpte)
    &&& crate::table::proofs::walk_from_reads(mem, reserved(mode), la, 2, pdpte & mask(51, 12), gpa)
}

/// The page directory that a PDPTE without reserved bits locates, and the table or page that a
/// PDE or PTE without reserved bits references, lie below 2^MAXPHYADDR.
pub proof fn lemma_pae_addresses_fit(mode: PaeMode, entry: u64)
    requires
        12 <= mode.maxphyaddr <= 52,
    ensures
        !pdpte_reserved_bit_set(mode, entry) ==> (entry & mask(51, 12)) >> mode.maxphyaddr == 0,
        !pae_reserved_bit_set(mode, entry, 1) ==> (entry & mask(51, 12)) >> mode.maxphyaddr == 0,
{
    let m = mode.maxphyaddr;
    let below = (u64::MAX >> 12u64) & (u64::MAX << 12u64);
    let high = (u64::MAX >> 0u64) & (u64::MAX << m);
    let high62 = (u64::MAX >> 1u64) & (u64::MAX << m);
    assert(mask(51, 12) == below && mask(63, m) == high && mask(62, m) == high62);
    assert(entry & (mask(2, 1) | mask(8, 5) | high) == 0 ==> entry & high == 0) by (bit_vector);
    assert((entry & high == 0 || entry & high62 == 0) ==> (entry & below) >> m == 0) by (bit_vector)
        requires
            below == (u64::MAX >> 12u64) & (u64::MAX << 12u64),
            high == (u64::MAX >> 0u64) & (u64::MAX << m),
            high62 == (u64::MAX >> 1u64) & (u64::MAX << m),
            12 <= m <= 52,
    ;
}

} // verus!
