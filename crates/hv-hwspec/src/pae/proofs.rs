// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about PAE paging.

use vstd::prelude::*;

use super::*;

verus! {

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
