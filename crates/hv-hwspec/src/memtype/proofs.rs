// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about memory types.

use vstd::prelude::*;

use super::*;

verus! {

/// With IPAT clear and an EPT memory type equal to the MTRR type of the page, a guest access gets
/// the memory type that the same access would get without EPT: the guest's PAT still applies, so
/// a WC framebuffer stays WC (docs/PLAN.md §4.3).
pub proof fn lemma_ept_matches_native_memory_type(
    m: Mtrrs,
    pa: u64,
    t: EptTranslation,
    pat: MemType,
)
    requires
        mtrr_memory_type(m, pa) is Some,
        mtrr_type(t.memory_type) == mtrr_memory_type(m, pa),
        !t.ignore_pat,
    ensures
        ept_memory_type(false, t, pat) == combine(mtrr_memory_type(m, pa)->0, pat),
{
}

} // verus!
