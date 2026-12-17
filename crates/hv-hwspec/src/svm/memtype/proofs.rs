// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about memory types under nested paging: the PAT's power-on types; that an access may be
//! cached only if the guest's, the host's, and the MTRRs' types all allow it, and is WB only if all
//! three are WB; and that a host type equal to the MTRRs' gives bare metal's types, but for WC+.

use vstd::prelude::*;

use super::*;

verus! {

/// The PAT's power-on value, 0007_0406_0007_0406h, selects WB, WT, UC-, and UC, twice (Table
/// 7-10).
pub proof fn lemma_reset_pat_types()
    ensures
        pat_index_type(0x0007_0406_0007_0406u64, 0) == Some(NestedMemType::Wb),
        pat_index_type(0x0007_0406_0007_0406u64, 1) == Some(NestedMemType::Wt),
        pat_index_type(0x0007_0406_0007_0406u64, 2) == Some(NestedMemType::UcMinus),
        pat_index_type(0x0007_0406_0007_0406u64, 3) == Some(NestedMemType::Uc),
        pat_index_type(0x0007_0406_0007_0406u64, 4) == Some(NestedMemType::Wb),
        pat_index_type(0x0007_0406_0007_0406u64, 5) == Some(NestedMemType::Wt),
        pat_index_type(0x0007_0406_0007_0406u64, 6) == Some(NestedMemType::UcMinus),
        pat_index_type(0x0007_0406_0007_0406u64, 7) == Some(NestedMemType::Uc),
{
    assert(pat_index_type(0x0007_0406_0007_0406u64, 0) == Some(NestedMemType::Wb))
        by (compute_only);
    assert(pat_index_type(0x0007_0406_0007_0406u64, 1) == Some(NestedMemType::Wt))
        by (compute_only);
    assert(pat_index_type(0x0007_0406_0007_0406u64, 2) == Some(NestedMemType::UcMinus))
        by (compute_only);
    assert(pat_index_type(0x0007_0406_0007_0406u64, 3) == Some(NestedMemType::Uc))
        by (compute_only);
    assert(pat_index_type(0x0007_0406_0007_0406u64, 4) == Some(NestedMemType::Wb))
        by (compute_only);
    assert(pat_index_type(0x0007_0406_0007_0406u64, 5) == Some(NestedMemType::Wt))
        by (compute_only);
    assert(pat_index_type(0x0007_0406_0007_0406u64, 6) == Some(NestedMemType::UcMinus))
        by (compute_only);
    assert(pat_index_type(0x0007_0406_0007_0406u64, 7) == Some(NestedMemType::Uc))
        by (compute_only);
}

/// An access may be cached only if the guest's, the host's, and the MTRRs' types all allow it: so
/// a host type that isn't cacheable, such as the UC that hv can give a nested leaf, keeps the
/// access out of the caches whatever the guest's PAT and the MTRRs say.
pub proof fn lemma_cacheable_needs_all(
    guest: NestedMemType,
    host: NestedMemType,
    mtrr: NestedMemType,
)
    ensures
        cacheable(nested_memory_type(guest, host, mtrr)) ==> cacheable(guest) && cacheable(host)
            && cacheable(mtrr),
{
}

/// An access is WB exactly when the guest's, the host's, and the MTRRs' types are all WB.
pub proof fn lemma_wb_needs_all(guest: NestedMemType, host: NestedMemType, mtrr: NestedMemType)
    ensures
        nested_memory_type(guest, host, mtrr) is Wb <==> guest is Wb && host is Wb && mtrr is Wb,
{
}

/// Under a host type equal to `mtrr`, the MTRRs' type of the address, a guest access gets bare
/// metal's type (Table 7-11), which is Table 15-20's combination of its PAT type `guest` with
/// `mtrr`, but for the guest's WC over WT, WP, or WB memory: that gets WC+, write combining that
/// also probes the caches, where bare metal gives WC, and both are uncacheable. So a guest's WB
/// gets `mtrr`, for every type that an MTRR can encode.
pub proof fn lemma_bare_metal(guest: NestedMemType, mtrr: NestedMemType)
    requires
        is_pat_type(guest),
        is_mtrr_type(mtrr),
    ensures
        guest is Wb ==> nested_memory_type(guest, mtrr, mtrr) == mtrr,
        if guest is Wc && cacheable(mtrr) {
            &&& nested_memory_type(guest, mtrr, mtrr) is WcPlus
            &&& combine_mtrr_type(guest, mtrr) is Wc
        } else {
            nested_memory_type(guest, mtrr, mtrr) == combine_mtrr_type(guest, mtrr)
        },
{
}

} // verus!
