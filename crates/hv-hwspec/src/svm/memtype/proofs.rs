// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about memory types under nested paging: the PAT's power-on types; that an access may be
//! cached only if the guest's, the host's, and the MTRRs' types all allow it, and is WB only if all
//! three are WB; that a host type equal to the MTRRs' gives bare metal's types, but for WC+; and
//! that under a WB host type, the guest's uncacheable accesses to cacheable memory probe the caches.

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

/// A guest access under a WB host type, the type of every leaf that hv's NPT makes for a child's
/// RAM, to memory that the MTRRs make cacheable: through the guest's UC or UC-, it's CD (Table
/// 15-20), and through its WC, WC+ (Table 15-19), both uncacheable types that probe the caches
/// (§7.4, §15.25.9); through its WT, WP, or WB, it's of a cacheable type, or CD where the guest's
/// type conflicts with the MTRRs' as it would on bare metal. So no type of the guest's PAT gives an
/// access that neither the caches' coherency nor a probe of the caches covers. Where the MTRRs make
/// the memory UC or WC, no access to it is cacheable (`lemma_cacheable_needs_all`).
pub proof fn lemma_wb_host_probes(guest: NestedMemType, mtrr: NestedMemType)
    requires
        is_pat_type(guest),
        is_mtrr_type(mtrr),
        cacheable(mtrr),
    ensures
        ({
            let t = nested_memory_type(guest, NestedMemType::Wb, mtrr);
            &&& guest is Uc || guest is UcMinus ==> t is Cd
            &&& guest is Wc ==> t is WcPlus
            &&& cacheable(guest) ==> cacheable(t) || t is Cd
        }),
{
}

} // verus!
