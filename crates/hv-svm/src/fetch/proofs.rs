// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Why a port that reads through hv's write-back direct map may read a page under every nested type
//! that `readable_type` accepts, in hv-hwspec's model of memory types under nested paging
//! (`svm::memtype`, APM Vol. 2 §15.25.9).

use hv_hwspec::svm::memtype::{
    NestedMemType, cacheable, is_mtrr_type, is_pat_type, nested_memory_type,
};
use hv_paging::nested::MemType;
use hv_paging::npt::spec::nested_type;
use vstd::prelude::*;

use super::spec::readable_type;

verus! {

/// A guest's access through type `guest` of its PAT to a page whose nested leaf has a type `m` that
/// `readable_type` accepts, where the MTRRs give the memory a cacheable type `mtrr`, which hv's
/// write-back mappings take too (Table 7-11): through any of the guest's types but WC, it's of a
/// cacheable type or CD; through WC, it's WC+, but WC under an uncacheable leaf. hv-paging's
/// `lemma_host_type` gives `nested_type(m)` as the host type of a leaf that hv's NPT made for `m`.
/// Where the MTRRs make the memory UC or WC, hv's write-back mappings take that type as well, so
/// hv's read of it is uncacheable too. As hv-hwspec's model does, the lemma leaves CR0.CD out
/// (§7.4, §7.6.2).
pub proof fn lemma_readable_type(m: MemType, guest: NestedMemType, mtrr: NestedMemType)
    requires
        readable_type(Some(m)),
        is_pat_type(guest),
        is_mtrr_type(mtrr),
        cacheable(mtrr),
    ensures
        ({
            let t = nested_memory_type(guest, nested_type(m), mtrr);
            &&& !(guest is Wc) ==> cacheable(t) || t is Cd
            &&& guest is Wc && m is Uncacheable ==> t is Wc
            &&& guest is Wc && !(m is Uncacheable) ==> t is WcPlus
        }),
{
}

} // verus!
