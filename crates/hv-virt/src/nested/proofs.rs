// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_hwspec::memtype::{MemType as HwMemType, mtrr_type};
use hv_paging::ept::{Attrs, Ept};

use super::*;

verus! {

/// The memory type that hv-paging's EPT format gives a page is the one that hv-hwspec decodes from
/// the entry's memory-type field (SDM Vol. 3C §31.3.7.2), so the format's types mean what the
/// processor does with them.
pub proof fn lemma_ept_memtype(attrs: Attrs)
    ensures
        <Ept as Nested>::memtype(attrs) == match mtrr_type(attrs.memtype as u64) {
            Some(HwMemType::Uc) => Some(MemType::Uncacheable),
            Some(HwMemType::Wc) => Some(MemType::WriteCombining),
            Some(HwMemType::Wt) => Some(MemType::WriteThrough),
            Some(HwMemType::Wp) => Some(MemType::WriteProtected),
            Some(HwMemType::Wb) => Some(MemType::WriteBack),
            _ => None,
        },
{
}

} // verus!
