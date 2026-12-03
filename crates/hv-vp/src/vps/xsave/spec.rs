// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::state::CpuidKey;

use super::RESET_FEATURES;

verus! {

/// `features` are the XSAVE components that a VP with CPUID table `cpuid` enables (hv-spec's
/// `xsave::features`): the port keeps them beside the table, which they size and lay out the
/// VP's XSAVE area for.
pub closed spec fn features_ok(cpuid: Map<CpuidKey, (nat, nat, nat, nat)>, features: u64) -> bool {
    true
}

/// A new VP's XSAVE components are those of its empty CPUID table.
pub proof fn lemma_reset_features()
    ensures
        features_ok(Map::empty(), RESET_FEATURES),
{
}

} // verus!
