// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about AMD's extension of the MTRRs: the TOP_MEM2 override changes only the default
//! type.

use vstd::prelude::*;

use super::*;

verus! {

/// AMD's override changes the MTRRs' type only for memory above 4 GiB that falls to the default
/// type, while the MTRRs are enabled and Tom2ForceMemTypeWB is set: below TOP_MEM2 it makes it WB,
/// and without MtrrTom2En it leaves it open. The variable ranges and the fixed ranges keep their
/// types.
pub proof fn lemma_tom2_only_default(m: Mtrrs, syscfg: u64, top_mem2: u64, pa: u64)
    ensures
        amd_mtrr_memory_type(m, syscfg, top_mem2, pa) != mtrr_memory_type(m, pa) ==> {
            &&& bit(syscfg, 22) && bit(m.def_type, 11) && 0x1_0000_0000 <= pa
            &&& !exists|t: u64| #[trigger] variable_type(m, pa, t)
            &&& bit(syscfg, 21) ==> pa < top_mem2 & mask(51, 23) && amd_mtrr_memory_type(
                m,
                syscfg,
                top_mem2,
                pa,
            ) == Some(MemType::Wb)
        },
{
}

} // verus!
