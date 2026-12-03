// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child VP's XSAVE state: the area in its record, in the compacted format of the components
//! that its CPUID table enables, and the table's entries. So far, a new VP's area in its reset
//! state, and the components that a table enables (`spec::features_ok`).

use vstd::prelude::*;

use hv_hypercall::page::write_u64;

use crate::record::XsaveArea;
#[cfg(verus_only)]
use spec::reset_bytes;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The XSAVE components of a new VP, whose CPUID table is empty: x87 and SSE.
pub const RESET_FEATURES: u64 = 3;

/// The XSAVE area of a VP whose CPUID table enables components `e` (hv-spec's `xsave::features`),
/// in its reset state: MXCSR's power-up value, SSE's state present, and XCOMP_BV for `e`.
pub fn reset_area(e: u64) -> (area: XsaveArea)
    ensures
        reset_bytes(e, area@),
{
    proof {
        broadcast use vstd::array::axiom_spec_array_fill_for_copy_type;

    }
    let mut area = [0u8;4096];
    area[24] = 0x80;
    area[25] = 0x1f;
    area[512] = 2;
    let ghost zeroed = area@;
    write_u64(&mut area, 520, e | 0x8000_0000_0000_0000);
    proof {
        assert forall|k: int|
            0 <= k < 4096 && k != 24 && k != 25 && k != 512 && !(520 <= k
                < 528) implies #[trigger] area@[k] == 0 by {
            assert(zeroed[k] == 0);
        }
    }
    area
}

} // verus!
