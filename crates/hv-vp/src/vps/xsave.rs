// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child VP's XSAVE state: the area in its record, in the compacted format of the components
//! that its CPUID table enables, and the table's entries. So far, a new VP's area in its reset
//! state, the components that a table enables (`spec::features_ok`), and the checks of a state
//! that SET_VP_STATE gives.

use vstd::prelude::*;

use hv_hypercall::page::{Page, read_u32, read_u64, write_u64};
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::{xmm, xsave_regs};
#[cfg(verus_only)]
use hv_spec::abi::xsave as layout;
#[cfg(verus_only)]
use hv_spec::prim::RegId;
use hv_spec::state::Vp;

#[cfg(verus_only)]
use super::policy::value_valid;
use crate::record::XsaveArea;
#[cfg(verus_only)]
use spec::{features_ok, lemma_features_ok, reset_bytes};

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

/// Whether VP `vp`, whose components are `features`, can take XSAVE state `state` as its own:
/// XRSTORS would take it as an area of those components (hv-spec's `xsave_regs`).
pub fn takes(features: u64, state: &Page, Ghost(vp): Ghost<Vp>) -> (ok: bool)
    requires
        features_ok(vp.cpuid, features),
    ensures
        ok == xsave_regs(vp, state@) is Some,
{
    proof {
        lemma_features_ok(vp.cpuid, features);
        reveal(xsave_regs);
    }
    if read_u64(state, 520) != features | 0x8000_0000_0000_0000 || read_u64(state, 512) & !features
        != 0 || read_u32(state, 24) & 0xffff_0000 != 0 {
        return false;
    }
    let mut k: usize = 528;
    while k < 576
        invariant
            528 <= k <= 576,
            state@.len() == 4096,
            forall|j: int| 528 <= j < k ==> state@[j] == 0,
        decreases 576 - k,
    {
        let b = state[k];
        if b != 0 {
            proof {
                lemma_features_ok(vp.cpuid, features);
                reveal(xsave_regs);
                assert(state@[k as int] != 0);
            }
            return false;
        }
        k += 1;
    }
    true
}

/// Whether VP `vp`, whose components are `features` and which can take XSAVE state `state`, may
/// hold each register that the state gives: always, since an XMM register may hold any value, and
/// the rest of the state any that XRSTORS takes (`registers::valid`).
pub fn valid(features: u64, state: &Page, Ghost(vp): Ghost<Vp>) -> (ok: bool)
    requires
        features_ok(vp.cpuid, features),
        xsave_regs(vp, state@) is Some,
    ensures
        ({
            let regs = xsave_regs(vp, state@)->Some_0;
            ok == forall|n: RegId| #[trigger]
                regs.contains_key(n) ==> value_valid(vp.cpuid, n, regs[n])
        }),
{
    let _ = (features, state);
    proof {
        reveal(xsave_regs);
        reveal(hv_spec::abi::register_value_valid);
        let regs = xsave_regs(vp, state@)->Some_0;
        assert forall|n: RegId| #[trigger] regs.contains_key(n) implies value_valid(
            vp.cpuid,
            n,
            regs[n],
        ) by {
            if n != layout::XSAVE_REST {
                assert(xmm(0) <= n < xmm(16));
            }
        }
    }
    true
}

} // verus!
