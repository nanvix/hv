// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;
use vstd::set_lib::{lemma_int_range, set_int_range};

use crate::caps::Caps;

use super::spec::{numbered_reg, reg_number, regs};
use super::*;

verus! {

/// hv enters only VPs that hv-spec lets run (`env::run` needs an active VP): an enterable
/// activity is hv-spec's active state, so a VP that waits for a SIPI, whose CPU hv parks, takes no
/// step until the SIPI comes.
pub proof fn lemma_enterable_runs(a: Activity, caps: Caps)
    requires
        a.enterable(caps),
    ensures
        a@ is Active,
{
}

/// The view maps every well-formed register.
pub proof fn lemma_regs(r: Reg)
    requires
        r.wf(),
    ensures
        regs().contains(r),
{
    lemma_int_range(0, 71);
    set_int_range(0, 71).lemma_map_by_contains(|i: int| numbered_reg(i), |r: Reg| reg_number(r), r);
}

/// The view maps only well-formed registers: `regs` holds the registers numbered 0 to 70, each of
/// which is well-formed.
pub proof fn lemma_regs_wf(r: Reg)
    requires
        regs().contains(r),
    ensures
        r.wf(),
{
    lemma_int_range(0, 71);
    set_int_range(0, 71).lemma_map_by_contains(|i: int| numbered_reg(i), |r: Reg| reg_number(r), r);
}

} // verus!
