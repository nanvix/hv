// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv's start without its override gives the mitigations gate (`mitigation::proofs`).

use vstd::prelude::*;

use hv_hwspec::svm::predict::*;

use super::super::proofs::lemma_gaps;
use super::super::spec::*;
use super::super::*;

verus! {

/// **Where hv starts.** On an AMD CPU that hv doesn't refuse (`Enumerated::missing`), above v0's
/// floor, that can take hv's IA32_SPEC_CTRL `value` (`SpecCtrl::covers`), the premises of the gate's
/// claims about what the CPU has all hold (`lemma_gaps`), but for TSA's on family 19h, which never
/// says whether its microcode has the fix: IBRS, which the CPU holds where `value` has it, or
/// Automatic IBRS; IBPB, which drops the predicted types of branches where SRSO affects the CPU, and
/// the return predictions under ERAPS; VERW that clears what TSA reads; and a dispatch-serializing
/// LFENCE.
///
/// A CPU that can't take `value` may have neither IBRS nor Automatic IBRS, though no gap says so:
/// one that lacks IA32_SPEC_CTRL beside CPUs that have it, which `SpecCtrl::shared` leaves out. hv
/// runs no guest there. The residuals that the gate names on their own stay where hv starts, and hv
/// warns of them: SRSO's at the trampoline's IBPB (`Enumerated::srso_window`), and Branch Type
/// Confusion's before it (`Enumerated::btc_window`).
pub proof fn lemma_started(cpu: PredCpu, e: Enumerated, m: Mitigations, value: SpecCtrl)
    requires
        runs(cpu, e, m),
        chosen(e, m),
        value.fits(e),
        !e.below_floor(),
        e.missing(value) is None,
    ensures
        value.ibrs ==> e.ibrs_holds(),
        value.msr && value.ibrs || e.leaf8000_0021_eax & AMD_AUTO_IBRS != 0 && e.auto_ibrs_set,
        e.leaf8000_0008_ebx & AMD_IBPB != 0,
        e.srso() ==> e.ibpb_brtype(),
        e.leaf8000_0021_eax & AMD_ERAPS != 0 ==> e.leaf8000_0008_ebx & AMD_IBPB_RET != 0,
        e.tsa() ==> e.family() == 0x19 || e.leaf8000_0021_eax & AMD_VERW_CLEAR != 0,
        lfence_serializes(cpu),
{
    lemma_gaps(cpu, e, m, value);
}

} // verus!
