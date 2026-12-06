// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about indirect branch prediction, as hv's mitigations use them: a host-mode write of 1
//! to IBRS, with no VMRUN and no write that clears IBRS after it, keeps every less privileged
//! indirect branch before it from steering hv's own indirect branches after it.

use vstd::prelude::*;

use super::*;
use crate::bits::*;

verus! {

/// A trace stays in host mode from a host-mode step `w` that isn't a VMRUN up to `j`, if no VMRUN
/// comes between.
proof fn lemma_host_stays(tr: Seq<PredStep>, w: int, j: int, k: int)
    requires
        0 <= w <= k <= j < tr.len(),
        !guest_at(tr, w),
        !(tr[w] is Vmrun),
        forall|m: int| w < m < j ==> !(#[trigger] tr[m] is Vmrun),
    ensures
        !guest_at(tr, k),
    decreases k - w,
{
    if k > w {
        lemma_host_stays(tr, w, j, k - 1);
    }
}

/// After a host-mode write of 1 to IBRS at `w`, with no VMRUN and no write that clears IBRS
/// between `w` and `j`, both the host's SPEC_CTRL and the MSR keep IBRS up to `j`.
proof fn lemma_ibrs_held(tr: Seq<PredStep>, init: u64, w: int, j: int, k: int)
    requires
        0 <= w < k <= j < tr.len(),
        arms_ibrs(tr, w),
        forall|m: int| w < m < j ==> !(#[trigger] tr[m] is Vmrun) && !clears_ibrs(tr[m]),
    ensures
        bit(host_spec_ctrl(tr, init, k), 0),
        bit(msr_spec_ctrl(tr, init, k), 0),
    decreases k - w,
{
    if k > w + 1 {
        lemma_ibrs_held(tr, init, w, j, k - 1);
        lemma_host_stays(tr, w, j, k - 1);
        assert(!clears_ibrs(tr[k - 1]));
    }
}

/// On a processor with IBRS, a host-mode write of 1 to IBRS at `w` keeps every indirect branch `i`
/// that came before it in a less privileged mode from steering an indirect branch `j` after it in
/// host mode at CPL 0 to 2, if no VMRUN and no write that clears IBRS come between `w` and `j`
/// (§3.2.9): the window that hv's trampoline opens with its write of SPEC_CTRL after #VMEXIT,
/// whatever IBRS held before.
pub proof fn lemma_ibrs_armed(cpu: PredCpu, tr: Seq<PredStep>, i: int, w: int, j: int)
    requires
        ibrs_supported(cpu.cpuid),
        0 <= i < w < j < tr.len(),
        arms_ibrs(tr, w),
        forall|m: int| w < m < j ==> !(#[trigger] tr[m] is Vmrun) && !clears_ibrs(tr[m]),
        indirect(tr, i) && less_privileged(tr, i),
        indirect(tr, j) && match tr[j] {
            PredStep::Branch { cpl, .. } => cpl <= 2,
            _ => false,
        },
    ensures
        !may_steer(cpu, tr, i, j),
{
    lemma_host_stays(tr, w, j, j);
    assert forall|k: int| w < k <= j implies #[trigger] ibrs_in_effect(cpu, tr, k) by {
        lemma_host_stays(tr, w, j, k);
        lemma_ibrs_held(tr, cpu.spec_ctrl, w, j, k);
    }
    assert(more_privileged(tr, j));
    assert(ibrs_window(cpu, tr, i, j));
}

/// With Automatic IBRS on for the host, no indirect branch in a less privileged mode steers an
/// indirect branch in host mode at CPL 0, before or after it, whatever SPEC_CTRL holds (§3.1.7): hv
/// then needs no write of SPEC_CTRL after #VMEXIT.
pub proof fn lemma_auto_ibrs(cpu: PredCpu, tr: Seq<PredStep>, i: int, j: int)
    requires
        auto_ibrs_on(cpu),
        indirect(tr, i) && less_privileged(tr, i),
        indirect(tr, j) && host_cpl0(tr, j),
    ensures
        !may_steer(cpu, tr, i, j),
{
}

} // verus!
