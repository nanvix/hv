// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about branch prediction, as hv's mitigations use them: a host-mode write of 1 to IBRS,
//! with no VMRUN and no write that clears IBRS after it, keeps every less privileged branch before
//! it from steering hv's own indirect branches after it; so does Automatic IBRS, and a prediction
//! barrier keeps every branch before it from steering any indirect branch after it; what keeps a
//! RET from returning where an earlier CALL pushed; what keeps branch type confusion from making
//! the processor speculate at a target that an earlier branch trained; what keeps SRSO from making
//! it predict a RET to return where such training led it to push; what keeps TSA from letting a
//! guest infer the host's data at a VMRUN; and that a dispatch-serializing step keeps every later
//! instruction from executing before an earlier one retires.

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

/// On a processor with IBRS, a host-mode write of 1 to IBRS at `w` keeps every branch `i` that came
/// before it in a less privileged mode from steering an indirect branch `j` after it in host mode
/// at CPL 0 to 2, if no VMRUN and no write that clears IBRS come between `w` and `j` (§3.2.9): the
/// window that hv's trampoline opens with its write of SPEC_CTRL after #VMEXIT, whatever IBRS held
/// before.
pub proof fn lemma_ibrs_armed(cpu: PredCpu, tr: Seq<PredStep>, i: int, w: int, j: int)
    requires
        ibrs_supported(cpu.cpuid),
        0 <= i < w < j < tr.len(),
        arms_ibrs(tr, w),
        forall|m: int| w < m < j ==> !(#[trigger] tr[m] is Vmrun) && !clears_ibrs(tr[m]),
        trains(tr, i) && less_privileged(tr, i),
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

/// With Automatic IBRS on for the host, no branch in a less privileged mode steers a later indirect
/// branch in host mode at CPL 0, whatever SPEC_CTRL holds (§3.1.7): hv then needs no write of
/// SPEC_CTRL after #VMEXIT for it.
pub proof fn lemma_auto_ibrs(cpu: PredCpu, tr: Seq<PredStep>, i: int, j: int)
    requires
        auto_ibrs_on(cpu),
        trains(tr, i) && less_privileged(tr, i),
        indirect(tr, j) && host_cpl0(tr, j),
    ensures
        !may_steer(cpu, tr, i, j),
{
}

/// A prediction barrier at `k` keeps every branch `i` before it from steering an indirect JMP or
/// CALL `j` after it, in any mode (§3.2.9): the IBPB that hv writes after a child's exits.
pub proof fn lemma_barrier(cpu: PredCpu, tr: Seq<PredStep>, i: int, k: int, j: int)
    requires
        i < k < j,
        barrier(cpu, tr, k),
        trains(tr, i),
        indirect(tr, j),
    ensures
        !may_steer(cpu, tr, i, j),
{
    assert(barrier_between(cpu, tr, i, j));
}

/// A WRMSR of PRED_CMD that sets SBPB and completes shows that the processor takes SBPB: the write
/// with which hv probes for it.
pub proof fn lemma_sbpb_taken(cpu: PredCpu, v: u64)
    requires
        bit(v, 7),
        !pred_cmd_faults(cpu, v),
    ensures
        cpu.sbpb,
{
}

/// A step `k` that clears the return address predictor keeps every RET `r` after it from returning
/// where a step `c` before it pushed: an IBPB or SBPB on a processor with IBPB_RET.
pub proof fn lemma_rap_cleared(cpu: PredCpu, tr: Seq<PredStep>, c: int, k: int, r: int)
    requires
        c < k < r,
        clears_rap(cpu, tr, k),
    ensures
        !may_return(cpu, tr, c, r),
{
    assert(rap_cleared(cpu, tr, c, r));
}

/// Steps `a` to `b - 1` that are all direct CALLs with nonzero displacements count `b - a` of them.
proof fn lemma_fill_calls(tr: Seq<PredStep>, a: int, b: int)
    requires
        0 <= a <= b <= tr.len(),
        forall|k: int| a <= k < b ==> #[trigger] fill_call(tr, k),
    ensures
        fill_calls(tr, a, b) == b - a,
    decreases b - a,
{
    if b > a {
        lemma_fill_calls(tr, a, b - 1);
    }
}

/// Without ERAPS, 32 direct CALLs with nonzero displacements in a row, steps `a` to `a + 31`, keep
/// every RET `r` after them from returning where a step `c` before them pushed (§3.2.9): the fill
/// that hv's trampoline runs after #VMEXIT.
pub proof fn lemma_rap_fill(cpu: PredCpu, tr: Seq<PredStep>, c: int, a: int, r: int)
    requires
        !eraps(cpu.cpuid),
        0 <= c < a,
        a + 32 <= r < tr.len(),
        forall|k: int| a <= k < a + 32 ==> #[trigger] fill_call(tr, k),
    ensures
        !may_return(cpu, tr, c, r),
{
    lemma_fill_calls(tr, a, a + 32);
    assert forall|k: int| a <= k < a + 32 implies !#[trigger] is_ret(tr, k) by {
        assert(fill_call(tr, k));
    }
    assert(rap_filled(tr, a, a + 32));
    assert(rap_filled_between(tr, c, r));
}

/// With ERAPS, no RET returns where a CALL in the other mode, host or guest, pushed (§3.2.9).
pub proof fn lemma_eraps(cpu: PredCpu, tr: Seq<PredStep>, c: int, r: int)
    requires
        eraps(cpu.cpuid),
        guest_at(tr, c) != guest_at(tr, r),
    ensures
        !may_return(cpu, tr, c, r),
{
}

/// On a processor that branch type confusion affects, a host-mode IBPB at `k` keeps every branch
/// `i` before it from making the processor speculate at a predicted target at an instruction `j`
/// after it (BTC §4, §6.1.2): the IBPB that hv writes after a child's exits.
pub proof fn lemma_btc_ibpb(cpu: PredCpu, tr: Seq<PredStep>, i: int, k: int, j: int)
    requires
        i < k < j,
        ibpb_at(cpu, tr, k),
    ensures
        !may_mistarget(cpu, tr, i, j),
{
    assert(ibpb_between(cpu, tr, i, j));
}

/// On a Zen 2 processor with DE_CFG2's SuppressBPOnNonBr set, branch type confusion makes the
/// processor speculate at no instruction that isn't a branch (BTC §6.2.1).
pub proof fn lemma_btc_nobr(cpu: PredCpu, tr: Seq<PredStep>, i: int, j: int)
    requires
        zen2(cpu),
        cpu.suppress_nobr,
        non_branch(tr, j),
    ensures
        !may_mistarget(cpu, tr, i, j),
{
}

/// On a processor that branch type confusion doesn't affect, it makes the processor speculate at
/// no instruction (BTC §8).
pub proof fn lemma_btc_unaffected(cpu: PredCpu, tr: Seq<PredStep>, i: int, j: int)
    requires
        !btc_affected(cpu),
    ensures
        !may_mistarget(cpu, tr, i, j),
{
}

/// A host-mode IBPB at `k` that clears branch type predictions keeps the training of every branch
/// `i` before it from leading, by SRSO, to a push at an instruction `p` after it (SRSO §4).
pub proof fn lemma_srso_ibpb(cpu: PredCpu, tr: Seq<PredStep>, i: int, k: int, p: int, r: int)
    requires
        i < k < p,
        ibpb_at(cpu, tr, k),
        ibpb_clears_types(cpu),
    ensures
        !may_srso(cpu, tr, i, p, r),
{
    assert(ibpb_between(cpu, tr, i, p));
}

/// With SRSO_MSR_FIX and BpSpecReduce set, a guest's training leads, by SRSO, to no push at an
/// instruction in host mode (SRSO §3).
pub proof fn lemma_srso_bp_spec_reduce(cpu: PredCpu, tr: Seq<PredStep>, i: int, p: int, r: int)
    requires
        srso_msr_fix(cpu.cpuid),
        cpu.bp_spec_reduce,
        guest_at(tr, i),
        !guest_at(tr, p),
    ensures
        !may_srso(cpu, tr, i, p, r),
{
}

/// Without ERAPS, a fill of 32 direct CALLs with nonzero displacements in a row, steps `a` to
/// `a + 31`, keeps every RET `r` after it from returning where SRSO led the processor to push at
/// an instruction `p` before it: hv's IBPB, if it comes before the fill, then leaves SRSO nothing
/// that reaches hv's RETs.
pub proof fn lemma_srso_fill(cpu: PredCpu, tr: Seq<PredStep>, i: int, p: int, a: int, r: int)
    requires
        !eraps(cpu.cpuid),
        0 <= p < a,
        a + 32 <= r < tr.len(),
        forall|k: int| a <= k < a + 32 ==> #[trigger] fill_call(tr, k),
    ensures
        !may_srso(cpu, tr, i, p, r),
{
    lemma_fill_calls(tr, a, a + 32);
    assert forall|k: int| a <= k < a + 32 implies !#[trigger] is_ret(tr, k) by {
        assert(fill_call(tr, k));
    }
    assert(rap_filled(tr, a, a + 32));
    assert(rap_filled_between(tr, p, r));
}

/// A host-mode VERW at CPL 0 with a memory operand, right before VMRUN `v`, on a processor whose
/// VERW clears what TSA reads, leaves the guest nothing of the host's to infer by TSA there (TSA
/// §5): the VERW that hv runs last before a child's VMRUN.
pub proof fn lemma_tsa_verw(cpu: PredCpu, tr: Seq<PredStep>, v: int)
    requires
        verw_clears(cpu),
        verw_before(tr, v),
    ensures
        !tsa_exposed(cpu, tr, v),
{
}

/// A processor that TSA doesn't affect exposes nothing by TSA at any VMRUN (TSA §6).
pub proof fn lemma_tsa_unaffected(cpu: PredCpu, tr: Seq<PredStep>, v: int)
    requires
        !tsa_affected(cpu),
    ensures
        !tsa_exposed(cpu, tr, v),
{
}

/// A dispatch-serializing step `s`, at or after step `a` and before step `b`, keeps `b` from
/// executing, speculatively too, before `a` retires (§7.6.4): the LFENCE before hv's STGI and
/// return, which every path from the trampoline's flag tests reaches, keeps a mispredicted skip
/// from running hv's return before it resolves.
pub proof fn lemma_lfence_orders(cpu: PredCpu, tr: Seq<PredStep>, a: int, s: int, b: int)
    requires
        a <= s < b,
        dispatch_serializing(cpu, tr, s),
    ensures
        !may_overlap(cpu, tr, a, b),
{
}

} // verus!
