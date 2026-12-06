// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The mitigations gate's lemmas against model 11 (`svm::predict`), for a guest's run on an AMD
//! CPU with the mitigations that hv picks for it (`spec::chosen`, `spec::runs`), and hv's steps
//! after it (`spec::round`): the round's structure, and the gate's claims. No guest's branch
//! training steers hv's indirect branches. A child's mistargets none of hv's steps after the IBPB,
//! and makes none of hv's returns return where the child, or its training, pushed; and VERW keeps
//! TSA's data from a child, and the trampoline's LFENCE keeps hv's steps from running ahead of
//! its mitigations. Each holds unless hv names the gap (`Enumerated::gaps`, `lemma_gaps`). The
//! root's round has neither the IBPB nor the fill, which protect hv from children
//! (svm-backend.md).

use vstd::prelude::*;

use hv_hwspec::bits::bit;
use hv_hwspec::svm::predict::*;

use super::spec::*;
use super::*;

verus! {

/// The bits of `e`'s leaves 80000008H and 80000021H that the gate reads are the ones that
/// hv-hwspec's model reads.
pub proof fn lemma_bits(e: Enumerated)
    ensures
        bit(e.leaf8000_0008_ebx as u64, 12) == (e.leaf8000_0008_ebx & AMD_IBPB != 0),
        bit(e.leaf8000_0008_ebx as u64, 14) == (e.leaf8000_0008_ebx & AMD_IBRS != 0),
        bit(e.leaf8000_0008_ebx as u64, 29) == (e.leaf8000_0008_ebx & AMD_BTC_NO != 0),
        bit(e.leaf8000_0008_ebx as u64, 30) == (e.leaf8000_0008_ebx & AMD_IBPB_RET != 0),
        bit(e.leaf8000_0021_eax as u64, 2) == (e.leaf8000_0021_eax & AMD_LFENCE_SERIALIZING != 0),
        bit(e.leaf8000_0021_eax as u64, 8) == (e.leaf8000_0021_eax & AMD_AUTO_IBRS != 0),
        bit(e.leaf8000_0021_eax as u64, 24) == (e.leaf8000_0021_eax & AMD_ERAPS != 0),
        bit(e.leaf8000_0021_eax as u64, 28) == (e.leaf8000_0021_eax & AMD_IBPB_BRTYPE != 0),
        bit(e.leaf8000_0021_eax as u64, 29) == (e.leaf8000_0021_eax & AMD_SRSO_NO != 0),
        bit(e.leaf8000_0021_eax as u64, 31) == (e.leaf8000_0021_eax & AMD_SRSO_MSR_FIX != 0),
{
    assert(AMD_IBPB == 0x1000u32 && AMD_IBRS == 0x4000u32 && AMD_BTC_NO == 0x2000_0000u32
        && AMD_IBPB_RET == 0x4000_0000u32) by (compute_only);
    assert(AMD_AUTO_IBRS == 0x100u32 && AMD_ERAPS == 0x100_0000u32 && AMD_IBPB_BRTYPE
        == 0x1000_0000u32 && AMD_SRSO_NO == 0x2000_0000u32 && AMD_SRSO_MSR_FIX == 0x8000_0000u32)
        by (compute_only);
    assert(AMD_LFENCE_SERIALIZING == 4u32) by (compute_only);
    let (x, y) = (e.leaf8000_0008_ebx, e.leaf8000_0021_eax);
    assert(((x as u64) & (1u64 << 12u64) != 0) == (x & 0x1000u32 != 0)) by (bit_vector);
    assert(((x as u64) & (1u64 << 14u64) != 0) == (x & 0x4000u32 != 0)) by (bit_vector);
    assert(((x as u64) & (1u64 << 29u64) != 0) == (x & 0x2000_0000u32 != 0)) by (bit_vector);
    assert(((x as u64) & (1u64 << 30u64) != 0) == (x & 0x4000_0000u32 != 0)) by (bit_vector);
    assert(((y as u64) & (1u64 << 2u64) != 0) == (y & 4u32 != 0)) by (bit_vector);
    assert(((y as u64) & (1u64 << 8u64) != 0) == (y & 0x100u32 != 0)) by (bit_vector);
    assert(((y as u64) & (1u64 << 24u64) != 0) == (y & 0x100_0000u32 != 0)) by (bit_vector);
    assert(((y as u64) & (1u64 << 28u64) != 0) == (y & 0x1000_0000u32 != 0)) by (bit_vector);
    assert(((y as u64) & (1u64 << 29u64) != 0) == (y & 0x2000_0000u32 != 0)) by (bit_vector);
    assert(((y as u64) & (1u64 << 31u64) != 0) == (y & 0x8000_0000u32 != 0)) by (bit_vector);
}

/// hv's IA32_SPEC_CTRL sets IBRS exactly where `value` says.
pub proof fn lemma_host_ibrs(value: SpecCtrl)
    ensures
        bit(host_value(value), 0) == value.ibrs,
{
    assert(SPEC_CTRL_IBRS == 1u64 && SPEC_CTRL_BHI_DIS_S == 0x400u64) by (compute_only);
    assert(((1u64 | 0x400u64) & (1u64 << 0u64) != 0) && ((1u64 | 0u64) & (1u64 << 0u64) != 0) && !((
    0u64 | 0x400u64) & (1u64 << 0u64) != 0) && !((0u64 | 0u64) & (1u64 << 0u64) != 0))
        by (bit_vector);
}

/// The trampoline's steps after a #VMEXIT, by where they are: the write of hv's IA32_SPEC_CTRL
/// right after `a`; after a child's exit (`child`), the IBPB right after `b` and the fill's 32
/// CALLs right after `c`; and quiet steps elsewhere. None is VMRUN, #VMEXIT, or a branch that the
/// predictors predict.
pub proof fn lemma_exit(
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    m: Mitigations,
    msr: bool,
    host: u64,
    child: bool,
)
    requires
        all_quiet(a) && all_quiet(b) && all_quiet(c) && all_quiet(d),
    ensures
        ({
            let x = exit(a, b, c, d, m, msr, host, child);
            let w = a.len() + if msr {
                1int
            } else {
                0int
            };
            let p = w + b.len();
            let f = p + (if child && m.ibpb_on_exit {
                1int
            } else {
                0int
            }) + c.len();
            let n = if child {
                32int
            } else {
                0int
            };
            &&& x.len() == f + n + d.len()
            &&& msr ==> x[a.len() as int] == (PredStep::WrSpecCtrl { v: host })
            &&& child && m.ibpb_on_exit ==> x[p] == (PredStep::WrPredCmd { v: 1 })
            &&& forall|k: int|
                f <= k < f + n ==> #[trigger] x[k] == (PredStep::Call { cpl: 0, nonzero: true })
            &&& forall|k: int|
                0 <= k < x.len() ==> {
                    ||| quiet(#[trigger] x[k])
                    ||| msr && k == a.len() && x[k] == (PredStep::WrSpecCtrl { v: host })
                    ||| child && m.ibpb_on_exit && k == p && x[k] == (PredStep::WrPredCmd { v: 1 })
                    ||| f <= k < f + n
                }
        }),
{
    let x = exit(a, b, c, d, m, msr, host, child);
    let write = if msr {
        seq![PredStep::WrSpecCtrl { v: host }]
    } else {
        Seq::<PredStep>::empty()
    };
    let ibpb = if child && m.ibpb_on_exit {
        seq![PredStep::WrPredCmd { v: 1 }]
    } else {
        Seq::<PredStep>::empty()
    };
    let calls = if child {
        fill()
    } else {
        Seq::<PredStep>::empty()
    };
    let s1 = a + write;
    let s2 = s1 + b;
    let s3 = s2 + ibpb;
    let s4 = s3 + c;
    let s5 = s4 + calls;
    assert(x == s5 + d);
    let w = s1.len() as int;
    let p = s2.len() as int;
    let f = s4.len() as int;
    let n = calls.len() as int;
    assert forall|k: int| 0 <= k < x.len() implies {
        ||| quiet(#[trigger] x[k])
        ||| msr && k == a.len() && x[k] == (PredStep::WrSpecCtrl { v: host })
        ||| child && m.ibpb_on_exit && k == p && x[k] == (PredStep::WrPredCmd { v: 1 })
        ||| f <= k < f + n
    } by {
        if k < a.len() {
            assert(x[k] == a[k]);
        } else if k < w {
            assert(x[k] == write[k - a.len()]);
        } else if k < p {
            assert(x[k] == b[k - w]);
        } else if k < s3.len() {
            assert(x[k] == ibpb[k - p]);
        } else if k < f {
            assert(x[k] == c[k - s3.len()]);
        } else if k >= f + n {
            assert(x[k] == d[k - f - n]);
        }
    }
    assert forall|k: int| f <= k < f + n implies #[trigger] x[k] == (PredStep::Call {
        cpl: 0,
        nonzero: true,
    }) by {
        assert(x[k] == s5[k]);
        assert(s5[k] == fill()[k - f]);
    }
    if msr {
        assert(x[a.len() as int] == write[0]);
    }
    if child && m.ibpb_on_exit {
        assert(x[p] == ibpb[0]);
    }
}

/// A round's steps, by where they are: VMRUN first, then the guest's, #VMEXIT, the trampoline's,
/// and hv's.
pub proof fn lemma_round(g: u64, guest: Seq<PredStep>, x: Seq<PredStep>, host: Seq<PredStep>)
    ensures
        ({
            let tr = round(g, guest, x, host);
            let n = guest.len() as int;
            &&& tr.len() == n + 2 + x.len() + host.len()
            &&& tr[0] == (PredStep::Vmrun { guest_spec_ctrl: g })
            &&& forall|k: int| 1 <= k <= n ==> #[trigger] tr[k] == guest[k - 1]
            &&& tr[n + 1] == PredStep::Vmexit
            &&& forall|k: int| n + 2 <= k < n + 2 + x.len() ==> #[trigger] tr[k] == x[k - n - 2]
            &&& forall|k: int|
                n + 2 + x.len() <= k < tr.len() ==> #[trigger] tr[k] == host[k - n - 2 - x.len()]
        }),
{
    let tr = round(g, guest, x, host);
    let n = guest.len() as int;
    let s1 = seq![PredStep::Vmrun { guest_spec_ctrl: g }] + guest;
    let s2 = s1 + seq![PredStep::Vmexit];
    let s3 = s2 + x;
    assert(tr == s3 + host);
    assert forall|k: int| 1 <= k <= n implies #[trigger] tr[k] == guest[k - 1] by {
        assert(tr[k] == s1[k]);
    }
    assert(tr[n + 1] == s2[n + 1]);
    assert forall|k: int| n + 2 <= k < n + 2 + x.len() implies #[trigger] tr[k] == x[k - n - 2] by {
        assert(tr[k] == s3[k]);
    }
    assert(tr[0] == s1[0]);
}

/// A round's steps (`trace`), by kind: the guest's may run in a guest; after the #VMEXIT, the only
/// write of SPEC_CTRL is the trampoline's, of hv's value; in a child's round (`child`), the IBPB
/// and the fill are where `ibpb_at_exit` and `fill_at` say; and hv's steps are hv's.
pub proof fn lemma_trace(
    g: u64,
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    m: Mitigations,
    value: SpecCtrl,
    host: Seq<PredStep>,
    child: bool,
)
    requires
        round_wf(guest, a, b, c, d, host),
    ensures
        ({
            let tr = trace(g, guest, a, b, c, d, m, value, host, child);
            let n = guest.len() as int;
            let w = write_at(guest, a);
            let q = ibpb_at_exit(guest, a, b, value.msr);
            let f = fill_at(guest, a, b, c, m, value.msr, child);
            let h = hv_at(guest, a, b, c, d, m, value.msr, child);
            &&& tr.len() == h + host.len()
            &&& tr[0] is Vmrun
            &&& tr[n + 1] is Vmexit
            &&& forall|k: int| 1 <= k < tr.len() && k != n + 1 ==> guest_step(#[trigger] tr[k])
            &&& value.msr ==> tr[w] == (PredStep::WrSpecCtrl { v: host_value(value) })
            &&& forall|k: int| n + 2 <= k < tr.len() && k != w ==> !(#[trigger] tr[k] is WrSpecCtrl)
            &&& child && m.ibpb_on_exit ==> tr[q] == (PredStep::WrPredCmd { v: 1 })
            &&& child ==> forall|k: int|
                f <= k < f + 32 ==> #[trigger] tr[k] == (PredStep::Call { cpl: 0, nonzero: true })
            &&& forall|k: int| h <= k < tr.len() ==> hv_step(#[trigger] tr[k])
        }),
{
    let x = exit(a, b, c, d, m, value.msr, host_value(value), child);
    let tr = trace(g, guest, a, b, c, d, m, value, host, child);
    let n = guest.len() as int;
    lemma_exit(a, b, c, d, m, value.msr, host_value(value), child);
    lemma_round(g, guest, x, host);
    let w = write_at(guest, a);
    let h = hv_at(guest, a, b, c, d, m, value.msr, child);
    assert forall|k: int| 1 <= k < tr.len() && k != n + 1 implies guest_step(#[trigger] tr[k]) by {
        if n + 2 <= k < h {
            assert(tr[k] == x[k - n - 2]);
        } else if k >= h {
            assert(tr[k] == host[k - h]);
        }
    }
    assert forall|k: int| n + 2 <= k < tr.len() && k != w implies !(
    #[trigger] tr[k] is WrSpecCtrl) by {
        if k < h {
            assert(tr[k] == x[k - n - 2]);
        } else {
            assert(tr[k] == host[k - h]);
        }
    }
    assert forall|k: int| h <= k < tr.len() implies hv_step(#[trigger] tr[k]) by {
        assert(tr[k] == host[k - h]);
    }
}

/// In a trace with VMRUN at its start, `n` steps of a guest's after it, #VMEXIT next, and no
/// VMRUN or #VMEXIT after that, the guest's steps and the #VMEXIT run in guest mode, and the rest
/// in host mode.
pub proof fn lemma_guest_at(tr: Seq<PredStep>, n: int, k: int)
    requires
        0 <= n,
        n + 1 < tr.len(),
        0 <= k <= tr.len(),
        tr[0] is Vmrun,
        forall|j: int| 1 <= j < tr.len() && j != n + 1 ==> guest_step(#[trigger] tr[j]),
        tr[n + 1] is Vmexit,
    ensures
        guest_at(tr, k) == (1 <= k <= n + 1),
    decreases k,
{
    if k > 1 {
        lemma_guest_at(tr, n, k - 1);
    }
}

/// After a write of SPEC_CTRL with `v`, at step `w`, in host mode, and with no other write before
/// step `k`, both the host's copy and the MSR hold `v` there.
proof fn lemma_spec_ctrl(tr: Seq<PredStep>, init: u64, w: int, k: int, v: u64)
    requires
        0 <= w < k <= tr.len(),
        tr[w] == (PredStep::WrSpecCtrl { v }),
        !guest_at(tr, w),
        forall|j: int| w < j < k ==> !(#[trigger] tr[j] is WrSpecCtrl),
    ensures
        host_spec_ctrl(tr, init, k) == v,
        msr_spec_ctrl(tr, init, k) == v,
    decreases k,
{
    if k > w + 1 {
        lemma_spec_ctrl(tr, init, w, k - 1, v);
    }
}

/// `n` direct CALLs with nonzero displacements from step `a` on count as `n` toward a fill.
proof fn lemma_fill_calls(tr: Seq<PredStep>, a: int, n: int)
    requires
        0 <= a,
        0 <= n,
        a + n <= tr.len(),
        forall|k: int|
            a <= k < a + n ==> #[trigger] tr[k] == (PredStep::Call { cpl: 0, nonzero: true }),
    ensures
        fill_calls(tr, a, a + n) == n,
    decreases n,
{
    if n > 0 {
        lemma_fill_calls(tr, a, n - 1);
        assert(fill_call(tr, a + n - 1));
    }
}

/// The fill between steps `p` and `r` drops what `p` pushed before `r` returns, where the CPU lacks
/// ERAPS; with ERAPS, `p` and `r` running in different modes does.
proof fn lemma_dropped(cpu: PredCpu, tr: Seq<PredStep>, p: int, f: int, r: int)
    requires
        0 <= p < f,
        f + 32 <= r < tr.len(),
        forall|k: int|
            f <= k < f + 32 ==> #[trigger] tr[k] == (PredStep::Call { cpl: 0, nonzero: true }),
        eraps(cpu.cpuid) ==> guest_at(tr, p) != guest_at(tr, r),
    ensures
        !rap_keeps(cpu, tr, p, r),
{
    if !eraps(cpu.cpuid) {
        lemma_fill_calls(tr, f, 32);
        assert forall|k: int| f <= k < f + 32 implies !#[trigger] is_ret(tr, k) by {}
        assert(rap_filled(tr, f, f + 32));
        assert(rap_filled_between(tr, p, r));
    }
}

/// **Indirect branches.** With IBRS in hv's IA32_SPEC_CTRL, which the trampoline writes after the
/// #VMEXIT, or with Automatic IBRS, where its enable read back set, no step of a guest's run, a
/// child's or the root's (`child`), steers the prediction of an indirect branch of hv's after the
/// trampoline (`may_steer`). Otherwise hv names the gap (`Gaps::branch_target`).
pub proof fn lemma_branch_target(
    cpu: PredCpu,
    e: Enumerated,
    m: Mitigations,
    value: SpecCtrl,
    g: u64,
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    host: Seq<PredStep>,
    child: bool,
    i: int,
    j: int,
)
    requires
        runs(cpu, e, m),
        chosen(e, m),
        round_wf(guest, a, b, c, d, host),
        value.ibrs ==> e.ibrs_holds(),
        value.msr && value.ibrs || e.leaf8000_0021_eax & AMD_AUTO_IBRS != 0 && e.auto_ibrs_set,
        1 <= i <= guest.len(),
        hv_at(guest, a, b, c, d, m, value.msr, child) <= j,
        indirect(trace(g, guest, a, b, c, d, m, value, host, child), j),
    ensures
        !may_steer(cpu, trace(g, guest, a, b, c, d, m, value, host, child), i, j),
{
    let tr = trace(g, guest, a, b, c, d, m, value, host, child);
    let n = guest.len() as int;
    lemma_trace(g, guest, a, b, c, d, m, value, host, child);
    lemma_guest_at(tr, n, i);
    lemma_guest_at(tr, n, j);
    lemma_bits(e);
    if trains(tr, i) {
        assert(hv_step(tr[j]));
        assert(less_privileged(tr, i));
        if e.leaf8000_0021_eax & AMD_AUTO_IBRS != 0 && e.auto_ibrs_set {
            assert(auto_ibrs_protects(cpu, tr, i, j));
        } else {
            let w = write_at(guest, a);
            lemma_guest_at(tr, n, w);
            lemma_host_ibrs(value);
            assert(arms_ibrs(tr, w));
            assert forall|k: int| w < k <= j implies #[trigger] ibrs_in_effect(cpu, tr, k) by {
                lemma_guest_at(tr, n, k);
                lemma_spec_ctrl(tr, cpu.spec_ctrl, w, k, host_value(value));
            }
            assert(ibrs_window(cpu, tr, i, j));
            assert(more_privileged(tr, j));
            assert(ibrs_protects(cpu, tr, i, j));
        }
    }
}

/// **Branch type confusion.** On a CPU that it affects, the IBPB that the trampoline runs after a
/// child's #VMEXIT keeps the child's training from mistargeting any of hv's steps after it
/// (`may_mistarget`), where the CPU has IBPB, as hv-hwspec's model reads leaf 80000008H.
/// Otherwise hv names the gap (`Gaps::ibpb`). The steps between the #VMEXIT and the IBPB are the
/// residual that `Enumerated::btc_window` names.
pub proof fn lemma_btc(
    cpu: PredCpu,
    e: Enumerated,
    m: Mitigations,
    value: SpecCtrl,
    g: u64,
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    host: Seq<PredStep>,
    i: int,
    j: int,
)
    requires
        runs(cpu, e, m),
        chosen(e, m),
        round_wf(guest, a, b, c, d, host),
        e.leaf8000_0008_ebx & AMD_IBPB != 0,
        1 <= i <= guest.len(),
        ibpb_at_exit(guest, a, b, value.msr) < j,
    ensures
        !may_mistarget(cpu, trace(g, guest, a, b, c, d, m, value, host, true), i, j),
{
    let tr = trace(g, guest, a, b, c, d, m, value, host, true);
    let n = guest.len() as int;
    lemma_trace(g, guest, a, b, c, d, m, value, host, true);
    lemma_bits(e);
    if btc_affected(cpu) {
        let q = ibpb_at_exit(guest, a, b, value.msr);
        assert(e.retbleed());
        assert(m.ibpb_on_exit);
        lemma_guest_at(tr, n, q);
        assert(1u64 & (1u64 << 0u64) != 0) by (bit_vector);
        assert(ibpb_at(cpu, tr, q));
        assert(ibpb_between(cpu, tr, i, j));
    }
}

/// **Returns.** No return of hv's after the trampoline returns where a child's CALL pushed
/// (`may_return`): the fill after the child's exit drops what the child pushed, and where the CPU
/// has ERAPS, the child's return addresses don't reach host mode anyway.
pub proof fn lemma_return(
    cpu: PredCpu,
    e: Enumerated,
    m: Mitigations,
    value: SpecCtrl,
    g: u64,
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    host: Seq<PredStep>,
    k: int,
    r: int,
)
    requires
        runs(cpu, e, m),
        chosen(e, m),
        round_wf(guest, a, b, c, d, host),
        1 <= k <= guest.len(),
        hv_at(guest, a, b, c, d, m, value.msr, true) <= r,
    ensures
        !may_return(cpu, trace(g, guest, a, b, c, d, m, value, host, true), k, r),
{
    let tr = trace(g, guest, a, b, c, d, m, value, host, true);
    let n = guest.len() as int;
    lemma_trace(g, guest, a, b, c, d, m, value, host, true);
    if r < tr.len() {
        lemma_guest_at(tr, n, k);
        lemma_guest_at(tr, n, r);
        lemma_dropped(cpu, tr, k, fill_at(guest, a, b, c, m, value.msr, true), r);
    }
}

/// **SRSO.** On a CPU that SRSO affects, a child's training makes none of hv's returns after the
/// trampoline return where it made the CPU push (`may_srso`): BpSpecReduce shields host mode from
/// it where hv set it and it read back, and otherwise the trampoline's IBPB, which drops the
/// predicted branch types, keeps the training from the steps after it, while the fill, or IBPB's
/// clear of the return address predictor on a CPU with ERAPS, drops what the steps before it
/// pushed. Otherwise hv names the gap (`Gaps::ibpb`, `Gaps::ibpb_brtype`, `Gaps::ibpb_ret`). The
/// IBPB's own step is a residual on a CPU with ERAPS that takes the IBPB against SRSO
/// (`Enumerated::srso_window`): model 11 doesn't credit the IBPB's clear for a push at that step,
/// nor the fill under ERAPS.
pub proof fn lemma_srso(
    cpu: PredCpu,
    e: Enumerated,
    m: Mitigations,
    value: SpecCtrl,
    g: u64,
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    host: Seq<PredStep>,
    i: int,
    p: int,
    r: int,
)
    requires
        runs(cpu, e, m),
        chosen(e, m),
        round_wf(guest, a, b, c, d, host),
        e.srso() ==> e.leaf8000_0008_ebx & AMD_IBPB != 0,
        !(e.srso() && e.leaf8000_0008_ebx & AMD_IBPB != 0 && !e.ibpb_brtype()),
        !(e.leaf8000_0021_eax & AMD_ERAPS != 0 && e.leaf8000_0008_ebx & AMD_IBPB != 0
            && e.leaf8000_0008_ebx & AMD_IBPB_RET == 0),
        !(e.srso() && e.leaf8000_0021_eax & AMD_ERAPS != 0 && e.leaf8000_0008_ebx & AMD_IBPB != 0
            && !(e.leaf8000_0021_eax & AMD_SRSO_MSR_FIX != 0 && e.bp_spec_reduce_set) && p
            == ibpb_at_exit(guest, a, b, value.msr)),
        1 <= i <= guest.len(),
        hv_at(guest, a, b, c, d, m, value.msr, true) <= r,
    ensures
        !may_srso(cpu, trace(g, guest, a, b, c, d, m, value, host, true), i, p, r),
{
    let tr = trace(g, guest, a, b, c, d, m, value, host, true);
    let n = guest.len() as int;
    let q = ibpb_at_exit(guest, a, b, value.msr);
    let f = fill_at(guest, a, b, c, m, value.msr, true);
    lemma_trace(g, guest, a, b, c, d, m, value, host, true);
    lemma_bits(e);
    if i < p < r < tr.len() && !srso_no(cpu.cpuid) {
        lemma_guest_at(tr, n, i);
        lemma_guest_at(tr, n, p);
        lemma_guest_at(tr, n, r);
        if p <= n {
            lemma_dropped(cpu, tr, p, f, r);
        } else if p > n + 1 && !(m.bp_spec_reduce && e.bp_spec_reduce_set) {
            assert(m.ibpb_on_exit);
            assert(1u64 & (1u64 << 0u64) != 0) by (bit_vector);
            lemma_guest_at(tr, n, q);
            assert(ibpb_at(cpu, tr, q));
            if p > q {
                assert(ibpb_clears_types(cpu));
                assert(ibpb_between(cpu, tr, i, p));
                assert(types_cleared(cpu, tr, i, p));
            } else if p < q {
                if eraps(cpu.cpuid) {
                    assert(clears_rap(cpu, tr, q));
                    assert(rap_cleared(cpu, tr, p, r));
                } else {
                    lemma_dropped(cpu, tr, p, f, r);
                }
            } else {
                lemma_dropped(cpu, tr, p, f, r);
            }
        } else if p > n + 1 {
            assert(srso_shields(cpu, tr, i, p));
        }
    }
}

/// A trace runs in host mode until its first VMRUN.
proof fn lemma_host_mode(tr: Seq<PredStep>, k: int)
    requires
        0 <= k <= tr.len(),
        forall|j: int| 0 <= j < k ==> !(#[trigger] tr[j] is Vmrun),
    ensures
        !guest_at(tr, k),
    decreases k,
{
    if k > 0 {
        lemma_host_mode(tr, k - 1);
    }
}

/// **TSA.** On a CPU that TSA affects, the VERW that hv runs last before a child's VMRUN keeps the
/// child from inferring what the host left in what TSA reads (`tsa_exposed`), where the CPU's VERW
/// clears it. Otherwise hv names the gap: `Gaps::tsa`, and `Gaps::tsa_unknown` on family 19h,
/// which never says whether its microcode has the fix.
pub proof fn lemma_tsa(cpu: PredCpu, e: Enumerated, m: Mitigations, pre: Seq<PredStep>, g: u64)
    requires
        runs(cpu, e, m),
        chosen(e, m),
        forall|k: int| 0 <= k < pre.len() ==> hv_step(#[trigger] pre[k]),
        !(e.tsa() && e.family() != 0x19 && e.leaf8000_0021_eax & AMD_VERW_CLEAR == 0),
        !(e.tsa() && e.family() == 0x19),
    ensures
        !tsa_exposed(cpu, entry(pre, m, g, true), entry(pre, m, g, true).len() - 1),
{
    let tr = entry(pre, m, g, true);
    let v = tr.len() - 1;
    assert(AMD_TSA_SQ_L1_NO == 6u32 && AMD_TSA_NO == 0x86u32 && AMD_VERW_CLEAR == 0x20u32)
        by (compute_only);
    let (x, y) = (e.leaf8000_0021_ecx, e.leaf8000_0021_eax);
    assert((x & 6u32 != 6u32) == !(((x as u64) & (1u64 << 1u64) != 0) && ((x as u64) & (1u64
        << 2u64) != 0))) by (bit_vector);
    assert((x & 0x86u32 != 0x86u32) == !(((x as u64) & (1u64 << 1u64) != 0) && ((x as u64) & (1u64
        << 2u64) != 0) && ((x as u64) & (1u64 << 7u64) != 0))) by (bit_vector);
    assert(((y as u64) & (1u64 << 5u64) != 0) == (y & 0x20u32 != 0)) by (bit_vector);
    if tsa_affected(cpu) {
        assert(e.tsa());
        assert(m.verw);
        let s1 = pre + seq![PredStep::Verw { cpl: 0, mem: true }];
        assert(tr == s1 + seq![PredStep::Vmrun { guest_spec_ctrl: g }]);
        assert(tr[v] == (PredStep::Vmrun { guest_spec_ctrl: g }));
        assert(tr[v - 1] == s1[v - 1]);
        assert forall|j: int| 0 <= j < v - 1 implies !(#[trigger] tr[j] is Vmrun) by {
            assert(tr[j] == pre[j]);
        }
        lemma_host_mode(tr, v - 1);
        assert(verw_before(tr, v));
        assert(verw_clears(cpu));
    }
}

/// In a trace with VMRUN at its start, `n` guest steps, #VMEXIT, host steps up to a second VMRUN
/// at `v`, and guest steps after that, both guests' steps run in guest mode, and the rest in host
/// mode.
pub proof fn lemma_guest_at2(tr: Seq<PredStep>, n: int, v: int, k: int)
    requires
        0 <= n,
        n + 1 < v < tr.len(),
        0 <= k <= tr.len(),
        tr[0] is Vmrun,
        tr[n + 1] is Vmexit,
        tr[v] is Vmrun,
        forall|j: int| 1 <= j < tr.len() && j != n + 1 && j != v ==> guest_step(#[trigger] tr[j]),
    ensures
        guest_at(tr, k) == (1 <= k <= n + 1 || v + 1 <= k),
    decreases k,
{
    if k > 1 {
        lemma_guest_at2(tr, n, v, k - 1);
    }
}

/// A partition change's steps (`change`), by kind: the first guest's round as `lemma_trace` gives
/// it, DispatchVp's IBPB where `change_at` says, the next guest's VMRUN where `next_at` says, and
/// steps that may run in a guest everywhere else. Only a child's round (`child`) has the
/// trampoline's IBPB and fill.
pub proof fn lemma_change(
    g: u64,
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    m: Mitigations,
    value: SpecCtrl,
    h1: Seq<PredStep>,
    h2: Seq<PredStep>,
    g2: u64,
    next: Seq<PredStep>,
    child: bool,
    child2: bool,
)
    requires
        round_wf(guest, a, b, c, d, h1),
        forall|k: int| 0 <= k < h2.len() ==> hv_step(#[trigger] h2[k]),
        forall|k: int| 0 <= k < next.len() ==> guest_step(#[trigger] next[k]),
    ensures
        ({
            let tr = change(g, guest, a, b, c, d, m, value, h1, h2, g2, next, child, child2);
            let n = guest.len() as int;
            let q = ibpb_at_exit(guest, a, b, value.msr);
            let f = fill_at(guest, a, b, c, m, value.msr, child);
            let p = change_at(guest, a, b, c, d, m, value.msr, h1, child);
            let v = next_at(guest, a, b, c, d, m, value.msr, h1, h2, child, child2);
            &&& tr.len() == v + 1 + next.len()
            &&& n + 1 < q <= f <= p <= v
            &&& child ==> f + 32 <= p
            &&& child && m.ibpb_on_exit ==> q < f
            &&& m.ibpb ==> p < v
            &&& tr[0] is Vmrun
            &&& tr[n + 1] is Vmexit
            &&& tr[v] is Vmrun
            &&& forall|k: int|
                1 <= k < tr.len() && k != n + 1 && k != v ==> guest_step(#[trigger] tr[k])
            &&& child && m.ibpb_on_exit ==> tr[q] == (PredStep::WrPredCmd { v: 1 })
            &&& child ==> forall|k: int|
                f <= k < f + 32 ==> #[trigger] tr[k] == (PredStep::Call { cpl: 0, nonzero: true })
            &&& m.ibpb ==> tr[p] == (PredStep::WrPredCmd { v: 1 })
        }),
{
    let host = h1 + change_ibpb(m);
    let x = exit(a, b, c, d, m, value.msr, host_value(value), child);
    let r = trace(g, guest, a, b, c, d, m, value, host, child);
    let e = entry(h2, m, g2, child2);
    let tr = change(g, guest, a, b, c, d, m, value, h1, h2, g2, next, child, child2);
    let n = guest.len() as int;
    let h = hv_at(guest, a, b, c, d, m, value.msr, child);
    let p = change_at(guest, a, b, c, d, m, value.msr, h1, child);
    let v = next_at(guest, a, b, c, d, m, value.msr, h1, h2, child, child2);
    assert forall|k: int| 0 <= k < host.len() implies hv_step(#[trigger] host[k]) by {
        if k < h1.len() {
            assert(host[k] == h1[k]);
        } else {
            assert(host[k] == change_ibpb(m)[k - h1.len()]);
        }
    }
    lemma_trace(g, guest, a, b, c, d, m, value, host, child);
    lemma_exit(a, b, c, d, m, value.msr, host_value(value), child);
    lemma_round(g, guest, x, host);
    let verw = if child2 && m.verw {
        seq![PredStep::Verw { cpl: 0, mem: true }]
    } else {
        Seq::<PredStep>::empty()
    };
    assert(e == h2 + verw + seq![PredStep::Vmrun { guest_spec_ctrl: g2 }]);
    assert(tr == r + e + next);
    assert(r.len() == h + host.len());
    assert forall|k: int| 1 <= k < tr.len() && k != n + 1 && k != v implies guest_step(
        #[trigger] tr[k],
    ) by {
        if k < r.len() {
            assert(tr[k] == r[k]);
        } else if k < r.len() + h2.len() {
            assert(tr[k] == h2[k - r.len()]);
        } else if k < v {
            assert(tr[k] == verw[k - r.len() - h2.len()]);
        } else {
            assert(tr[k] == next[k - v - 1]);
        }
    }
    assert(tr[v] == e[v - r.len()]);
    assert forall|k: int| 0 <= k < r.len() implies #[trigger] tr[k] == r[k] by {}
    if m.ibpb {
        assert(tr[p] == r[p]);
        assert(r[p] == host[p - h]);
    }
}

/// **Indirect branches across a partition change.** DispatchVp's IBPB, between two guests' runs
/// on a CPU, the root's or a child's (`child`, `child2`), keeps the first guest's training from
/// steering the next guest's indirect branches
/// (`may_steer`), where the CPU has IBPB, as hv-hwspec's model reads leaf 80000008H. Otherwise hv
/// names the gap (`Gaps::ibpb`).
pub proof fn lemma_change_steer(
    cpu: PredCpu,
    e: Enumerated,
    m: Mitigations,
    value: SpecCtrl,
    g: u64,
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    h1: Seq<PredStep>,
    h2: Seq<PredStep>,
    g2: u64,
    next: Seq<PredStep>,
    child: bool,
    child2: bool,
    i: int,
    j: int,
)
    requires
        runs(cpu, e, m),
        chosen(e, m),
        round_wf(guest, a, b, c, d, h1),
        forall|k: int| 0 <= k < h2.len() ==> hv_step(#[trigger] h2[k]),
        forall|k: int| 0 <= k < next.len() ==> guest_step(#[trigger] next[k]),
        e.leaf8000_0008_ebx & AMD_IBPB != 0,
        1 <= i <= guest.len(),
        next_at(guest, a, b, c, d, m, value.msr, h1, h2, child, child2) < j,
        indirect(change(g, guest, a, b, c, d, m, value, h1, h2, g2, next, child, child2), j),
    ensures
        !may_steer(
            cpu,
            change(g, guest, a, b, c, d, m, value, h1, h2, g2, next, child, child2),
            i,
            j,
        ),
{
    let tr = change(g, guest, a, b, c, d, m, value, h1, h2, g2, next, child, child2);
    let n = guest.len() as int;
    let p = change_at(guest, a, b, c, d, m, value.msr, h1, child);
    let v = next_at(guest, a, b, c, d, m, value.msr, h1, h2, child, child2);
    lemma_change(g, guest, a, b, c, d, m, value, h1, h2, g2, next, child, child2);
    lemma_bits(e);
    lemma_guest_at2(tr, n, v, p);
    assert(1u64 & (1u64 << 0u64) != 0) by (bit_vector);
    assert(barrier(cpu, tr, p));
    assert(barrier_between(cpu, tr, i, j));
}

/// **Branch type confusion across a partition change.** DispatchVp's IBPB keeps the first guest's
/// training, the root's or a child's, from mistargeting any step after it (`may_mistarget`), where
/// the CPU has IBPB.
/// Otherwise hv names the gap (`Gaps::ibpb`).
pub proof fn lemma_change_btc(
    cpu: PredCpu,
    e: Enumerated,
    m: Mitigations,
    value: SpecCtrl,
    g: u64,
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    h1: Seq<PredStep>,
    h2: Seq<PredStep>,
    g2: u64,
    next: Seq<PredStep>,
    child: bool,
    child2: bool,
    i: int,
    j: int,
)
    requires
        runs(cpu, e, m),
        chosen(e, m),
        round_wf(guest, a, b, c, d, h1),
        forall|k: int| 0 <= k < h2.len() ==> hv_step(#[trigger] h2[k]),
        forall|k: int| 0 <= k < next.len() ==> guest_step(#[trigger] next[k]),
        e.leaf8000_0008_ebx & AMD_IBPB != 0,
        1 <= i <= guest.len(),
        change_at(guest, a, b, c, d, m, value.msr, h1, child) < j,
    ensures
        !may_mistarget(
            cpu,
            change(g, guest, a, b, c, d, m, value, h1, h2, g2, next, child, child2),
            i,
            j,
        ),
{
    let tr = change(g, guest, a, b, c, d, m, value, h1, h2, g2, next, child, child2);
    let n = guest.len() as int;
    let p = change_at(guest, a, b, c, d, m, value.msr, h1, child);
    let v = next_at(guest, a, b, c, d, m, value.msr, h1, h2, child, child2);
    lemma_change(g, guest, a, b, c, d, m, value, h1, h2, g2, next, child, child2);
    lemma_bits(e);
    lemma_guest_at2(tr, n, v, p);
    assert(1u64 & (1u64 << 0u64) != 0) by (bit_vector);
    assert(ibpb_at(cpu, tr, p));
    assert(ibpb_between(cpu, tr, i, j));
}

/// **Returns across a partition change.** After a child's run, none of the next guest's returns,
/// the root's or another child's, returns where the child's CALLs pushed (`may_return`): the
/// trampoline's fill drops what the child pushed, and where the CPU has ERAPS, which keeps
/// guest-mode entries across the change, DispatchVp's IBPB clears them, where the CPU has IBPB_RET.
/// Otherwise hv names the gap (`Gaps::ibpb`, `Gaps::ibpb_ret`). After the root's run, which has no
/// fill, nothing but IBPB_RET drops the root's pushes: children trust the root (PLAN.md's I/O
/// architecture).
pub proof fn lemma_change_return(
    cpu: PredCpu,
    e: Enumerated,
    m: Mitigations,
    value: SpecCtrl,
    g: u64,
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    h1: Seq<PredStep>,
    h2: Seq<PredStep>,
    g2: u64,
    next: Seq<PredStep>,
    child2: bool,
    k: int,
    r: int,
)
    requires
        runs(cpu, e, m),
        chosen(e, m),
        round_wf(guest, a, b, c, d, h1),
        forall|j: int| 0 <= j < h2.len() ==> hv_step(#[trigger] h2[j]),
        forall|j: int| 0 <= j < next.len() ==> guest_step(#[trigger] next[j]),
        e.leaf8000_0008_ebx & AMD_IBPB != 0,
        !(e.leaf8000_0021_eax & AMD_ERAPS != 0 && e.leaf8000_0008_ebx & AMD_IBPB_RET == 0),
        1 <= k <= guest.len(),
        next_at(guest, a, b, c, d, m, value.msr, h1, h2, true, child2) < r,
    ensures
        !may_return(
            cpu,
            change(g, guest, a, b, c, d, m, value, h1, h2, g2, next, true, child2),
            k,
            r,
        ),
{
    let tr = change(g, guest, a, b, c, d, m, value, h1, h2, g2, next, true, child2);
    let n = guest.len() as int;
    let p = change_at(guest, a, b, c, d, m, value.msr, h1, true);
    let v = next_at(guest, a, b, c, d, m, value.msr, h1, h2, true, child2);
    lemma_change(g, guest, a, b, c, d, m, value, h1, h2, g2, next, true, child2);
    lemma_bits(e);
    if r < tr.len() {
        if eraps(cpu.cpuid) {
            lemma_guest_at2(tr, n, v, p);
            assert(1u64 & (1u64 << 0u64) != 0) by (bit_vector);
            assert(clears_rap(cpu, tr, p));
            assert(rap_cleared(cpu, tr, k, r));
        } else {
            lemma_dropped(cpu, tr, k, fill_at(guest, a, b, c, m, value.msr, true), r);
        }
    }
}

/// **SRSO across a partition change.** A child's training makes none of the next guest's returns,
/// the root's or another child's, return where it made the CPU push (`may_srso`): DispatchVp's
/// IBPB, which drops the predicted branch types, keeps the training from the next guest's steps;
/// BpSpecReduce's shield or the trampoline's IBPB keeps it from hv's; and the fill, ERAPS's split
/// of host and guest mode, or DispatchVp's IBPB with IBPB_RET drops what the steps before them
/// pushed. Otherwise hv names the gap (`Gaps::ibpb`, `Gaps::ibpb_brtype`, `Gaps::ibpb_ret`). Unlike
/// `lemma_srso`'s, it has no residual: a push at the trampoline's IBPB is in host mode, which ERAPS
/// keeps from the next guest's returns, and the fill drops it without ERAPS. So
/// `Enumerated::srso_window` is a residual within a partition only.
pub proof fn lemma_change_srso(
    cpu: PredCpu,
    e: Enumerated,
    m: Mitigations,
    value: SpecCtrl,
    g: u64,
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    h1: Seq<PredStep>,
    h2: Seq<PredStep>,
    g2: u64,
    next: Seq<PredStep>,
    child2: bool,
    i: int,
    p: int,
    r: int,
)
    requires
        runs(cpu, e, m),
        chosen(e, m),
        round_wf(guest, a, b, c, d, h1),
        forall|j: int| 0 <= j < h2.len() ==> hv_step(#[trigger] h2[j]),
        forall|j: int| 0 <= j < next.len() ==> guest_step(#[trigger] next[j]),
        e.srso() ==> e.leaf8000_0008_ebx & AMD_IBPB != 0,
        !(e.srso() && e.leaf8000_0008_ebx & AMD_IBPB != 0 && !e.ibpb_brtype()),
        !(e.leaf8000_0021_eax & AMD_ERAPS != 0 && e.leaf8000_0008_ebx & AMD_IBPB != 0
            && e.leaf8000_0008_ebx & AMD_IBPB_RET == 0),
        1 <= i <= guest.len(),
        next_at(guest, a, b, c, d, m, value.msr, h1, h2, true, child2) < r,
    ensures
        !may_srso(
            cpu,
            change(g, guest, a, b, c, d, m, value, h1, h2, g2, next, true, child2),
            i,
            p,
            r,
        ),
{
    let tr = change(g, guest, a, b, c, d, m, value, h1, h2, g2, next, true, child2);
    let n = guest.len() as int;
    let q = ibpb_at_exit(guest, a, b, value.msr);
    let f = fill_at(guest, a, b, c, m, value.msr, true);
    let w = change_at(guest, a, b, c, d, m, value.msr, h1, true);
    let v = next_at(guest, a, b, c, d, m, value.msr, h1, h2, true, child2);
    lemma_change(g, guest, a, b, c, d, m, value, h1, h2, g2, next, true, child2);
    lemma_bits(e);
    if i < p < r < tr.len() && !srso_no(cpu.cpuid) {
        lemma_guest_at2(tr, n, v, i);
        lemma_guest_at2(tr, n, v, p);
        lemma_guest_at2(tr, n, v, r);
        lemma_guest_at2(tr, n, v, w);
        assert(1u64 & (1u64 << 0u64) != 0) by (bit_vector);
        assert(m.ibpb);
        assert(barrier(cpu, tr, w) && ibpb_at(cpu, tr, w));
        if p <= n {
            if eraps(cpu.cpuid) {
                assert(clears_rap(cpu, tr, w));
                assert(rap_cleared(cpu, tr, p, r));
            } else {
                lemma_dropped(cpu, tr, p, f, r);
            }
        } else if p > v {
            assert(ibpb_clears_types(cpu));
            assert(ibpb_between(cpu, tr, i, p));
            assert(types_cleared(cpu, tr, i, p));
        } else if p > n + 1 && !(m.bp_spec_reduce && e.bp_spec_reduce_set) {
            assert(m.ibpb_on_exit);
            lemma_guest_at2(tr, n, v, q);
            assert(ibpb_at(cpu, tr, q));
            if p > q {
                assert(ibpb_clears_types(cpu));
                assert(ibpb_between(cpu, tr, i, p));
                assert(types_cleared(cpu, tr, i, p));
            } else if eraps(cpu.cpuid) {
                assert(!rap_keeps(cpu, tr, p, r));
            } else {
                lemma_dropped(cpu, tr, p, f, r);
            }
        } else if p > n + 1 {
            assert(srso_shields(cpu, tr, i, p));
        }
    }
}

/// The last of the trampoline's quiet steps, `d`, end its steps after a #VMEXIT (`exit`).
proof fn lemma_exit_tail(
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    m: Mitigations,
    msr: bool,
    host: u64,
    child: bool,
)
    ensures
        ({
            let x = exit(a, b, c, d, m, msr, host, child);
            &&& d.len() <= x.len()
            &&& forall|k: int| 0 <= k < d.len() ==> #[trigger] x[x.len() - d.len() + k] == d[k]
        }),
{
    let x = exit(a, b, c, d, m, msr, host, child);
    let write = if msr {
        seq![PredStep::WrSpecCtrl { v: host }]
    } else {
        Seq::<PredStep>::empty()
    };
    let ibpb = if child && m.ibpb_on_exit {
        seq![PredStep::WrPredCmd { v: 1 }]
    } else {
        Seq::<PredStep>::empty()
    };
    let calls = if child {
        fill()
    } else {
        Seq::<PredStep>::empty()
    };
    let s = a + write + b + ibpb + c + calls;
    assert(x == s + d);
    assert forall|k: int| 0 <= k < d.len() implies #[trigger] x[x.len() - d.len() + k] == d[k] by {
        assert(x[s.len() + k] == d[k]);
    }
}

/// LFENCE is dispatch-serializing on a CPU that hv runs guests on, unless hv names the gap
/// (`Gaps::lfence`): the CPU says that it always is, or DE_CFG's LFENCE_SERIALIZE read back set.
pub proof fn lemma_lfence_serializes(cpu: PredCpu, e: Enumerated, m: Mitigations)
    requires
        runs(cpu, e, m),
        chosen(e, m),
        !(e.leaf8000_0021_eax & AMD_LFENCE_SERIALIZING == 0 && !e.lfence_set),
    ensures
        lfence_serializes(cpu),
{
    lemma_bits(e);
}

/// **LFENCE.** Where LFENCE is dispatch-serializing, the LFENCE that the trampoline runs after its
/// conditional steps, step `l` of its last quiet steps `d` (hv-intrinsics' `svm_enter`, on both
/// paths out of each), keeps hv's steps after the trampoline from executing before any step up to
/// it retires (`may_overlap`): neither a mitigation that a mispredicted check skipped nor the
/// fill's calls let hv's code run ahead, in a child's round or the root's. Otherwise hv names the
/// gap (`Gaps::lfence`).
pub proof fn lemma_lfence(
    cpu: PredCpu,
    e: Enumerated,
    m: Mitigations,
    value: SpecCtrl,
    g: u64,
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    host: Seq<PredStep>,
    child: bool,
    l: int,
    k: int,
    j: int,
)
    requires
        runs(cpu, e, m),
        chosen(e, m),
        round_wf(guest, a, b, c, d, host),
        !e.gaps_of(value).lfence,
        0 <= l < d.len(),
        d[l] == PredStep::Lfence,
        0 <= k <= hv_at(guest, a, b, c, d, m, value.msr, child) - d.len() + l,
        hv_at(guest, a, b, c, d, m, value.msr, child) <= j,
    ensures
        !may_overlap(cpu, trace(g, guest, a, b, c, d, m, value, host, child), k, j),
{
    let tr = trace(g, guest, a, b, c, d, m, value, host, child);
    let x = exit(a, b, c, d, m, value.msr, host_value(value), child);
    let n = guest.len() as int;
    let h = hv_at(guest, a, b, c, d, m, value.msr, child);
    let f = h - d.len() + l;
    lemma_trace(g, guest, a, b, c, d, m, value, host, child);
    lemma_round(g, guest, x, host);
    lemma_exit_tail(a, b, c, d, m, value.msr, host_value(value), child);
    lemma_lfence_serializes(cpu, e, m);
    if j < tr.len() {
        assert(h == n + 2 + x.len());
        assert(tr[f] == x[x.len() - d.len() + l]);
        assert(dispatch_serializing(cpu, tr, f));
    }
}

/// **The gaps.** Each claim's premise about what the CPU has is that hv names no gap, with hv's
/// IA32_SPEC_CTRL `value` (`Enumerated::gaps`): Automatic IBRS or IBRS, for `lemma_branch_target`;
/// IBPB, for `lemma_btc` and the claims across a partition change; IBPB that drops the predicted
/// branch types, for SRSO's claims; IBPB that clears the return predictions under ERAPS, for the
/// return and SRSO claims; VERW that clears what TSA reads, for `lemma_tsa`; and a
/// dispatch-serializing LFENCE, for `lemma_lfence`. SRSO's residual at the trampoline's IBPB stays
/// named on its own (`Enumerated::srso_window`).
pub proof fn lemma_gaps(cpu: PredCpu, e: Enumerated, m: Mitigations, value: SpecCtrl)
    requires
        runs(cpu, e, m),
        chosen(e, m),
    ensures
        ({
            let gaps = e.gaps_of(value);
            &&& !gaps.branch_target ==> value.msr && value.ibrs || e.leaf8000_0021_eax
                & AMD_AUTO_IBRS != 0 && e.auto_ibrs_set
            &&& !gaps.ibpb ==> e.leaf8000_0008_ebx & AMD_IBPB != 0
            &&& !gaps.ibpb && !gaps.ibpb_brtype ==> !(e.srso() && e.leaf8000_0008_ebx & AMD_IBPB
                != 0 && !e.ibpb_brtype())
            &&& !gaps.ibpb && !gaps.ibpb_ret ==> !(e.leaf8000_0021_eax & AMD_ERAPS != 0
                && e.leaf8000_0008_ebx & AMD_IBPB_RET == 0)
            &&& !gaps.tsa && !gaps.tsa_unknown ==> !(e.tsa() && e.family() != 0x19
                && e.leaf8000_0021_eax & AMD_VERW_CLEAR == 0) && !(e.tsa() && e.family() == 0x19)
            &&& !gaps.lfence ==> lfence_serializes(cpu)
        }),
{
    if !e.gaps_of(value).lfence {
        lemma_lfence_serializes(cpu, e, m);
    }
}

} // verus!
