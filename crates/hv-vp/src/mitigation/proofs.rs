// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The mitigations gate's lemmas against model 11 (`svm::predict`), for a guest's run on an AMD
//! CPU with the mitigations that hv picks for it (`spec::chosen`, `spec::runs`), and hv's steps
//! after it (`spec::round`): the round's structure, which the gate's claims build on.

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
    let (x, y) = (e.leaf8000_0008_ebx, e.leaf8000_0021_eax);
    assert(((x as u64) & (1u64 << 12u64) != 0) == (x & 0x1000u32 != 0)) by (bit_vector);
    assert(((x as u64) & (1u64 << 14u64) != 0) == (x & 0x4000u32 != 0)) by (bit_vector);
    assert(((x as u64) & (1u64 << 29u64) != 0) == (x & 0x2000_0000u32 != 0)) by (bit_vector);
    assert(((x as u64) & (1u64 << 30u64) != 0) == (x & 0x4000_0000u32 != 0)) by (bit_vector);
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

} // verus!
