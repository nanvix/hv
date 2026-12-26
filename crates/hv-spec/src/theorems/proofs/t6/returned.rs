// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T6 for what hv returns to child `p`'s VMM (`t6_returned`): a call on `p`'s behalf reads no
//! other partition's registers. Its validity, outputs, and failure statuses read the partitions,
//! the frames, the VPs' run pages, and `p`'s own VPs, which states that differ only in other
//! partitions' registers share.
use vstd::prelude::*;

use super::*;
use crate::hypercall::partition::property_valid;
use crate::hypercall::rep;

verus! {

/// States that agree for `p` have the same run pages.
proof fn lemma_agree_run_page(s1: State, s2: State, p: PartitionId, f: Frame)
    requires
        agree(s1, s2, p),
        agree(s2, s1, p),
    ensures
        s1.in_run_page(f) == s2.in_run_page(f),
{
    if s1.in_run_page(f) {
        let v = choose|v: VpRef| s1.has_vp(v) && #[trigger] s1.vp(v).run_page.contains(f);
        lemma_agree_vp(s1, s2, p, v);
        assert(s2.vp(v).run_page.contains(f));
    }
    if s2.in_run_page(f) {
        let v = choose|v: VpRef| s2.has_vp(v) && #[trigger] s2.vp(v).run_page.contains(f);
        lemma_agree_vp(s2, s1, p, v);
        assert(s1.vp(v).run_page.contains(f));
    }
}

/// A simple call that names `p` or one of its VPs, or creates a partition, returns alike in
/// states that agree for `p`.
proof fn lemma_call_returns_alike(s1: State, s2: State, p: PartitionId, call: Call)
    requires
        p != ROOT,
        agree(s1, s2, p),
        agree(s2, s1, p),
        forall|f: Frame| #[trigger] s1.in_run_page(f) == s2.in_run_page(f),
        names(call, p) || call is CreatePartition,
    ensures
        returns_alike(s1, s2, call),
{
    reveal(explains);
    reveal(unavailable);
    assert(s1.partitions.dom() == s2.partitions.dom());
    assert(s1.frames == s2.frames);
    assert(s1.platform == s2.platform);
    match call {
        Call::CreateVp { vp, .. }
        | Call::DeleteVp { vp }
        | Call::DispatchVp { vp, .. }
        | Call::GetVpState { vp, .. }
        | Call::SetVpState { vp, .. }
        | Call::SetVpCpuid { vp, .. }
        | Call::TranslateGva { vp, .. }
        | Call::AssertInterrupt { vp, .. } => {
            reveal(crate::hypercall::vp::init_applied);
            if s1.partitions.contains_key(p) {
                lemma_agree_part(s1, s2, p, p);
                if s1.has_vp(vp) {
                    lemma_agree_vp(s1, s2, p, vp);
                    if let Call::DispatchVp { vp, dirty, event, window, .. } = call {
                        crate::hypercall::vp::proofs::lemma_latched_valid_same(
                            s1,
                            s2,
                            vp,
                            dirty,
                            event,
                            window,
                        );
                    }
                }
            }
        },
        Call::Stats { scope } => {
            if let StatsScope::Vp { vp } = scope {
                if s1.partitions.contains_key(p) {
                    lemma_agree_part(s1, s2, p, p);
                }
            }
        },
        Call::AssertVirtualInterrupt { .. } => {
            if s1.partitions.contains_key(p) {
                lemma_agree_part(s1, s2, p, p);
                assert(s1.partitions[p].vps =~= s2.partitions[p].vps);
            }
        },
        Call::CreatePartition { .. } => {
            assert(s1.partitions.len() == s2.partitions.len());
        },
        _ => {
            reveal(property_valid);
            if s1.partitions.contains_key(p) {
                lemma_agree_part(s1, s2, p, p);
            }
        },
    }
}

/// A rep that names `p` returns alike in states that agree for `p`.
proof fn lemma_rep_returns_alike(s1: State, s2: State, p: PartitionId, r: Rep)
    requires
        p != ROOT,
        agree(s1, s2, p),
        agree(s2, s1, p),
        forall|f: Frame| #[trigger] s1.in_run_page(f) == s2.in_run_page(f),
        rep_names(r, p),
    ensures
        rep_returns_alike(s1, s2, r),
{
    reveal(rep_explains);
    assert(s1.frames == s2.frames);
    if s1.partitions.contains_key(p) {
        lemma_agree_part(s1, s2, p, p);
    }
    assert(rep::rep_valid(s1, r) == rep::rep_valid(s2, r));
    assert(rep::rep_valid(s1, r) ==> rep::rep_output(s1, r) == rep::rep_output(s2, r));
    assert forall|code: nat| #[trigger] rep_explains(s1, r, code) == rep_explains(s2, r, code) by {}
}

/// T6 holds for what hv returns to a child's VMM.
pub proof fn lemma_t6_returned(p: PartitionId, s1: State, s2: State)
    ensures
        t6_returned(p, s1, s2),
{
    if p != ROOT && erase_foreign_regs(s1, p) == erase_foreign_regs(s2, p) {
        lemma_erase_agree(s1, s2, p);
        lemma_erase_agree(s2, s1, p);
        assert forall|f: Frame| #[trigger] s1.in_run_page(f) == s2.in_run_page(f) by {
            lemma_agree_run_page(s1, s2, p, f);
        }
        assert forall|call: Call| #[trigger]
            returns_alike(s1, s2, call) || !(names(call, p) || call is CreatePartition) by {
            if names(call, p) || call is CreatePartition {
                lemma_call_returns_alike(s1, s2, p, call);
            }
        }
        assert forall|r: Rep| #[trigger] rep_returns_alike(s1, s2, r) || !rep_names(r, p) by {
            if rep_names(r, p) {
                lemma_rep_returns_alike(s1, s2, p, r);
            }
        }
    }
}

} // verus!
