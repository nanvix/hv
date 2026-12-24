// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::env::pool_moves;
use crate::hypercall::memory::map_large_valid;
use crate::hypercall::partition::{in_setup, property_valid};
use crate::hypercall::rep::rep_valid;
use crate::hypercall::vp::{idle_child_vp, run_page_valid};
use crate::hypercall::{explains, rep_explains, valid};

verus! {

/// The status of `p` that isn't a child in setup.
spec fn setup_code(s: State, p: PartitionId) -> nat {
    if !s.is_child(p) {
        status::INVALID_PARTITION_ID.0 as nat
    } else {
        status::INVALID_PARTITION_STATE.0 as nat
    }
}

/// The status of `v` that isn't an idle VP of a child.
spec fn idle_code(s: State, v: VpRef) -> nat {
    if !s.is_child(v.partition) {
        status::INVALID_PARTITION_ID.0 as nat
    } else if !s.has_vp(v) {
        status::INVALID_VP_INDEX.0 as nat
    } else {
        status::INVALID_VP_STATE.0 as nat
    }
}

/// The status of frame `f` that can't leave the root's hands.
spec fn frame_code(s: State, f: Frame) -> nat {
    if !root_ram(s, f) {
        status::ACCESS_DENIED.0 as nat
    } else {
        status::OBJECT_IN_USE.0 as nat
    }
}

proof fn lemma_setup(s: State, p: PartitionId)
    requires
        !in_setup(s, p),
    ensures
        not_in_setup(s, p, setup_code(s, p)),
{
}

proof fn lemma_idle(s: State, v: VpRef)
    requires
        !idle_child_vp(s, v),
    ensures
        not_idle_child_vp(s, v, idle_code(s, v)),
{
}

/// A frame that can't be a run page or move from the root has a status that says why.
proof fn lemma_frame(s: State, f: Frame)
    requires
        !(s.frames.contains_key(f) && s.frames[f] is Root && !s.in_run_page(f)),
    ensures
        frame_unusable(s, f, frame_code(s, f)),
{
}

/// The status that explains the invalid large map rep of guest page `g` of child `p`.
proof fn lemma_map_large(s: State, p: PartitionId, g: Gfn, f: Frame, perms: Perms) -> (code: nat)
    requires
        s.is_child(p),
        !map_large_valid(s, p, g, f, perms),
    ensures
        map_large_explains(s, p, g, f, perms, code),
{
    if !(perms.wf() && g % LARGE_PAGE_FRAMES == 0 && f % LARGE_PAGE_FRAMES == 0 && g
        + LARGE_PAGE_FRAMES <= max_gfn()) {
        status::INVALID_PARAMETER.0 as nat
    } else if exists|x: Gfn| #[trigger] s.aspace(p).contains_key(x) && in_page(g, x) {
        status::OBJECT_IN_USE.0 as nat
    } else {
        let h = choose|h: Frame| #[trigger]
            in_page(f, h) && !(s.frames.contains_key(h) && s.frames[h] is Root && !s.in_run_page(
                h,
            ));
        lemma_frame(s, h);
        frame_code(s, h)
    }
}

/// The status that explains the invalid partition call `call`.
proof fn lemma_partition(s: State, call: Call) -> (code: nat)
    requires
        !valid(s, call),
        call is CreatePartition || call is DeletePartition || call is GetProperty
            || call is SetProperty || call is SetMsrPolicy || call is SetHypercallPolicy
            || call is FinalizePartition,
    ensures
        partition_explains(s, call, code),
{
    reveal(property_valid);
    match call {
        Call::CreatePartition { apic } => if apic && !s.platform.apic {
            status::INVALID_PARAMETER.0 as nat
        } else {
            status::NO_RESOURCES.0 as nat
        },
        Call::DeletePartition { partition } => if !s.is_child(partition) {
            status::INVALID_PARTITION_ID.0 as nat
        } else {
            status::OBJECT_IN_USE.0 as nat
        },
        Call::GetProperty { partition, prop: _ } => if !s.partitions.contains_key(partition) {
            status::INVALID_PARTITION_ID.0 as nat
        } else {
            status::UNKNOWN_PROPERTY.0 as nat
        },
        Call::SetProperty { partition, prop, value: _ } => if !in_setup(s, partition) {
            lemma_setup(s, partition);
            setup_code(s, partition)
        } else if prop == property::APIC_FREQUENCY.0 as nat && !s.partitions[partition].apic {
            status::FEATURE_UNAVAILABLE.0 as nat
        } else if prop == property::APIC_FREQUENCY.0 as nat
            && !s.partitions[partition].vps.is_empty() {
            status::OBJECT_IN_USE.0 as nat
        } else if prop == property::TSC_OFFSET.0 as nat || prop
            == property::APIC_FREQUENCY.0 as nat {
            status::PROPERTY_VALUE_OUT_OF_RANGE.0 as nat
        } else {
            status::UNKNOWN_PROPERTY.0 as nat
        },
        Call::SetMsrPolicy { partition, msrs: _ }
        | Call::SetHypercallPolicy { partition, codes: _ }
        | Call::FinalizePartition { partition } => if !in_setup(s, partition) {
            lemma_setup(s, partition);
            setup_code(s, partition)
        } else {
            status::INVALID_PARAMETER.0 as nat
        },
        _ => 0,
    }
}

/// The status that explains the invalid VP or policy call `call`.
proof fn lemma_vp(s: State, call: Call) -> (code: nat)
    requires
        !valid(s, call),
        !(call is CreatePartition || call is DeletePartition || call is GetProperty
            || call is SetProperty || call is SetMsrPolicy || call is SetHypercallPolicy
            || call is FinalizePartition || call is GetSupportedCpuid || call is LogRead
            || call is Stats),
    ensures
        vp_explains(s, call, code),
{
    match call {
        Call::CreateVp { vp: v, run_page } => if !in_setup(s, v.partition) {
            lemma_setup(s, v.partition);
            setup_code(s, v.partition)
        } else if v.index >= max_vps() {
            status::INVALID_VP_INDEX.0 as nat
        } else if s.has_vp(v) {
            status::OBJECT_IN_USE.0 as nat
        } else {
            assert(!run_page_valid(s, run_page));
            let f = choose|f: Frame| #[trigger]
                run_page.contains(f) && !(s.frames.contains_key(f) && s.frames[f] is Root
                    && !s.in_run_page(f));
            lemma_frame(s, f);
            frame_code(s, f)
        },
        Call::DispatchVp { vp: v, dirty: _, event, inputs_wf, .. } => if !idle_child_vp(s, v) {
            lemma_idle(s, v);
            idle_code(s, v)
        } else if !inputs_wf {
            status::INVALID_PARAMETER.0 as nat
        } else if !(s.partitions[v.partition].phase is Finalized) {
            status::INVALID_PARTITION_STATE.0 as nat
        } else if s.vp(v).activity is Shutdown {
            status::INVALID_VP_STATE.0 as nat
        } else if !event_valid(event) {
            status::INVALID_PARAMETER.0 as nat
        } else {
            status::INVALID_REGISTER_VALUE.0 as nat
        },
        Call::SetVpState { vp: v, regs: _, activity: _ } => if !idle_child_vp(s, v) {
            lemma_idle(s, v);
            idle_code(s, v)
        } else {
            status::INVALID_REGISTER_VALUE.0 as nat
        },
        Call::SetVpCpuid { vp: v, entries } => if !in_setup(s, v.partition) {
            lemma_setup(s, v.partition);
            setup_code(s, v.partition)
        } else if !s.has_vp(v) {
            status::INVALID_VP_INDEX.0 as nat
        } else if exists|k: CpuidKey| #[trigger]
            entries.contains_key(k) && !cpuid_allowed_in(
                s.partitions[v.partition].apic,
                k,
                entries[k],
            ) {
            let k = choose|k: CpuidKey| #[trigger]
                entries.contains_key(k) && !cpuid_allowed_in(
                    s.partitions[v.partition].apic,
                    k,
                    entries[k],
                );
            cpuid_status(k).0 as nat
        } else {
            status::CPUID_XSAVE_FEATURE_VALIDATION_ERROR.0 as nat
        },
        Call::DeleteVp { vp: v } => {
            lemma_idle(s, v);
            idle_code(s, v)
        },
        Call::GetVpState { vp: v, ids: _, dirty: _ } => {
            lemma_idle(s, v);
            idle_code(s, v)
        },
        Call::TranslateGva { vp: v, .. } => {
            lemma_idle(s, v);
            idle_code(s, v)
        },
        Call::AssertInterrupt { vp: v, .. } => if !s.is_child(v.partition) {
            status::INVALID_PARTITION_ID.0 as nat
        } else if !s.has_vp(v) {
            status::INVALID_VP_INDEX.0 as nat
        } else {
            status::INVALID_PARAMETER.0 as nat
        },
        Call::AssertVirtualInterrupt { partition, .. } => if !s.is_child(partition) {
            status::INVALID_PARTITION_ID.0 as nat
        } else if !s.partitions[partition].apic {
            status::FEATURE_UNAVAILABLE.0 as nat
        } else {
            status::INVALID_PARAMETER.0 as nat
        },
        _ => 0,
    }
}

/// A status explains a simple call only if the call is invalid, and every invalid call has a
/// status that explains it, so hv can always fail it.
pub proof fn lemma_explains(s: State, call: Call)
    ensures
        forall|code: nat| #[trigger] explains(s, call, code) ==> !valid(s, call),
        !valid(s, call) ==> exists|code: nat| #[trigger] explains(s, call, code),
{
    reveal(explains);
    reveal(property_valid);
    if !valid(s, call) {
        let code = match call {
            Call::Stats { scope } => match scope {
                StatsScope::Vp { vp: v } => if !s.is_child(v.partition) {
                    status::INVALID_PARTITION_ID.0 as nat
                } else {
                    status::INVALID_VP_INDEX.0 as nat
                },
                _ => status::INVALID_PARTITION_ID.0 as nat,
            },
            Call::CreatePartition { .. } => lemma_partition(s, call),
            Call::DeletePartition { .. } => lemma_partition(s, call),
            Call::GetProperty { .. } => lemma_partition(s, call),
            Call::SetProperty { .. } => lemma_partition(s, call),
            Call::SetMsrPolicy { .. } => lemma_partition(s, call),
            Call::SetHypercallPolicy { .. } => lemma_partition(s, call),
            Call::FinalizePartition { .. } => lemma_partition(s, call),
            _ => lemma_vp(s, call),
        };
        assert(explains(s, call, code));
    }
}

/// A status explains a rep only if the rep is invalid, and every invalid rep has a status that
/// explains it.
pub proof fn lemma_rep_explains(s: State, r: Rep)
    ensures
        forall|code: nat| #[trigger] rep_explains(s, r, code) ==> !rep_valid(s, r),
        !rep_valid(s, r) ==> exists|code: nat| #[trigger] rep_explains(s, r, code),
{
    reveal(rep_explains);
    if !rep_valid(s, r) {
        let code = match r {
            Rep::Deposit { frame } => {
                lemma_frame(s, frame);
                frame_code(s, frame)
            },
            Rep::Withdraw => status::NO_RESOURCES.0 as nat,
            Rep::MapGpa { partition, gfn, frame, perms, large } => if !s.is_child(partition) {
                status::INVALID_PARTITION_ID.0 as nat
            } else if large {
                lemma_map_large(s, partition, gfn, frame, perms)
            } else if !(perms.wf() && gfn < max_gfn()) {
                status::INVALID_PARAMETER.0 as nat
            } else if s.aspace(partition).contains_key(gfn) {
                status::OBJECT_IN_USE.0 as nat
            } else {
                lemma_frame(s, frame);
                frame_code(s, frame)
            },
            Rep::UnmapGpa { partition, .. } | Rep::ProtectGpa { partition, .. } => if !s.is_child(
                partition,
            ) {
                status::INVALID_PARTITION_ID.0 as nat
            } else {
                status::INVALID_PARAMETER.0 as nat
            },
            _ => status::INVALID_PARTITION_ID.0 as nat,
        };
        assert(rep_explains(s, r, code));
    }
}

/// Pool moves leave a frame's status as it was: a frame that they change is a pool frame before
/// and after, so neither root RAM nor in use.
proof fn lemma_pool_moves_frame(a: State, b: State, f: Frame)
    requires
        pool_moves(a, b),
    ensures
        root_ram(a, f) == root_ram(b, f),
        in_use(a, f) == in_use(b, f),
{
    if b.frames.contains_key(f) && b.frames[f] != a.frames[f] {
        assert(a.frames[f] is HvPool && b.frames[f] is HvPool);
    }
}

/// Pool moves, which hv's handlers make as they run, change no call's status: the statuses look
/// at frames only through root RAM and frames in use, which pool frames never are.
pub proof fn lemma_explains_pool_moves(a: State, b: State, call: Call, code: nat)
    requires
        pool_moves(a, b),
    ensures
        explains(a, call, code) == explains(b, call, code),
{
    reveal(explains);
    // DispatchVp's latched state reads the VP and its partition, which pool moves keep.
    if let Call::DispatchVp { vp, dirty, event, window, .. } = call {
        crate::hypercall::vp::proofs::lemma_latched_valid_same(a, b, vp, dirty, event, window);
    }
    assert forall|f: Frame| #[trigger] frame_unusable(a, f, code) == frame_unusable(b, f, code) by {
        lemma_pool_moves_frame(a, b, f);
    }
}

/// Pool moves change no rep's status but a withdraw rep's, which depends on the free pool frames.
pub proof fn lemma_rep_explains_pool_moves(a: State, b: State, r: Rep, code: nat)
    requires
        pool_moves(a, b),
        !(r is Withdraw),
    ensures
        rep_explains(a, r, code) == rep_explains(b, r, code),
{
    reveal(rep_explains);
    assert forall|f: Frame|
        #![trigger frame_unusable(a, f, code)]
        #![trigger frame_unusable(b, f, code)]
        frame_unusable(a, f, code) == frame_unusable(b, f, code) by {
        lemma_pool_moves_frame(a, b, f);
    }
}

} // verus!
