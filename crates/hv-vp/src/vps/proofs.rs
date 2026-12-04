// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::prim::Frame;
use hv_spec::state::CpuidKey;

use super::policy::Limits;
use super::regs::spec::{agrees, lemma_agrees, value};
use super::spec::{below, distinct, frame_set, has_frame};
use super::xsave::spec::{lemma_table_ok, table_ok};
use super::*;
use crate::directory::spec::key;

verus! {

/// Four distinct frames make a set of four.
pub proof fn lemma_frame_set_len(f: [u64; 4])
    requires
        distinct(f),
    ensures
        frame_set(f).finite(),
        frame_set(f).len() == 4,
{
    let s0 = Set::<Frame>::empty();
    let s1 = s0.insert(f[0] as nat);
    let s2 = s1.insert(f[1] as nat);
    let s3 = s2.insert(f[2] as nat);
    let s4 = s3.insert(f[3] as nat);
    assert(frame_set(f) =~= s4);
    assert(!s1.contains(f[1] as nat));
    assert(!s2.contains(f[2] as nat));
    assert(!s3.contains(f[3] as nat));
}

/// Distinct VPs have distinct slot keys.
pub proof fn lemma_key(p: nat, i: nat, q: nat, j: nat)
    requires
        i < MAX_VPS,
        j < MAX_VPS,
        key(p, i) == key(q, j),
    ensures
        p == q,
        i == j,
{
}

/// The slot keys of partition `p`'s VPs are those from `key(p, 0)` on, below the next
/// partition's.
pub proof fn lemma_key_range(p: nat, i: nat, n: nat)
    requires
        i < MAX_VPS,
    ensures
        key(p, i) == key(p, 0) + i,
        p < n ==> key(p, i) < n * MAX_VPS,
{
}

/// A page number below 2^40 that isn't 0 makes a physical address that a slot word can hold.
pub proof fn lemma_address(f: u64)
    requires
        0 < f < 0x100_0000_0000,
    ensures
        f << 12 != 0,
        (f << 12) & !0x000f_ffff_ffff_f000u64 == 0,
{
    assert(0 < f < 0x100_0000_0000 ==> f << 12 != 0 && (f << 12) & !0x000f_ffff_ffff_f000u64 == 0)
        by (bit_vector);
}

/// What the invariant says of a claimed record doesn't depend on the record's limits: its
/// agreement with the VP's view, and its CPUID table.
pub proof fn lemma_limits_kept<B: ControlBlock>(rec: Record<B>, limits: Limits)
    ensures
        forall|vp: Vp, features: u64| #[trigger]
            agrees(vp, features, Record { limits, ..rec }) == agrees(vp, features, rec),
        forall|cpuid: Map<CpuidKey, (nat, nat, nat, nat)>| #[trigger]
            table_ok(cpuid, Record { limits, ..rec }) == table_ok(cpuid, rec),
{
    let new = Record { limits, ..rec };
    assert forall|n: nat| #[trigger] value(new, n) == value(rec, n) by {}
    assert forall|vp: Vp, features: u64| #[trigger]
        agrees(vp, features, new) == agrees(vp, features, rec) by {
        lemma_agrees(vp, features, rec);
        lemma_agrees(vp, features, new);
    }
    assert forall|cpuid: Map<CpuidKey, (nat, nat, nat, nat)>| #[trigger]
        table_ok(cpuid, new) == table_ok(cpuid, rec) by {
        lemma_table_ok(cpuid, rec);
        lemma_table_ok(cpuid, new);
    }
}

impl<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> Children<B, M> {
    /// The frames of partition `p`'s VPs below index `i + 1` are those below `i` and, if VP `i`
    /// exists, its four frames, which no VP below `i` has.
    pub(super) proof fn lemma_frames_below(t: Self, p: nat, i: nat)
        requires
            t.inv(),
            p < t.phases@.len(),
            i < MAX_VPS,
            below(t.owners_of(p), i).finite(),
        ensures
            below(t.owners_of(p), i + 1).finite(),
            below(t.owners_of(p), i + 1).len() == below(t.owners_of(p), i).len() + if t.present(
                p,
                i,
            ) {
                VP_FRAMES as nat
            } else {
                0
            },
    {
        let owners = t.owners_of(p);
        let (lower, upper) = (below(owners, i), below(owners, i + 1));
        assert(t.part_wf(p));
        if t.present(p, i) {
            assert(t.entry_wf(p, i));
            let fr = t.entry(p, i).frames;
            let mine = frame_set(fr);
            assert forall|f: Frame| #[trigger] upper.contains(f) == (lower + mine).contains(f) by {
                if upper.contains(f) && !lower.contains(f) {
                    assert(t.owned_frame(p, f));
                }
                if mine.contains(f) {
                    assert(has_frame(fr, f));
                }
            }
            assert(upper =~= lower + mine);
            assert(lower.disjoint(mine));
            lemma_frame_set_len(fr);
            vstd::set_lib::lemma_set_disjoint_lens(lower, mine);
        } else {
            assert forall|f: Frame| #[trigger] upper.contains(f) == lower.contains(f) by {
                if upper.contains(f) {
                    assert(t.owned_frame(p, f));
                }
            }
            assert(upper =~= lower);
        }
    }

    /// Partition `q`'s part of the invariant depends only on its view, metadata, entries, and
    /// phase, on the CPUs, and on which of its VPs the lock holder holds.
    pub(super) proof fn lemma_part_frame(before: Self, after: Self, q: nat)
        requires
            before.part_wf(q),
            after.phases@.len() == before.phases@.len(),
            q < before.phases@.len() ==> after.phases@[q as int] == before.phases@[q as int],
            after.directory.cpus() == before.directory.cpus(),
            forall|i: nat|
                q < before.phases@.len() && i < MAX_VPS ==> #[trigger] after.entries@[key(
                    q,
                    i,
                ) as int] == before.entries@[key(q, i) as int],
            after.vps_of(q) == before.vps_of(q),
            after.owners_of(q) == before.owners_of(q),
            forall|i: nat| #[trigger] after.holds_vp(q, i) == before.holds_vp(q, i),
        ensures
            after.part_wf(q),
    {
        assert forall|i: nat|
            #![trigger after.vps_of(q).contains_key(i)]
            #![trigger after.present(q, i)]
            after.vps_of(q).contains_key(i) == after.present(q, i) by {
            assert(before.vps_of(q).contains_key(i) == before.present(q, i));
            if q < before.phases@.len() && i < MAX_VPS {
                assert(after.entries@[key(q, i) as int] == before.entries@[key(q, i) as int]);
            }
        }
        assert forall|i: nat| #[trigger] after.present(q, i) implies after.entry_wf(q, i) by {
            assert(after.entries@[key(q, i) as int] == before.entries@[key(q, i) as int]);
            assert(before.present(q, i));
            assert(before.entry_wf(q, i));
            assert(after.holds_vp(q, i) == before.holds_vp(q, i));
        }
        assert forall|f: Frame| #[trigger]
            after.owners_of(q).contains_key(f) implies after.owned_frame(q, f) by {
            assert(before.owned_frame(q, f));
            let i = before.owners_of(q)[f];
            assert(before.present(q, i));
            assert(after.entries@[key(q, i) as int] == before.entries@[key(q, i) as int]);
        }
    }

    /// The parts of the invariant of the partitions but `p` hold after a change to `p`'s view,
    /// metadata, entries, and phase alone.
    pub(super) proof fn lemma_others(before: Self, after: Self, p: nat)
        requires
            before.inv(),
            after.phases@.len() == before.phases@.len(),
            forall|q: int|
                0 <= q < before.phases@.len() && q != p ==> #[trigger] after.phases@[q]
                    == before.phases@[q],
            after.directory.cpus() == before.directory.cpus(),
            after.entries@.len() == before.entries@.len(),
            forall|k: int|
                0 <= k < before.entries@.len() && !(key(p, 0) <= k < key(p, 0) + MAX_VPS)
                    ==> #[trigger] after.entries@[k] == before.entries@[k],
            forall|q: nat| q != p ==> #[trigger] after.vps_of(q) == before.vps_of(q),
            forall|q: nat| q != p ==> #[trigger] after.owners_of(q) == before.owners_of(q),
            forall|q: nat, i: nat|
                q != p ==> #[trigger] after.holds_vp(q, i) == before.holds_vp(q, i),
        ensures
            forall|q: nat| q != p ==> #[trigger] after.part_wf(q),
    {
        assert forall|q: nat| q != p implies #[trigger] after.part_wf(q) by {
            assert(before.part_wf(q));
            assert forall|i: nat|
                q < before.phases@.len() && i < MAX_VPS implies #[trigger] after.entries@[key(
                q,
                i,
            ) as int] == before.entries@[key(q, i) as int] by {
                lemma_key_range(q, i, before.phases@.len());
                lemma_key_range(p, 0, before.phases@.len());
            }
            if q < before.phases@.len() {
                assert(after.phases@[q as int] == before.phases@[q as int]);
            }
            Self::lemma_part_frame(before, after, q);
        }
    }

    /// The high-water marks still bound the VPs' slots after a change that keeps them and the
    /// partition slots, and adds no VP.
    pub(super) proof fn lemma_bounds_kept(before: Self, after: Self)
        requires
            before.bounds_wf(),
            after.phases@.len() == before.phases@.len(),
            after.tops@ == before.tops@,
            after.ptop == before.ptop,
            forall|p: nat, i: nat| #[trigger] after.present(p, i) ==> before.present(p, i),
        ensures
            after.bounds_wf(),
    {
    }

    /// The high-water marks bound the VPs' slots after VP `i` of partition `p` gets an entry, once
    /// they cover its slot.
    pub(super) proof fn lemma_bounds_grown(before: Self, after: Self, p: nat, i: nat)
        requires
            before.bounds_wf(),
            after.phases@.len() == before.phases@.len(),
            after.entries@.len() == before.entries@.len(),
            forall|k: int| k != key(p, i) ==> #[trigger] after.entries@[k] == before.entries@[k],
            after.tops@.len() == before.tops@.len(),
            forall|q: int| q != p ==> #[trigger] after.tops@[q] == before.tops@[q],
            before.tops@[p as int] <= after.tops@[p as int] <= MAX_VPS,
            i < after.tops@[p as int],
            before.ptop <= after.ptop <= after.phases@.len(),
            p < after.ptop,
        ensures
            after.bounds_wf(),
    {
        assert forall|q: nat, j: nat| #[trigger] after.present(q, j) implies q < after.ptop && j
            < after.tops@[q as int] by {
            if key(q, j) == key(p, i) {
                lemma_key(q, j, p, i);
            } else {
                assert(after.entries@[key(q, j) as int] == before.entries@[key(q, j) as int]);
                assert(before.present(q, j));
            }
        }
    }
}

} // verus!
