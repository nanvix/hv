// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_abi_verus::policy::{
    HYPERCALL_PAGE_MSRS, MSR_GUEST_OS_ID, MSR_HYPERCALL, MSR_REFERENCE_TSC, MSR_TIME_REF_COUNT,
    REFERENCE_TIME_MSRS,
};
use hv_hwspec::lapic::mode::power_up;
use hv_hwspec::lapic::timer::count_power_up;
use hv_partition::ports::spec::{keeps_page_of, keeps_tsc_page_of};
use hv_spec::abi::apic::{APIC_DFR, APIC_LDR, defaults, stored, x2apic};
use hv_spec::abi::reg;
use hv_spec::hypercall::InterruptKind;
use hv_spec::hypercall::fast_path::{msrs as fast_path_msrs, page_msrs};
use hv_spec::hypercall::interrupt::{addressed, fits, named};
use hv_spec::hypercall::partition::default_msrs;
use hv_spec::hypercall::partition::proofs::lemma_default_msrs_hypervisor;
use hv_spec::prim::{Frame, RegId, VpIndex};
use hv_spec::state::{CpuidKey, Partition};
use hv_vlapic::regs::VERSION;
use hv_vlapic::vlapic::Destination;

use super::policy::Limits;
use super::regs::spec::{agrees, lemma_agrees, value};
use super::spec::{
    agrees_side, below, distinct, frame_set, has_frame, parks_parkable, side_view, side_wf,
};
use super::xsave::spec::{lemma_table_ok, table_ok};
use super::*;
use crate::apic::regs::setup;
use crate::apic::regs::spec::{reads_side, side_name, side_regs};
use crate::apic::send::{Sender, spec::owned_fixed};
use crate::apic::view_of;
use crate::directory::spec::key;

verus! {

/// A fixed receipt on a claimed setup side refines the VP's existing view, even when its
/// registers still omit APIC power-up values. No PIC events live on that side.
pub(super) proof fn lemma_setup_fixed(
    vp: Vp,
    target: VpRef,
    first: Local,
    last: Local,
    vector: u8,
    level: bool,
    took: Option<crate::apic::Activity>,
) -> (receipt: Receipt)
    requires
        vector >= 16,
        crate::apic::tied(first),
        ({
            let b = view_of(Some(first))->Some_0;
            &&& reads_side(vp.regs, b)
            &&& vp.events == b.events && vp.activity == b.activity
            &&& owned_fixed(
                b,
                view_of(Some(last))->Some_0,
                target,
                Sender::Vmm,
                vector,
                level,
                took,
            )
        }),
    ensures
        hv_spec::env::fixed_receipt(vp, vector, level, receipt),
        (took is None) == (receipt is Dropped),
        took matches Some(a) ==> crate::apic::activity_view(a) == vp.activity,
        ({
            let a = view_of(Some(last))->Some_0;
            let event = Event { source: IrqSource::Vmm, vector: vector as nat };
            let after = hv_spec::env::received(vp, target, event, receipt);
            &&& reads_side(after.regs, a)
            &&& after.events == a.events && after.activity == a.activity
            &&& after.activity == vp.activity
            &&& forall|id: RegId|
                #![trigger after.regs.contains_key(id)]
                #![trigger vp.regs.contains_key(id)]
                !side_name(id) ==> after.regs.contains_key(id) == vp.regs.contains_key(id) && (
                vp.regs.contains_key(id) ==> after.regs[id] == vp.regs[id])
        }),
{
    broadcast use vstd::set_lib::range_set_properties;

    let b = view_of(Some(first))->Some_0;
    let a = view_of(Some(last))->Some_0;
    first.vlapic.lemma_wf();
    first.vlapic.lemma_ids();
    crate::apic::state::model::lemma_apic_of(vp, b);
    assert(hv_spec::abi::apic::vlapic_events(vp.events) =~= b.events);
    assert(vp.events.filter(|e: Event| e.source is Pic) =~= Set::<Event>::empty());
    crate::apic::send::proofs::lemma_owned_fixed(vp, target, b, a, vector, level, took);
    if took is Some {
        let r = Receipt::Fixed { apic: a.apic };
        let e = Event { source: IrqSource::Vmm, vector: vector as nat };
        let after = hv_spec::env::received(vp, target, e, r);
        assert(a.apic.x2apic_id == b.apic.x2apic_id);
        assert(after.regs =~= side_regs(vp.regs, a));
        crate::apic::regs::fold::lemma_side_regs(vp.regs, a);
        crate::apic::state::model::lemma_holds_reads(after.regs, a);
        r
    } else {
        Receipt::Dropped
    }
}

/// The VMM destination match on one APIC side agrees with membership in hv-spec's named set.
/// Only the addressing registers matter, not the VP's events or software enable.
pub proof fn lemma_interrupt_destination(
    part: Partition,
    i: VpIndex,
    l: LocalView,
    kind: InterruptKind,
    dest: u64,
    logical: bool,
)
    requires
        part.vps.contains_key(i),
        reads_side(part.vps[i].regs, l),
        l.apic.xapic_id == l.apic.x2apic_id as u8,
    ensures
        ({
            let d = if kind is Lint {
                Destination::Pin(dest)
            } else if logical {
                Destination::Logical(dest)
            } else {
                Destination::Physical(dest)
            };
            d.names(l.base, l.apic) == named(part, kind, dest, logical).contains(i)
        }),
{
    let v = part.vps[i];
    reveal(addressed);
    assert(stored(APIC_LDR) && stored(APIC_DFR));
    if x2apic(v.regs) && fits(dest, true) {
        hv_spec::hypercall::interrupt::proofs::lemma_icr(dest, logical, true);
    }
}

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

/// The hypercall page's MSRs (hv-spec's `fast_path::page_msrs`): the guest OS ID and the hypercall
/// MSR.
pub proof fn lemma_page_msrs()
    ensures
        page_msrs() == set![MSR_GUEST_OS_ID as nat, MSR_HYPERCALL as nat],
{
    let page = HYPERCALL_PAGE_MSRS@.map_values(|m: u32| m as nat);
    page.to_set_ensures();
    assert(page[0] == MSR_GUEST_OS_ID as nat && page[1] == MSR_HYPERCALL as nat);
    assert forall|m: nat| page_msrs().contains(m) implies m == MSR_GUEST_OS_ID as nat || m
        == MSR_HYPERCALL as nat by {
        let i = choose|i: int| 0 <= i < page.len() && page[i] == m;
        assert(i == 0 || i == 1);
    }
    assert(page_msrs() =~= set![MSR_GUEST_OS_ID as nat, MSR_HYPERCALL as nat]);
}

/// hv doesn't keep the hypercall page of a child whose VMM set no MSR policy: the default policy
/// holds none of the hypervisor range's MSRs.
pub proof fn lemma_default_keeps_no_page()
    ensures
        !keeps_page_of(None),
{
    lemma_default_msrs_hypervisor();
    lemma_page_msrs();
    assert(page_msrs().contains(MSR_GUEST_OS_ID as nat));
    assert(!default_msrs().contains(MSR_GUEST_OS_ID as nat));
}

/// Reference time's MSRs, fast path 4's (hv-spec's `fast_path::msrs`): the reference counter and
/// the reference TSC MSR.
pub proof fn lemma_tsc_page_msrs()
    ensures
        fast_path_msrs(4) == set![MSR_TIME_REF_COUNT as nat, MSR_REFERENCE_TSC as nat],
{
    let time = REFERENCE_TIME_MSRS@.map_values(|m: u32| m as nat);
    time.to_set_ensures();
    assert(time[0] == MSR_TIME_REF_COUNT as nat && time[1] == MSR_REFERENCE_TSC as nat);
    assert forall|m: nat| fast_path_msrs(4).contains(m) implies m == MSR_TIME_REF_COUNT as nat || m
        == MSR_REFERENCE_TSC as nat by {
        let i = choose|i: int| 0 <= i < time.len() && time[i] == m;
        assert(i == 0 || i == 1);
    }
    assert(fast_path_msrs(4) =~= set![MSR_TIME_REF_COUNT as nat, MSR_REFERENCE_TSC as nat]);
}

/// hv doesn't keep the reference TSC page of a child whose VMM set no MSR policy: the default
/// policy holds none of the hypervisor range's MSRs.
pub proof fn lemma_default_keeps_no_tsc_page()
    ensures
        !keeps_tsc_page_of(None),
{
    lemma_default_msrs_hypervisor();
    lemma_tsc_page_msrs();
    assert(fast_path_msrs(4).contains(MSR_TIME_REF_COUNT as nat));
    assert(!default_msrs().contains(MSR_TIME_REF_COUNT as nat));
}

/// `agrees` and `table_ok` don't read a record's limits, which the invariant ties to its entry's
/// on their own.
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

/// `Record::parkable` doesn't read a record's APIC side, which the port keeps there in setup and
/// FinalizePartition moves out of the record into the VP's slot, so `M` deems a record parked with
/// any side when it does with its own (`spec::parks_parkable`).
pub proof fn lemma_side_moved<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>(
    rec: Record<B>,
    side: Option<Local>,
)
    requires
        parks_parkable::<B, M>(),
    ensures
        forall|k: nat, t: nat| #[trigger]
            M::parked(k, t, Record { side, ..rec }) == M::parked(k, t, rec),
{
    reveal(parks_parkable);
}

/// `M` deems `rec` parked under a tag exactly when it's parkable under it
/// (`Record::parked_under`), which `spec::parks_parkable` keeps opaque.
pub proof fn lemma_parked<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>(rec: Record<B>)
    requires
        parks_parkable::<B, M>(),
    ensures
        forall|k: nat, t: nat| #[trigger]
            M::parked(k, t, rec) == rec.parked_under::<M>(M::caps(), k, t),
{
    reveal(parks_parkable);
}

/// `agrees` and `table_ok` don't read a record's APIC side either.
pub proof fn lemma_side_agrees<B: ControlBlock>(rec: Record<B>, side: Option<Local>)
    ensures
        forall|vp: Vp, features: u64| #[trigger]
            agrees(vp, features, Record { side, ..rec }) == agrees(vp, features, rec),
        forall|cpuid: Map<CpuidKey, (nat, nat, nat, nat)>| #[trigger]
            table_ok(cpuid, Record { side, ..rec }) == table_ok(cpuid, rec),
{
    let new = Record { side, ..rec };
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

/// An APIC side `m` with side `l`'s vLAPIC registers, NMI, events, and latches is tied as `l` is,
/// with its events sourced as `l`'s are (`spec::side_wf`).
pub proof fn lemma_side_wf_kept(l: Local, m: Local, apic: bool, p: nat)
    requires
        side_wf(Some(l), apic, p),
        m.vlapic@.1 == l.vlapic@.1,
        m.count@ == l.count@ && m.rate == l.rate,
        m.nmi == l.nmi,
        m.events@ == l.events@,
        m.init == l.init,
        m.sipi == l.sipi,
    ensures
        side_wf(Some(m), apic, p),
{
    reveal(side_wf);
}

/// A new stage B VP's view, VP `index`'s, holds its APIC side at power-up (`spec::side_view`):
/// CreateVp's registers (hv-spec's `abi::apic::defaults`), and active.
pub proof fn lemma_view_created(index: u32, l: Local)
    requires
        l.vlapic@.0 == 0xfee0_0800 | if index == 0 {
            0x100u64
        } else {
            0
        },
        l.vlapic@.1 == power_up(index, VERSION),
        l.vlapic@.2 == 0,
        l.count@ == count_power_up(),
        l.activity is Active,
    ensures
        side_view(defaults(index as nat, l.rate as nat), hv_spec::state::Activity::Active, Some(l)),
{
    reveal(side_view);
    setup::lemma_power_up(index, view_of(Some(l))->Some_0);
}

/// A view holds no APIC side that its record doesn't hold (`spec::side_view`).
pub proof fn lemma_view_none(regs: Regs, activity: hv_spec::state::Activity)
    ensures
        side_view(regs, activity, None),
{
    reveal(side_view);
}

/// A stage B VP's view in setup keeps holding its record's APIC side (`spec::side_view`) through
/// a change of its registers that keeps the side's names (`apic::regs::spec::side_name`).
pub proof fn lemma_view_kept(
    regs: Regs,
    kept: Regs,
    activity: hv_spec::state::Activity,
    side: Option<Local>,
)
    requires
        side_view(regs, activity, side),
        forall|id: RegId| #[trigger]
            side_name(id) ==> kept.contains_key(id) == regs.contains_key(id) && (regs.contains_key(
                id,
            ) ==> kept[id] == regs[id]),
    ensures
        side_view(kept, activity, side),
{
    reveal(side_view);
    if let Some(l) = side {
        setup::lemma_reads_kept(regs, kept, view_of(Some(l))->Some_0);
    }
}

/// A stage B VP's view in setup keeps holding its record's APIC side `l` through a write of 0 to
/// IA32_TSC_DEADLINE, once the side's timer is disarmed too (`Vps::set`).
pub proof fn lemma_view_disarmed(regs: Regs, activity: hv_spec::state::Activity, l: Local, m: Local)
    requires
        side_view(regs, activity, Some(l)),
        m.vlapic@.0 == l.vlapic@.0,
        m.vlapic@.1 == l.vlapic@.1,
        m.vlapic@.2 == 0,
        m.count@ == l.count@,
        m.rate == l.rate,
        m.activity == l.activity,
    ensures
        side_view(regs.insert(reg(name::TSC_DEADLINE), 0), activity, Some(m)),
{
    reveal(side_view);
    setup::lemma_reads_disarmed(regs, view_of(Some(l))->Some_0);
}

/// A stage B VP's view in setup, `vp`, which holds its record's APIC side `l` (`spec::side_view`)
/// and the side's pending events, holds the side that FinalizePartition writes into the VP's slot
/// (`spec::agrees_side`).
pub proof fn lemma_agrees_side(vp: Vp, l: Local)
    requires
        side_view(vp.regs, vp.activity, Some(l)),
        vp.events == l.events@,
    ensures
        agrees_side(vp, view_of(Some(l))->Some_0),
{
    reveal(side_view);
}

/// Events from sources that hv-spec permits at a VP of partition `p` (`apic::from_child`) come
/// from the sources that hv-partition's port names (`ports::vps::from_child`), the same ones.
pub proof fn lemma_from_child(events: Set<Event>, p: nat)
    requires
        forall|e: Event| #[trigger] events.contains(e) ==> crate::apic::from_child(e, p),
    ensures
        forall|e: Event| #[trigger]
            events.contains(e) ==> hv_partition::ports::vps::from_child(e, p),
{
    reveal(hv_partition::ports::vps::from_child);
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

    /// The invariant holds after a change to the entry and the view of VP `i` of partition `p`
    /// alone that keeps the entry's frames, when the new entry agrees with the new view and the
    /// lock holder's VP stays valid. The other VPs stay parked shut or not.
    pub(super) proof fn lemma_entry_changed(before: Self, after: Self, p: nat, i: nat, vp: Vp)
        requires
            before.inv(),
            before.present(p, i),
            after.directory == before.directory,
            after.phases@ == before.phases@,
            after.offsets@ == before.offsets@,
            after.pages@ == before.pages@,
            after.tops@ == before.tops@,
            after.ptop == before.ptop,
            after.owners@ == before.owners@,
            after.entries@.len() == before.entries@.len(),
            forall|k: int| k != key(p, i) ==> #[trigger] after.entries@[k] == before.entries@[k],
            after.entries@[key(p, i) as int] is Some,
            after.entry(p, i).frames == before.entry(p, i).frames,
            after.vps@ == before.vps@.insert(p, before.vps_of(p).insert(i, vp)),
            forall|q: nat, j: nat|
                (q != p || j != i) ==> #[trigger] after.holds_vp(q, j) == before.holds_vp(q, j),
            after.entry_wf(p, i),
            after.held_wf(),
        ensures
            after.inv(),
            forall|q: nat, j: nat|
                (q != p || j != i) ==> #[trigger] after.parked(q, j) == before.parked(q, j),
    {
        Self::lemma_parked_kept(before, after, p, i);
        assert forall|k: int|
            0 <= k < before.entries@.len() && !(key(p, 0) <= k < key(p, 0)
                + MAX_VPS) implies #[trigger] after.entries@[k] == before.entries@[k] by {
            lemma_key_range(p, i, before.phases@.len());
        }
        assert forall|q: nat| q != p implies #[trigger] after.vps_of(q) == before.vps_of(q) by {}
        assert forall|q: nat, j: nat| q != p implies #[trigger] after.holds_vp(q, j)
            == before.holds_vp(q, j) by {}
        Self::lemma_others(before, after, p);
        assert(before.part_wf(p));
        assert forall|j: nat|
            #![trigger after.vps_of(p).contains_key(j)]
            #![trigger after.present(p, j)]
            after.vps_of(p).contains_key(j) == after.present(p, j) by {
            assert(before.vps_of(p).contains_key(j) == before.present(p, j));
            if j != i && j < MAX_VPS {
                if key(p, j) == key(p, i) {
                    lemma_key(p, j, p, i);
                }
                assert(after.entries@[key(p, j) as int] == before.entries@[key(p, j) as int]);
            }
        }
        assert forall|j: nat| #[trigger] after.present(p, j) implies after.entry_wf(p, j) by {
            if j != i {
                if key(p, j) == key(p, i) {
                    lemma_key(p, j, p, i);
                }
                assert(after.entries@[key(p, j) as int] == before.entries@[key(p, j) as int]);
                assert(before.present(p, j));
                assert(before.entry_wf(p, j));
                assert(after.holds_vp(p, j) == before.holds_vp(p, j));
            }
        }
        assert forall|f: Frame| #[trigger]
            after.owners_of(p).contains_key(f) implies after.owned_frame(p, f) by {
            assert(before.owned_frame(p, f));
            let j = before.owners_of(p)[f];
            if j != i {
                if key(p, j) == key(p, i) {
                    lemma_key(p, j, p, i);
                }
                assert(after.entries@[key(p, j) as int] == before.entries@[key(p, j) as int]);
            }
        }
        assert(after.part_wf(p));
        assert forall|q: nat| #[trigger] after.part_wf(q) by {
            if q != p {
                assert(after.part_wf(q));
            }
        }
        assert forall|q: nat, j: nat| #[trigger] after.present(q, j) implies before.present(
            q,
            j,
        ) by {
            if key(q, j) == key(p, i) {
                lemma_key(q, j, p, i);
            } else {
                assert(after.entries@[key(q, j) as int] == before.entries@[key(q, j) as int]);
            }
        }
        Self::lemma_bounds_kept(before, after);
    }

    /// The lock holder's VP stays valid while it, the phases, and whether it exists stay.
    pub(super) proof fn lemma_held_frame(before: Self, after: Self)
        requires
            before.held_wf(),
            after.held == before.held,
            after.phases@ == before.phases@,
            forall|p: nat, i: nat| #[trigger]
                before.holds_vp(p, i) ==> after.present(p, i) == before.present(p, i),
        ensures
            after.held_wf(),
    {
        if let Some((hp, hi)) = after.held {
            assert(before.holds_vp(hp as nat, hi as nat));
        }
    }

    /// Writing a VP's view back unchanged changes nothing.
    pub(super) proof fn lemma_same_view(s: Self, p: nat, i: nat)
        requires
            s.vps_of(p).contains_key(i),
        ensures
            s.vps@.insert(p, s.vps_of(p).insert(i, s.vps_of(p)[i])) == s.vps@,
    {
        assert(s.vps@.contains_key(p));
        assert(s.vps_of(p).insert(i, s.vps_of(p)[i]) =~= s.vps_of(p));
        assert(s.vps@.insert(p, s.vps_of(p)) =~= s.vps@);
    }

    /// The invariant holds of a port whose state that the invariant reads is unchanged.
    pub(super) proof fn lemma_unchanged(before: Self, after: Self)
        requires
            before.inv(),
            after.directory == before.directory,
            after.phases@ == before.phases@,
            after.offsets@.len() == before.offsets@.len(),
            after.pages@.len() == before.pages@.len(),
            after.entries@ == before.entries@,
            after.tops@ == before.tops@,
            after.ptop == before.ptop,
            after.held == before.held,
            after.vps@ == before.vps@,
            after.owners@ == before.owners@,
        ensures
            after.inv(),
    {
        assert forall|q: nat| #[trigger] after.part_wf(q) by {
            assert(before.part_wf(q));
            Self::lemma_part_frame(before, after, q);
        }
        Self::lemma_held_frame(before, after);
        assert forall|q: nat, j: nat| #[trigger] after.present(q, j) implies before.present(
            q,
            j,
        ) by {}
        Self::lemma_bounds_kept(before, after);
    }

    /// The port keeps the right to write each partition slot's words when it keeps the rights, its
    /// slots, and the directory, and its words are the directory's while it keeps them, too.
    pub(super) proof fn lemma_writers_kept(before: Self, after: Self)
        requires
            before.writers_wf(),
            after.writers == before.writers,
            after.phases@.len() == before.phases@.len(),
            after.directory == before.directory,
        ensures
            after.writers_held(),
            after.offsets@ == before.offsets@ && after.pages@ == before.pages@
                ==> after.writers_wf(),
    {
    }

    /// The port's words are the directory's again after a write of partition slot `p`'s words
    /// that leaves the port's own (`Directory::set_words`), when the port keeps the rest.
    pub(super) proof fn lemma_words_written(before: Self, after: Self, p: nat)
        requires
            before.writers_wf(),
            after.writers_held(),
            after.phases@.len() == before.phases@.len(),
            after.writers@[p].value() == after.words(p),
            forall|q: nat|
                q != p && q < after.phases@.len() ==> #[trigger] after.writers@[q]
                    == before.writers@[q] && after.words(q) == before.words(q),
        ensures
            after.writers_wf(),
    {
        assert forall|q: nat| q < after.phases@.len() implies #[trigger] after.writers@[q].value()
            == after.words(q) by {
            if q != p {
                // Two steps: the requires' trigger is only in the first conjunct, so a solver that
                // refutes the second one first may never consider it.
                assert(after.writers@[q] == before.writers@[q]);
                assert(after.words(q) == before.words(q));
            }
        }
    }

    /// The port's flags of the pages that hv keeps and its rights to write the partition slots stay
    /// valid while they, the MSR policies, the phases, and the directory stay. A change to a VP's
    /// entry or view alone keeps all of these, and the lemma spells that out, so that the proof of
    /// the port's `wf` after such a change doesn't hang on the solver's search (#2487).
    pub(super) proof fn lemma_keeps_writers_kept(before: Self, after: Self)
        requires
            before.keeps_wf(),
            before.writers_wf(),
            after.keeps@ == before.keeps@,
            after.msrs@ == before.msrs@,
            after.writers == before.writers,
            after.phases@.len() == before.phases@.len(),
            after.offsets@ == before.offsets@,
            after.pages@ == before.pages@,
            after.directory == before.directory,
        ensures
            after.keeps_wf(),
            after.writers_wf(),
    {
        assert forall|p: int| 0 <= p < after.keeps@.len() implies #[trigger] after.keeps@[p]
            == keeps_of(after.policy_of(p as nat)) by {
            assert(before.keeps@[p] == keeps_of(before.policy_of(p as nat)));
        }
    }

    /// The invariant holds after a new VP `i` of partition `p`, in setup, gets an entry that agrees
    /// with its view `vp`, and its four frames, which weren't the partition's, join the
    /// partition's metadata.
    pub(super) proof fn lemma_created(before: Self, after: Self, p: nat, i: nat, vp: Vp)
        requires
            before.inv(),
            p < before.phases@.len(),
            i < MAX_VPS,
            !before.present(p, i),
            after.directory == before.directory,
            after.phases@ == before.phases@,
            after.offsets@ == before.offsets@,
            after.pages@ == before.pages@,
            after.held == before.held,
            after.entries@.len() == before.entries@.len(),
            forall|k: int| k != key(p, i) ==> #[trigger] after.entries@[k] == before.entries@[k],
            after.entries@[key(p, i) as int] is Some,
            after.vps@ == before.vps@.insert(p, before.vps_of(p).insert(i, vp)),
            ({
                let t = after.entry(p, i).frames;
                &&& after.owners@ == before.owners@.insert(
                    p,
                    before.owners_of(p).insert(t[0] as nat, i).insert(t[1] as nat, i).insert(
                        t[2] as nat,
                        i,
                    ).insert(t[3] as nat, i),
                )
                &&& !before.owners_of(p).contains_key(t[0] as nat)
                &&& !before.owners_of(p).contains_key(t[1] as nat)
                &&& !before.owners_of(p).contains_key(t[2] as nat)
                &&& !before.owners_of(p).contains_key(t[3] as nat)
            }),
            after.entry_wf(p, i),
            after.bounds_wf(),
        ensures
            after.inv(),
    {
        let t = after.entry(p, i).frames;
        assert forall|k: int|
            0 <= k < before.entries@.len() && !(key(p, 0) <= k < key(p, 0)
                + MAX_VPS) implies #[trigger] after.entries@[k] == before.entries@[k] by {
            lemma_key_range(p, i, before.phases@.len());
        }
        assert forall|q: nat| q != p implies #[trigger] after.vps_of(q) == before.vps_of(q) by {}
        assert forall|q: nat| q != p implies #[trigger] after.owners_of(q) == before.owners_of(
            q,
        ) by {}
        Self::lemma_others(before, after, p);
        assert(before.part_wf(p));
        assert forall|j: nat|
            #![trigger after.vps_of(p).contains_key(j)]
            #![trigger after.present(p, j)]
            after.vps_of(p).contains_key(j) == after.present(p, j) by {
            assert(before.vps_of(p).contains_key(j) == before.present(p, j));
            if j != i && j < MAX_VPS {
                if key(p, j) == key(p, i) {
                    lemma_key(p, j, p, i);
                }
                assert(after.entries@[key(p, j) as int] == before.entries@[key(p, j) as int]);
            }
        }
        assert forall|j: nat| #[trigger] after.present(p, j) implies after.entry_wf(p, j) by {
            if j != i {
                if key(p, j) == key(p, i) {
                    lemma_key(p, j, p, i);
                }
                assert(after.entries@[key(p, j) as int] == before.entries@[key(p, j) as int]);
                assert(before.present(p, j));
                assert(before.entry_wf(p, j));
                let e = before.entry(p, j);
                assert(before.owns_frame(p, e.frames[0], j));
                assert(before.owns_frame(p, e.frames[1], j));
                assert(before.owns_frame(p, e.frames[2], j));
                assert(before.owns_frame(p, e.frames[3], j));
            }
        }
        assert forall|f: Frame| #[trigger]
            after.owners_of(p).contains_key(f) implies after.owned_frame(p, f) by {
            if !has_frame(t, f) {
                assert(before.owners_of(p).contains_key(f));
                assert(before.owned_frame(p, f));
                let j = before.owners_of(p)[f];
                assert(after.owners_of(p)[f] == j);
                assert(j != i);
                if key(p, j) == key(p, i) {
                    lemma_key(p, j, p, i);
                }
                assert(after.entries@[key(p, j) as int] == before.entries@[key(p, j) as int]);
            }
        }
        assert(after.part_wf(p));
        assert forall|q: nat| #[trigger] after.part_wf(q) by {
            if q != p {
                assert(after.part_wf(q));
            }
        }
        if let Some((hp, hi)) = after.held {
            assert(before.present(hp as nat, hi as nat));
            if key(hp as nat, hi as nat) == key(p, i) {
                lemma_key(hp as nat, hi as nat, p, i);
            }
            assert(after.entries@[key(hp as nat, hi as nat) as int] == before.entries@[key(
                hp as nat,
                hi as nat,
            ) as int]);
        }
    }

    /// The invariant holds after VP `i` of partition `p` loses its entry, its view, and its
    /// frames, while the lock holder holds no VP. The partition's metadata is then empty if it
    /// has no VPs.
    pub(super) proof fn lemma_deleted(before: Self, after: Self, p: nat, i: nat)
        requires
            before.inv(),
            before.present(p, i),
            before.held is None,
            after.directory == before.directory,
            after.phases@ == before.phases@,
            after.offsets@ == before.offsets@,
            after.pages@ == before.pages@,
            after.tops@ == before.tops@,
            after.ptop == before.ptop,
            after.held == before.held,
            after.entries@.len() == before.entries@.len(),
            forall|k: int| k != key(p, i) ==> #[trigger] after.entries@[k] == before.entries@[k],
            after.entries@[key(p, i) as int] is None,
            after.vps@ == before.vps@.insert(p, before.vps_of(p).remove(i)),
            after.owners@ == before.owners@.insert(
                p,
                before.owners_of(p).remove_keys(frame_set(before.entry(p, i).frames)),
            ),
        ensures
            after.inv(),
            after.vps_of(p).is_empty() ==> after.owners_of(p).dom().is_empty(),
    {
        let t = before.entry(p, i).frames;
        assert forall|k: int|
            0 <= k < before.entries@.len() && !(key(p, 0) <= k < key(p, 0)
                + MAX_VPS) implies #[trigger] after.entries@[k] == before.entries@[k] by {
            lemma_key_range(p, i, before.phases@.len());
        }
        assert forall|q: nat| q != p implies #[trigger] after.vps_of(q) == before.vps_of(q) by {}
        assert forall|q: nat| q != p implies #[trigger] after.owners_of(q) == before.owners_of(
            q,
        ) by {}
        Self::lemma_others(before, after, p);
        assert(before.part_wf(p));
        assert(before.entry_wf(p, i));
        assert forall|j: nat|
            #![trigger after.vps_of(p).contains_key(j)]
            #![trigger after.present(p, j)]
            after.vps_of(p).contains_key(j) == after.present(p, j) by {
            assert(before.vps_of(p).contains_key(j) == before.present(p, j));
            if j != i && j < MAX_VPS {
                if key(p, j) == key(p, i) {
                    lemma_key(p, j, p, i);
                }
                assert(after.entries@[key(p, j) as int] == before.entries@[key(p, j) as int]);
            }
        }
        assert forall|j: nat| #[trigger] after.present(p, j) implies after.entry_wf(p, j) by {
            if key(p, j) == key(p, i) {
                lemma_key(p, j, p, i);
            }
            assert(after.entries@[key(p, j) as int] == before.entries@[key(p, j) as int]);
            assert(before.present(p, j));
            assert(before.entry_wf(p, j));
            let e = before.entry(p, j);
            assert forall|m: int| 0 <= m < 4 implies !frame_set(t).contains(
                #[trigger] e.frames[m] as nat,
            ) by {
                assert(before.owns_frame(p, e.frames[m], j));
                if frame_set(t).contains(e.frames[m] as nat) {
                    assert(before.owns_frame(p, t[0], i));
                    assert(before.owns_frame(p, t[1], i));
                    assert(before.owns_frame(p, t[2], i));
                    assert(before.owns_frame(p, t[3], i));
                }
            }
        }
        assert forall|f: Frame| #[trigger]
            after.owners_of(p).contains_key(f) implies after.owned_frame(p, f) by {
            assert(before.owners_of(p).contains_key(f));
            assert(!frame_set(t).contains(f));
            assert(before.owned_frame(p, f));
            let j = before.owners_of(p)[f];
            assert(after.owners_of(p)[f] == j);
            if j == i {
                assert(has_frame(t, f));
            }
            if key(p, j) == key(p, i) {
                lemma_key(p, j, p, i);
            }
            assert(after.entries@[key(p, j) as int] == before.entries@[key(p, j) as int]);
        }
        assert(after.part_wf(p));
        assert forall|q: nat| #[trigger] after.part_wf(q) by {
            if q != p {
                assert(after.part_wf(q));
            }
        }
        if after.vps_of(p).is_empty() {
            assert forall|f: Frame| !#[trigger] after.owners_of(p).contains_key(f) by {
                if after.owners_of(p).contains_key(f) {
                    assert(after.owned_frame(p, f));
                    assert(after.vps_of(p).contains_key(after.owners_of(p)[f]));
                }
            }
            assert(after.owners_of(p).dom() =~= Set::empty());
        }
        assert forall|q: nat, j: nat| #[trigger] after.present(q, j) implies before.present(
            q,
            j,
        ) by {
            if key(q, j) != key(p, i) {
                assert(after.entries@[key(q, j) as int] == before.entries@[key(q, j) as int]);
            }
        }
        Self::lemma_bounds_kept(before, after);
    }

    /// The VPs but VP `i` of partition `p` stay parked shut or not after a change to its entry
    /// alone.
    pub(super) proof fn lemma_parked_kept(before: Self, after: Self, p: nat, i: nat)
        requires
            i < MAX_VPS,
            after.phases@.len() == before.phases@.len(),
            forall|k: int| k != key(p, i) ==> #[trigger] after.entries@[k] == before.entries@[k],
        ensures
            forall|q: nat, j: nat|
                (q != p || j != i) ==> #[trigger] after.parked(q, j) == before.parked(q, j),
    {
        assert forall|q: nat, j: nat| (q != p || j != i) implies #[trigger] after.parked(q, j)
            == before.parked(q, j) by {
            if j < MAX_VPS && key(q, j) == key(p, i) {
                lemma_key(q, j, p, i);
            }
        }
    }
}

} // verus!
