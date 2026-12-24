// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::apic::{derived, kept, set_irr};
use hv_spec::abi::decode::vp::{apic_entry, known_register};
use hv_spec::abi::registers::pending_external;
use hv_spec::abi::{held, latched, reg, reg_value, value_valid};
use hv_spec::exit::page_gfn;
use hv_spec::exit::time::tsc_page_gfn;
use hv_spec::hypercall::vp::page_registers;
use hv_spec::prim::*;
use hv_spec::state::*;
use vstd::prelude::*;

use super::*;
use crate::partition::vp::page::reads;

verus! {

impl View for Rights {
    type V = Perms;

    open spec fn view(&self) -> Perms {
        Perms { read: self.read, write: self.write, execute: self.execute }
    }
}

/// The held events' registers (hv-spec's `abi::held`) with the values that `low` and `high` give
/// the first and the second, if any, as SetVpRegisters writes them.
pub open spec fn held_regs(low: Option<u128>, high: Option<u128>) -> Regs {
    let first = match low {
        Some(v) => map![reg(name::HELD_EVENTS0) => v as int],
        None => Map::empty(),
    };
    match high {
        Some(v) => first.insert(reg(name::HELD_EVENTS1), v as int),
        None => first,
    }
}

/// The pool frames of `m` that hold metadata of partition `p`.
pub open spec fn pool_of(m: Map<Frame, FrameState>, p: PartitionId) -> Set<Frame> {
    m.dom().filter(|f: Frame| m[f] == (FrameState::HvPool { user: Some(p) }))
}

/// Frame `f` of `m` is the root's RAM, shared with a child or not (hv-spec's `decode::root_ram`):
/// hv may copy a page that the root lists from it, or into it.
pub open spec fn root_page(m: Map<Frame, FrameState>, f: Frame) -> bool {
    m.contains_key(f) && (m[f] is Root || m[f] is Shared)
}

/// Frame `f` is the one that a child whose address space is `aspace` maps with write access at the
/// guest page that hypercall MSR value `msr` names (as `partition::spec::mapped_writable` says of
/// the child): where the VP port's `write_hypercall_page` may write the page. It takes the address
/// space, not the child, and is closed, so that the port's queries take neither hv-spec's
/// `Partition` nor the definition (#2370); `lemma_hypercall_frame` establishes it.
pub closed spec fn hypercall_frame(aspace: Map<Gfn, Mapping>, msr: nat, f: Frame) -> bool {
    writable_at(aspace, page_gfn(msr), f)
}

/// Frame `page`, if any, is the one that a child whose address space is `aspace` maps with write
/// access at the guest page that reference TSC MSR value `msr` names: where the VP port's
/// `set_page_msrs` may write the reference TSC page. Closed, as `hypercall_frame` is;
/// `lemma_tsc_frame` establishes it.
pub closed spec fn tsc_frame(aspace: Map<Gfn, Mapping>, msr: nat, page: Option<u64>) -> bool {
    page matches Some(f) ==> writable_at(aspace, tsc_page_gfn(msr), f as nat)
}

/// `s` is the evidence of the hypercall page's stores (hv-spec's `pages::hypercall_stores`), with
/// the hypercall instruction of hv's processors, whose backend is `backend`.
pub open spec fn hypercall_stored(s: Stores, backend: Backend) -> bool {
    s.log() == hv_spec::abi::pages::hypercall_stores(
        hv_spec::abi::pages::hypercall_instruction(backend),
    )
}

/// `s` is the evidence of a reference TSC page's stores (hv-spec's `pages::tsc_stores`), with a
/// valid sequence number and the scale for a TSC of `hz` Hz (hv-spec's `time::scale`).
pub open spec fn tsc_stored(s: Stores, hz: nat) -> bool {
    exists|sequence: u32|
        sequence != hv_abi_verus::tlfs::reference_tsc_page::SEQUENCE_INVALID && s.log()
            == #[trigger] hv_spec::abi::pages::tsc_stores(
            sequence,
            hv_spec::exit::time::scale(hz) as u64,
        )
}

/// `aspace` maps guest page `gfn` to frame `f` with write access.
pub open spec fn writable_at(aspace: Map<Gfn, Mapping>, gfn: Gfn, f: Frame) -> bool {
    &&& aspace.contains_key(gfn)
    &&& aspace[gfn].frame == f
    &&& aspace[gfn].perms.write
}

/// Host address `addr` is where a child whose address space is `aspace` reads guest address `gpa`:
/// at `gpa`'s offset in the frame that `aspace` maps its guest frame to, with read access.
pub open spec fn readable_at(aspace: Map<Gfn, Mapping>, gpa: u64, addr: u64) -> bool {
    &&& aspace.contains_key(gpa as nat / 4096)
    &&& aspace[gpa as nat / 4096].perms.read
    &&& addr == aspace[gpa as nat / 4096].frame * 4096 + gpa % 4096
}

/// The frame that `aspace` maps with write access at the guest page that hypercall MSR value `msr`
/// names is where `write_hypercall_page` may write the page.
pub proof fn lemma_hypercall_frame(aspace: Map<Gfn, Mapping>, msr: nat, f: Frame)
    requires
        writable_at(aspace, page_gfn(msr), f),
    ensures
        hypercall_frame(aspace, msr, f),
{
}

/// The frame that `aspace` maps with write access at the guest page that reference TSC MSR value
/// `msr` names is where `set_page_msrs` may write the reference TSC page.
pub proof fn lemma_tsc_frame(aspace: Map<Gfn, Mapping>, msr: nat, page: Option<u64>)
    requires
        page matches Some(f) ==> writable_at(aspace, tsc_page_gfn(msr), f as nat),
    ensures
        tsc_frame(aspace, msr, page),
{
}

/// hv keeps the hypercall page of a child whose VMM set MSR policy `msrs`, if any (hv-spec's
/// `exit::keeps_page`): the policy, or the default one if the VMM set none, holds the page's MSRs.
pub open spec fn keeps_page_of(msrs: Option<Set<nat>>) -> bool {
    hv_spec::hypercall::fast_path::page_msrs().subset_of(
        match msrs {
            Some(m) => m,
            None => hv_spec::hypercall::partition::default_msrs(),
        },
    )
}

/// hv keeps the reference TSC page of a child whose VMM set MSR policy `msrs`, if any (hv-spec's
/// `exit::time::keeps_tsc_page`): the policy, or the default one if the VMM set none, holds
/// reference time's MSRs, fast path 4's.
pub open spec fn keeps_tsc_page_of(msrs: Option<Set<nat>>) -> bool {
    hv_spec::hypercall::fast_path::msrs(4).subset_of(
        match msrs {
            Some(m) => m,
            None => hv_spec::hypercall::partition::default_msrs(),
        },
    )
}

/// The MSRs of the MSR ranges `ranges`, each from its first MSR to its last (hv-spec's
/// `decode::policy::msr_ranges`).
pub open spec fn msr_set(ranges: Seq<(u32, u32)>) -> Set<nat>
    decreases ranges.len(),
{
    if ranges.len() == 0 {
        Set::empty()
    } else {
        let (first, last) = ranges.last();
        msr_set(ranges.drop_last()).union(Set::<nat>::range(first as nat, last as nat + 1))
    }
}

impl View for vps::CpuidEntry {
    type V = (CpuidKey, (nat, nat, nat, nat));

    open spec fn view(&self) -> (CpuidKey, (nat, nat, nat, nat)) {
        (
            CpuidKey {
                leaf: self.leaf as nat,
                subleaf: if self.significant {
                    Some(self.subleaf as nat)
                } else {
                    None
                },
            },
            (
                self.result[0] as nat,
                self.result[1] as nat,
                self.result[2] as nat,
                self.result[3] as nat,
            ),
        )
    }
}

/// The CPUID results that `entries` give, by key: a later entry for a key replaces an earlier one
/// (hv-spec's `decode::policy::cpuid_entries`).
pub open spec fn cpuid_of(entries: Seq<vps::CpuidEntry>) -> Map<CpuidKey, (nat, nat, nat, nat)>
    decreases entries.len(),
{
    if entries.len() == 0 {
        Map::empty()
    } else {
        let (key, result) = entries.last()@;
        cpuid_of(entries.drop_last()).insert(key, result)
    }
}

/// The first guest frame of the large page that holds guest frame `g`.
pub open spec fn large_base(g: Gfn) -> Gfn {
    (g - g % (LARGE_PAGE as nat)) as nat
}

/// The guest frames of the large page that starts at guest frame `base`.
pub open spec fn large_range(base: Gfn) -> Set<Gfn> {
    Set::range(base, base + LARGE_PAGE as nat)
}

/// The translations of a large page that maps guest frames from `base` on to frames from `frame`
/// on, with rights `perms`.
pub open spec fn large_pages(base: Gfn, frame: Frame, perms: Perms) -> Map<Gfn, Mapping> {
    Map::new(large_range(base), |g: Gfn| Mapping { frame: (frame + g - base) as nat, perms })
}

/// `after` is `before` once partition `p`'s tables change from `from` to `to`: the frames that
/// join them come from the free pool, the frames that leave them return to it, and no other frame
/// changes.
pub open spec fn retabled(
    before: Map<Frame, FrameState>,
    after: Map<Frame, FrameState>,
    p: PartitionId,
    from: Set<Frame>,
    to: Set<Frame>,
) -> bool {
    &&& after.dom() == before.dom()
    &&& forall|f: Frame|
        #![trigger after[f]]
        after.contains_key(f) ==> after[f] == if to.contains(f) && !from.contains(f) {
            FrameState::HvPool { user: Some(p) }
        } else if from.contains(f) && !to.contains(f) {
            FrameState::HvPool { user: None }
        } else {
            before[f]
        }
    &&& forall|f: Frame| #[trigger]
        to.contains(f) && !from.contains(f) ==> before.contains_key(f) && before[f] == (
        FrameState::HvPool { user: None })
}

/// Register `n` is one that a stage B VP's APIC side holds, rather than its record (docs/abi.md,
/// "Stage B"): IA32_APIC_BASE, `InitialApicId`, IA32_TSC_DEADLINE, CR8, the latched INIT and SIPI,
/// or the internal activity state.
pub open spec fn apic_held(n: nat) -> bool {
    ||| n == name::APIC_BASE.0
    ||| n == name::INITIAL_APIC_ID.0
    ||| n == name::TSC_DEADLINE.0
    ||| n == name::CR8.0
    ||| n == name::LATCHED_INIT_SIPI.0
    ||| n == name::INTERNAL_ACTIVITY_STATE.0
}

/// VP `vp` is a stage B one: its registers hold IA32_APIC_BASE and `InitialApicId`, which CreateVp
/// gives a stage B VP (hv-spec's `abi::apic::defaults`) and no stage A VP holds. Its reads of them
/// are then its own (`apic_read`), rather than reset values.
pub open spec fn stage_b(vp: Vp) -> bool {
    &&& vp.regs.contains_key(reg(name::APIC_BASE))
    &&& vp.regs.contains_key(reg(name::INITIAL_APIC_ID))
}

/// Registers `regs`, which a write of registers `w` leaves of VP `vp`, with the pending
/// interruption's PIC origin (hv-abi's `PENDING_INTERRUPTION_ORIGIN`) cleared if `w` writes a
/// stage B VP's pending interruption: a delivery that the VMM sets is the vLAPIC's (hv-spec's
/// `abi::decode::vp::apic_entry`).
pub open spec fn origin_kept(vp: Vp, w: Regs, regs: Regs) -> Regs {
    if stage_b(vp) && w.contains_key(reg(name::PENDING_INTERRUPTION)) {
        regs.insert(reg(name::PENDING_INTERRUPTION_ORIGIN), 0)
    } else {
        regs
    }
}

/// VP `vp`'s registers once register `n` is set to `value` (`Vps::set`), with a stage B VP's PIC
/// origin cleared if `n` is its pending interruption (`origin_kept`).
pub open spec fn set_regs(vp: Vp, n: nat, value: int) -> Regs {
    if stage_b(vp) && n == reg(name::PENDING_INTERRUPTION) {
        vp.regs.insert(n, value).insert(reg(name::PENDING_INTERRUPTION_ORIGIN), 0)
    } else {
        vp.regs.insert(n, value)
    }
}

/// The PIC origin that a write of `value` gives a stage B VP whose registers are `regs`
/// (`Vps::set`): 1 if `value` is 1 and the pending interruption is an external interrupt from
/// vector 16 (hv-spec's `abi::registers::pending_external`), and 0 otherwise, as hv-vp's view of
/// the VP's record has it.
pub open spec fn marked(regs: Regs, value: int) -> int {
    if value == 1 && pending_external(reg_value(regs, reg(name::PENDING_INTERRUPTION))) {
        1
    } else {
        0
    }
}

/// Register `n` of stage B VP `vp`, one that its APIC side holds (`apic_held`), as GetVpRegisters
/// reads it (hv-spec's `hypercall::vp::read_regs`): IA32_APIC_BASE and `InitialApicId` as the VP
/// stores them, and CR8, IA32_TSC_DEADLINE, the internal activity state, and the latched INIT and
/// SIPI as hv-spec derives them from its APIC, its activity, and its events
/// (`abi::apic::derived`).
pub open spec fn apic_read(vp: Vp, n: nat) -> int {
    vp.regs.union_prefer_right(derived(vp))[n]
}

/// The registers of VP `vp`, by name, as GetVpRegisters reads them (hv-spec's
/// `hypercall::vp::read_regs`) and its register page shows them (`partition::vp::page::shows`):
/// a stage B VP's (`stage_b`) CR8 as its TPR's class, as hv-spec derives it with IA32_TSC_DEADLINE
/// and the internal activity state, which the page doesn't show (`abi::apic::derived`), and every
/// other register as its view holds it (`partition::vp::page::reads`). It's opaque, so that the
/// calls that rewrite a VP's page don't unfold it.
#[verifier::opaque]
pub open spec fn page_reads(vp: Vp) -> spec_fn(nat) -> int {
    if stage_b(vp) {
        reads(vp.regs.union_prefer_right(derived(vp)))
    } else {
        reads(vp.regs)
    }
}

/// The first `k` of SetVpRegisters' `entries`, by name and value, applied to stage B VP `v` as
/// hv-spec's fold applies them (`abi::decode::vp::folded`), each against the VP that the earlier
/// ones left (`abi::decode::vp::apic_entry`), but only those that name a register that the APIC
/// side holds (`apic_held`): what they write, and the VP's activity after them, or `None` once one
/// fails. The others are the record's registers, which no entry of these reads.
pub open spec fn apic_fold(v: Vp, entries: Seq<(u32, u128)>, k: nat) -> Option<(Regs, Activity)>
    decreases k,
{
    if k == 0 {
        Some((Map::empty(), v.activity))
    } else {
        match apic_fold(v, entries, (k - 1) as nat) {
            Some((w, activity)) => {
                let (n, value) = entries[k - 1];
                if apic_held(n as nat) {
                    apic_entry(
                        Vp { regs: v.regs.union_prefer_right(w), ..v },
                        w,
                        activity,
                        n as nat,
                        value as int,
                    )
                } else {
                    Some((w, activity))
                }
            },
            None => None,
        }
    }
}

/// Stage B VP `v` once a SetVpState that `apic_fold` gave, which writes `w` and leaves the VP's
/// activity `activity`, takes effect (hv-spec's `hypercall::vp::set_state`): the VP stores the
/// registers that it keeps (`abi::apic::kept`), the IRR's words that it writes replace the
/// vLAPIC's events of their vectors (`abi::apic::set_irr`), and the latched INIT and SIPI that it
/// writes, none for a write of the internal activity state alone, replace the VP's
/// (`abi::latched::write`). Such a `w` names neither the TSC nor the hypercall page's registers.
pub open spec fn apic_written(v: Vp, w: Regs, activity: Activity) -> Vp {
    Vp {
        regs: v.regs.union_prefer_right(kept(w)),
        activity,
        events: set_irr(latched::write(v.events, w), w),
        ..v
    }
}

/// Name `n` is one that only a stage B VP has (hv-spec's `decode::vp::vp_register`):
/// IA32_APIC_BASE, `InitialApicId`, or one of hv's own registers, the pending interruption's PIC
/// origin and the latched INIT and SIPI.
pub open spec fn apic_name(n: nat) -> bool {
    ||| n == name::APIC_BASE.0
    ||| n == name::INITIAL_APIC_ID.0
    ||| n == name::PENDING_INTERRUPTION_ORIGIN.0
    ||| n == name::LATCHED_INIT_SIPI.0
}

/// Name `n` is one that only the VPs of one stage have (hv-spec's `decode::vp::vp_register`): in
/// stage B, if `apic`, `apic_name`'s, and in stage A, the held events' (hv-spec's `abi::held`).
pub open spec fn stage_name(apic: bool, n: nat) -> bool {
    if apic {
        apic_name(n)
    } else {
        held::names().contains(n)
    }
}

/// Name `n` is one of a stage B VP's registers (hv-spec's `decode::vp::vp_register`): one of
/// v0's, one that only a stage B VP has (`apic_name`), or one of the hypercall page's.
pub open spec fn stage_b_name(n: nat) -> bool {
    ||| known_register(n)
    ||| apic_name(n)
    ||| page_registers().contains(n)
}

/// Each of SetVpRegisters' first `k` entries that names one of the record's registers, rather than
/// the APIC side's (`apic_held`), holds a value that VP `v` may hold (hv-spec's
/// `abi::value_valid`): one for the PIC origin as the earlier entries left the VP
/// (`origins_valid`), and the others on their own (`record_values`).
pub open spec fn record_valid(v: Vp, entries: Seq<(u32, u128)>, k: nat) -> bool {
    record_values(v, entries, k) && origins_valid(v, entries, k)
}

/// Each of SetVpRegisters' first `k` entries that names one of the record's registers but the PIC
/// origin holds a value that VP `v` may hold (hv-spec's `abi::value_valid`).
pub open spec fn record_values(v: Vp, entries: Seq<(u32, u128)>, k: nat) -> bool {
    forall|j: int|
        0 <= j < k && !apic_held(#[trigger] entries[j].0 as nat) && entries[j].0
            != name::PENDING_INTERRUPTION_ORIGIN.0 ==> value_valid(
            v,
            entries[j].0 as nat,
            entries[j].1 as int,
        )
}

/// Each of SetVpRegisters' first `k` entries that sets VP `v`'s PIC origin sets it to 0, or to 1
/// over an external interrupt from vector 16 in the pending interruption, as the record's earlier
/// entries left it (`record_regs`): hv-spec's `decode::vp::apic_entry`. It's opaque, so that the
/// calls that only hand it on don't unfold `record_regs` for it.
#[verifier::opaque]
pub open spec fn origins_valid(v: Vp, entries: Seq<(u32, u128)>, k: nat) -> bool {
    forall|j: int|
        #![trigger entries[j]]
        0 <= j < k && entries[j].0 == name::PENDING_INTERRUPTION_ORIGIN.0 ==> {
            ||| entries[j].1 == 0
            ||| entries[j].1 == 1 && pending_external(
                reg_value(
                    v.regs.union_prefer_right(record_regs(entries, j as nat)),
                    reg(name::PENDING_INTERRUPTION),
                ),
            )
        }
}

/// The PIC origin that SetVpRegisters' first `k` entries leave: the last entry's for the origin,
/// if no entry for the pending interruption, which clears it, comes after it.
pub open spec fn origin_after(entries: Seq<(u32, u128)>, k: nat) -> Option<u128>
    decreases k,
{
    if k == 0 {
        None
    } else if entries[k - 1].0 == name::PENDING_INTERRUPTION.0 {
        None
    } else if entries[k - 1].0 == name::PENDING_INTERRUPTION_ORIGIN.0 {
        Some(entries[k - 1].1)
    } else {
        origin_after(entries, (k - 1) as nat)
    }
}

/// Registers `regs` once a write of the PIC origin `origin`, if it's `Some`, marks the pending
/// interruption the PIC's or the vLAPIC's (`Vps::set`, `marked`).
pub open spec fn marked_origin(regs: Regs, origin: Option<u128>) -> Regs {
    match origin {
        Some(value) => regs.insert(
            reg(name::PENDING_INTERRUPTION_ORIGIN),
            marked(regs, value as int),
        ),
        None => regs,
    }
}

/// The record's registers that SetVpRegisters' first `k` entries write, rather than the APIC
/// side's (`apic_held`), by name and value: a later entry for a name replaces an earlier one, and
/// an entry for the pending interruption clears its PIC origin (`origin_kept`).
pub open spec fn record_regs(entries: Seq<(u32, u128)>, k: nat) -> Regs
    decreases k,
{
    if k == 0 {
        Map::empty()
    } else {
        let (n, value) = entries[k - 1];
        if apic_held(n as nat) {
            record_regs(entries, (k - 1) as nat)
        } else if n == name::PENDING_INTERRUPTION.0 {
            record_regs(entries, (k - 1) as nat).insert(n as nat, value as int).insert(
                reg(name::PENDING_INTERRUPTION_ORIGIN),
                0,
            )
        } else {
            record_regs(entries, (k - 1) as nat).insert(n as nat, value as int)
        }
    }
}

} // verus!
