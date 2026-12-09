// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

#[cfg(verus_only)]
use hv_abi_verus::register::register_name as name;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::apic_entry;
use hv_spec::prim::*;
use hv_spec::state::*;
use vstd::prelude::*;

use super::*;

verus! {

impl View for Rights {
    type V = Perms;

    open spec fn view(&self) -> Perms {
        Perms { read: self.read, write: self.write, execute: self.execute }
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
/// "Stage B"): IA32_APIC_BASE, `InitialApicId`, IA32_TSC_DEADLINE, CR8, or the internal activity
/// state.
pub open spec fn apic_held(n: nat) -> bool {
    ||| n == name::APIC_BASE.0
    ||| n == name::INITIAL_APIC_ID.0
    ||| n == name::TSC_DEADLINE.0
    ||| n == name::CR8.0
    ||| n == name::INTERNAL_ACTIVITY_STATE.0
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

} // verus!
