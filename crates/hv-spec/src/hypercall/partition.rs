// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Partition hypercalls (§4.8): create, delete, properties, the MSR policy, and finalize.
use vstd::prelude::*;

use hv_abi_verus::partition::property;
use hv_abi_verus::policy::{HANDLEABLE_MSRS, HYPERVISOR_MSRS};

use crate::prim::*;
use crate::state::*;

pub mod proofs;

verus! {

/// Child `p`, in setup (`in_setup`), takes `value` for property `prop`: for the TSC offset, any
/// 64-bit value, and for the frequency of its VPs' APIC timers, a value below the TSC's frequency,
/// since the timer's clock follows the TSC (`abi::apic::timer_clock`), if hv keeps the partition's
/// APICs (stage B) and it has no VP yet, as each VP takes its clock with its creation.
#[verifier::opaque]
pub open spec fn property_valid(s: State, p: PartitionId, prop: nat, value: int) -> bool {
    if prop == property::APIC_FREQUENCY.0 as nat {
        &&& s.partitions[p].apic
        &&& s.partitions[p].vps.is_empty()
        &&& 0 <= value < s.platform.tsc_frequency
    } else {
        prop == property::TSC_OFFSET.0 as nat && 0 <= value < crate::abi::U64_RANGE
    }
}

/// A new partition's properties, so that GetProperty works before any SetProperty: a zero TSC
/// offset, and an APIC timer frequency of 0.
#[verifier::opaque]
pub open spec fn default_props() -> Map<nat, int> {
    Map::empty().insert(property::TSC_OFFSET.0 as nat, 0).insert(
        property::APIC_FREQUENCY.0 as nat,
        0,
    )
}

/// The MSRs that hv handles for a new partition, v0's handleable MSRs: every one that it can
/// handle but the fast paths' MSRs, which a VMM opts into (`fast_path`): the synthetic MSRs in the
/// hypervisor range, 4000_0000h to 4FFF_FFFFh, and fast path 5's, IA32_MTRRCAP, the MTRRs, and
/// SYSCFG. Accesses to the others, such as IA32_APIC_BASE and the x2APIC range, exit to the VMM.
#[verifier::opaque]
pub open spec fn default_msrs() -> Set<nat> {
    handleable_msrs().filter(
        |m: nat|
            !(HYPERVISOR_MSRS.first as nat <= m <= HYPERVISOR_MSRS.last as nat)
                && !crate::hypercall::fast_path::fast_msrs(5).contains(m),
    )
}

/// The MSRs that hv can handle for a child: the ones whose state it switches, and
/// `IA32_PRED_CMD`, a command MSR that it emulates. They're hv-abi's `policy::HANDLEABLE_MSRS`
/// (`proofs::lemma_handleable_msrs`).
#[verifier::opaque]
pub open spec fn handleable_msrs() -> Set<nat> {
    HANDLEABLE_MSRS@.map_values(|m: u32| m as nat).to_set()
}

/// The TSC offset's property: what the partition's VPs read as their TSC, less the host's TSC.
/// Writing any VP's TSC sets it (`vp::set_state`). The ABI numbers it `TSC_OFFSET`.
#[verifier::opaque]
pub open spec fn tsc_offset_property() -> nat {
    property::TSC_OFFSET.0 as nat
}

/// `id` can name a new child: it names no partition. Identifiers are the tags under which CPUs
/// cache translations, and CPUs cache translations only of live partitions (deleting one drops
/// its translations everywhere), so no CPU caches anything under `id`: T4's reuse rule, that a
/// tag is reused only after every CPU has dropped what it cached under it.
pub open spec fn unused(s: State, id: PartitionId) -> bool {
    id != ROOT && !s.partitions.contains_key(id)
}

/// hv holds fewer partitions than its cap, the root's included, so it can create a child. Once
/// it holds that many, CreatePartition fails as invalid, with NO_RESOURCES, until a deletion
/// frees a slot: a deposit can't help, so hv never asks for one (an owner decision).
pub open spec fn has_room(s: State) -> bool {
    s.partitions.len() < s.platform.partition_cap
}

/// Child `p` is being set up.
pub open spec fn in_setup(s: State, p: PartitionId) -> bool {
    s.is_child(p) && s.partitions[p].phase is Setup
}

/// Child `p` can be deleted: it has no memory and no VPs left. The root unmaps its memory with
/// time-bounded rep calls and deletes its VPs first, so DeletePartition does bounded work (an
/// owner decision).
pub open spec fn deletable(s: State, p: PartitionId) -> bool {
    &&& s.is_child(p)
    &&& s.aspace(p).is_empty()
    &&& s.partitions[p].vps.is_empty()
}

/// Creating child `id`: it starts in setup, with the default properties and MSR policy, no
/// hypercall policy, a cleared hypercall page, no memory or VPs, and a new generation (§4.5). hv
/// keeps its APICs if `apic` (stage B).
pub open spec fn create(s: State, id: PartitionId, apic: bool) -> State {
    let child = Partition {
        phase: Phase::Setup,
        props: default_props(),
        policy: Policy { msrs: default_msrs() },
        hypercall_policy: Set::empty(),
        hypercall_page: HypercallPage { guest_os_id: 0, msr: 0, reference_tsc: 0 },
        stale: Set::empty(),
        flushes: Map::empty(),
        aspace: Map::empty(),
        large: Set::empty(),
        vps: Map::empty(),
        ept_gen: s.last_gen + 1,
        apic,
    };
    State { partitions: s.partitions.insert(id, child), last_gen: s.last_gen + 1, ..s }
}

/// The state of a frame once child `p` is gone: its metadata frames return to the free pool.
pub open spec fn released(st: FrameState, p: PartitionId) -> FrameState {
    if st == (FrameState::HvPool { user: Some(p) }) {
        FrameState::HvPool { user: None }
    } else {
        st
    }
}

/// Deleting child `p`, once it has no memory and no VPs: every CPU drops what it caches under `p`
/// (one round of NMI kicks), so its tags can be reused, its metadata frames return to the pool,
/// and its device domains go with it, so their devices are blocked.
pub open spec fn delete(s: State, p: PartitionId) -> State {
    let domains = s.domains.restrict(s.domains.dom().filter(|d: DomainId| s.domains[d].owner != p));
    State {
        frames: Map::new(s.frames.dom(), |f: Frame| released(s.frames[f], p)),
        partitions: s.partitions.remove(p),
        domains,
        devices: s.devices.restrict(
            s.devices.dom().filter(|dev: DeviceId| domains.contains_key(s.devices[dev])),
        ),
        cpus: Map::new(s.cpus.dom(), |c: CpuId| s.cpus[c].flush(p, s.last_gen)),
        ..s
    }
}

/// Setting a property of a child in setup.
pub open spec fn set_property(s: State, p: PartitionId, prop: nat, value: int) -> State {
    s.with_partition(
        p,
        Partition { props: s.partitions[p].props.insert(prop, value), ..s.partitions[p] },
    )
}

/// Setting the MSR policy of a child in setup.
pub open spec fn set_msr_policy(s: State, p: PartitionId, msrs: Set<nat>) -> State {
    s.with_partition(p, Partition { policy: Policy { msrs }, ..s.partitions[p] })
}

/// Setting the hypercall policy of a child in setup.
pub open spec fn set_hypercall_policy(s: State, p: PartitionId, codes: Set<nat>) -> State {
    s.with_partition(p, Partition { hypercall_policy: codes, ..s.partitions[p] })
}

/// Finalizing a child: its VPs can run, and its properties, policies, VPs, and their CPUID tables
/// are fixed from then on.
pub open spec fn finalize(s: State, p: PartitionId) -> State {
    s.with_partition(p, Partition { phase: Phase::Finalized, ..s.partitions[p] })
}

} // verus!
