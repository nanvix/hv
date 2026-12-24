// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partition table (§4.5, §4.8): the children that the root creates, and the partition calls
//! on them.
//!
//! A child's identifier is its slot in the table, whose capacity is hv's partition cap, the root's
//! slot included. Its metadata, its address space's tables for now, comes from hv's pool, which
//! the root fills with deposits. The table refines hv-spec's state together with hv-mm's frame
//! table, the root's EPT and identity device domain, and the CPUs and IOMMUs, and each call
//! refines its hv-spec transition. Identifiers and EPT roots are the tags under which CPUs cache a
//! child's translations, so DeletePartition has every CPU drop what it caches of the child before
//! either can be reused (T4).
//!
//! What hv picks in a call on a child's behalf depends only on the child's own state, the call's
//! inputs, and hv's allocation state (T6): CreatePartition gives the lowest free identifier
//! (`spec::lowest_unused`), and a refused map names the first of its checks that fails
//! (`spec::map_reason`). The pool, the identifier table, the frame table, and the frames of the
//! VPs' run pages, which also decide when a call fails with InsufficientMemory or InUse, are
//! resource channels that the root's calls drive. Through them, the root's calls on one
//! partition's behalf can change the outcomes of its calls on another's. They carry only the
//! root's decisions, never register state, and they lie outside T6, like timing.

use alloc::vec::Vec;
use hv_abi_verus::tlfs::REFERENCE_TIME_HZ;
use hv_mm::frames::Frames;
use hv_mm::table::Owner;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::ports::spec::pool_of;
use crate::ports::{AddressSpace, Iommu, RootEpt, Shootdown, Vps};
#[cfg(verus_only)]
use hv_hwspec::addr::PhysMem;
#[cfg(verus_only)]
use hv_mm::table::PARTITIONS;
#[cfg(verus_only)]
use hv_paging::table::spec::agrees;
#[cfg(verus_only)]
use hv_shootdown::protocol::ShootdownProtocol;
#[cfg(verus_only)]
use hv_spec::abi::apic::ids_unique;
#[cfg(verus_only)]
use hv_spec::hypercall::fast_path::needs_met;
#[cfg(verus_only)]
use hv_spec::hypercall::partition::{create, delete, finalize, has_room, in_setup, set_property};
#[cfg(verus_only)]
use hv_spec::hypercall::{Call, Output, output, valid};
#[cfg(verus_only)]
use hv_spec::invariant::inv;
#[cfg(verus_only)]
use hv_spec::prim::ROOT;
use hv_spec::prim::{Frame, Gfn, Mapping, PartitionId};
use hv_spec::state::State;
#[cfg(verus_only)]
use hv_spec::state::proofs::lemma_hidden_pages;
#[cfg(verus_only)]
use hv_spec::state::{hidden_pages, root_domain, root_space};
#[cfg(verus_only)]
use hv_spec::system::init;
#[cfg(verus_only)]
use spec::{
    abi_properties, boot_params, boot_platform, frame_of, incarnated, map_refused, ones_ok, pended,
    pends, pool_moves, released, retyped, root_ram, started, unlink,
};

pub mod boot;
#[cfg(verus_keep_ghost)]
mod coverage;
mod hypercall_page;
pub mod memory;
#[cfg(verus_keep_ghost)]
pub(crate) mod o1;
pub mod policy;
pub mod pool;
#[cfg(verus_keep_ghost)]
mod pool_side;
#[cfg(verus_keep_ghost)]
pub mod proofs;
pub mod retype;
#[cfg(verus_keep_ghost)]
pub mod spec;
pub mod stats;
#[cfg(verus_keep_ghost)]
mod t4;
#[cfg(test)]
mod tests;
pub mod vp;

verus! {

/// The TSC offset property (hv-abi's `Property::TSC_OFFSET`).
pub const TSC_OFFSET: u32 = 1;

/// The property of the frequency on which a stage B child's APIC timers count (hv-abi's
/// `Property::APIC_FREQUENCY`).
pub const APIC_FREQUENCY: u32 = 0x3_0004;

/// The enlightenments' fast paths that hv has on a platform whose TSC runs at `hz` Hz, by bit
/// (hv-abi's `discovery::FastPaths`, and hv-spec's `Platform::fast_paths`): fast path 0, the
/// hypercall page; 1, the remote TLB flush; 3, the VP index; 4, reference time, only where the TSC
/// runs faster than reference time's 10 MHz (hv-abi's `tlfs::REFERENCE_TIME_HZ`), so that the
/// reference TSC page's scale fits in 64 bits (hv-spec's `inv_platform`); and 5, the MTRRs. Their
/// MSRs are among hv-abi's handleable ones, and only the flush takes hypercalls.
pub open spec fn fast_paths_at(hz: nat) -> nat {
    if hz > REFERENCE_TIME_HZ as nat {
        0x3b
    } else {
        0x2b
    }
}

/// `fast_paths_at` for a TSC of `hz` Hz, which hv's discovery reports and `Partitions::new`
/// keeps.
pub fn fast_paths(hz: u64) -> (r: u64)
    ensures
        r as nat == fast_paths_at(hz as nat),
        r < 0x40,
{
    if hz > REFERENCE_TIME_HZ {
        0x3b
    } else {
        0x2b
    }
}

/// The precondition of a call that the state doesn't meet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// The partition isn't a child, or for GetPartitionProperty and QueryGpaPages, isn't a
    /// partition.
    Partition,
    /// The child's phase doesn't allow the call.
    State,
    /// The partition has no such property, or the call can't set it.
    Property,
    /// The property's value is out of its range: an APIC timer's frequency that isn't below the
    /// TSC's.
    Value,
    /// The property needs hv's APIC for the partition's VPs (stage B), which it doesn't have.
    Feature,
    /// An input doesn't fit the state: rights without read, a guest frame beyond the child's
    /// address width, or an unmapped guest frame to protect.
    Parameter,
    /// What the call would use is in use: the guest frame is mapped, the frame is shared or a
    /// VP's run page, the child to delete still maps guest frames or has VPs, the VP to create
    /// exists, or the child whose APIC timers' frequency the call sets has a VP.
    InUse,
    /// The frame isn't the root's RAM.
    Access,
    /// The pool has no free frame to withdraw, or the table no free slot for a child: hv holds as
    /// many partitions as its cap, the root's included.
    NoResources,
    /// The VP index is at or above the most VPs that a child can have, or the child has no such
    /// VP.
    VpIndex,
    /// The VP that the call needs idle runs.
    VpState,
    /// A register can't hold the value that the call gives it.
    RegisterValue,
    /// A CPUID entry sets a feature that hv can't virtualize.
    Cpuid,
    /// A CPUID entry of leaf 0Dh sets an XSAVE feature that hv can't virtualize.
    CpuidXsave,
    /// The pages that the call lists can't hold the VP's state.
    Buffer,
}

/// Why a call failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The call isn't valid in the current state (hv-spec's `Invalid`).
    Invalid(Reason),
    /// The call is valid, but hv has no free pool frame for the metadata it needs (hv-spec's
    /// `InsufficientMemory`).
    InsufficientMemory,
}

/// A child's lifecycle phase.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    /// Being set up by its VMM.
    Setup,
    /// Finalized: its VPs can run.
    Finalized,
}

/// A child partition.
pub struct Child<A> {
    phase: Phase,
    space: A,
    /// The TSC offset that the VMM set, if any; it's 0 until then.
    tsc_offset: Option<u64>,
    /// The frequency of its VPs' APIC timers, in Hz, which only a stage B child's VMM can set,
    /// before the first VP; it's 0 until then.
    apic_frequency: u64,
    /// The guest pages that the space maps, and the pool frames that its tables hold: GetStats'
    /// counts, which nothing else reads.
    mapped: u64,
    tables: u64,
    /// Whether it's a stage B partition, with hv's APIC for its VPs (docs/abi.md, "Stage B"),
    /// which CreatePartition sets for good from its stage B flag, which only a platform that runs
    /// stage B partitions takes (`Partitions::apic`).
    apic: bool,
    /// Whether its hypercall policy holds the remote TLB flush's calls (fast path 1), the only fast
    /// path with calls that hv can have, rather than none: SetHypercallPolicy sets it, and
    /// publishes it to its VPs' dispatches (`Vps::set_hypercall_policy`).
    flush: bool,
}

/// The root's memory: its EPT and its identity device domain, which hide the frames in the pool,
/// and whether the reps of the current VMCALL execution leave a drain of the IOTLBs for its end.
pub struct Root<E, I> {
    ept: E,
    iommu: I,
    /// Whether the reps hid frames that the IOTLBs may still cache, or revealed ones, to which an
    /// IOMMU may still hold a walk that faulted (`Root::reveal_to_devices`).
    drain: bool,
}

/// The partition table, with hv's frames, the root's memory, the EPT generations and the
/// invalidation of what the CPUs cache, and the VP directory, which the partition and memory calls
/// change together.
pub struct Partitions<A, S, E, I, V> {
    frames: Frames,
    /// The slot of each identifier; the root's, 0, stays empty.
    children: Vec<Option<Child<A>>>,
    root: Root<E, I>,
    cpus: S,
    /// The partition whose invalidation the reps of the current VMCALL execution leave for its
    /// end.
    pending: Option<u16>,
    /// The pool frames that left a child's tables since its pending invalidation began, each
    /// with that child. CPUs may still walk them through what they cache, so they stay free
    /// until that invalidation is done (T4).
    quarantine: Ghost<Map<Frame, PartitionId>>,
    /// What each partition's address space held at each of its generations: what a CPU that
    /// flushed the partition at a generation may have cached of it since (hv-shootdown's
    /// `History`).
    history: Ghost<Map<(PartitionId, nat), Map<Gfn, Mapping>>>,
    /// For each partition and generation, the memory of the partition's EPT that was current when
    /// the generation came: a CPU that flushed the partition at that generation reads it or later
    /// ones.
    from: Ghost<spec_fn(PartitionId, nat) -> nat>,
    /// The children's phases and VPs, as DispatchVp finds them without the table's lock.
    vps: V,
    /// The TSC's frequency in Hz, which hv calibrated at boot: hv has the enlightenments' fast
    /// paths that it allows (`fast_paths`), and an APIC timer's frequency is below it.
    tsc_hz: u64,
    /// Whether the platform runs stage B partitions (hv-spec's `Platform::apic`), which hv fixes
    /// at boot, as its discovery leaf reports: CreatePartition takes the stage B flag only then.
    apic: bool,
    /// The root's generation when its invalidation was last done: every CPU that runs the root
    /// flushed it at that generation or a later one.
    root_flushed: Ghost<nat>,
    /// For each partition, the memory of its EPT that was current when hv last released the tables
    /// that its changes dropped: every table that they dropped since is quarantined (T4).
    released: Ghost<spec_fn(PartitionId) -> nat>,
    /// How many children have held each identifier: a child that takes one after a deletion is
    /// another child, whose EPT is new (`o1::call`).
    incarnations: Ghost<spec_fn(PartitionId) -> nat>,
}

/// Whether the frame table marks every frame of the root EPT's reserve as hv's: `in_hv` over the
/// reserve's span. Its own query, so that `new`'s takes the reserve's fact whole.
fn ept_in_hv<E: RootEpt>(frames: &Frames, ept: &E) -> (r: bool)
    requires
        frames.wf(),
        ept.wf(),
    ensures
        r == forall|f: Frame| #[trigger]
            ept.reserve().contains(f) ==> frames@.contains_key(f) && frames@[f] is Hv,
{
    let (start, end) = ept.reserve_span();
    let r = in_hv(frames, start, end);
    proof {
        if r {
            assert forall|f: Frame| #[trigger]
                ept.reserve().contains(f) implies frames@.contains_key(f) && frames@[f] is Hv by {
                assert(start <= f < end);
            }
        } else {
            let g = choose|g: Frame|
                start <= g < end && !(#[trigger] frames@.contains_key(g) && frames@[g] is Hv);
            assert(ept.reserve().contains(g));
        }
    }
    r
}

/// `ept_in_hv` for the root's identity domain's reserve.
fn iommu_in_hv<I: Iommu>(frames: &Frames, iommu: &I) -> (r: bool)
    requires
        frames.wf(),
        iommu.wf(),
    ensures
        r == forall|f: Frame| #[trigger]
            iommu.reserve().contains(f) ==> frames@.contains_key(f) && frames@[f] is Hv,
{
    let (start, end) = iommu.reserve_span();
    let r = in_hv(frames, start, end);
    proof {
        if r {
            assert forall|f: Frame| #[trigger]
                iommu.reserve().contains(f) implies frames@.contains_key(f) && frames@[f] is Hv by {
                assert(start <= f < end);
            }
        } else {
            let g = choose|g: Frame|
                start <= g < end && !(#[trigger] frames@.contains_key(g) && frames@[g] is Hv);
            assert(iommu.reserve().contains(g));
        }
    }
    r
}

/// Whether the frame table marks every frame from `start` up to `end` as hv's.
fn in_hv(frames: &Frames, start: u64, end: u64) -> (r: bool)
    requires
        frames.wf(),
    ensures
        r == forall|g: Frame|
            start <= g < end ==> #[trigger] frames@.contains_key(g) && frames@[g] is Hv,
{
    let mut f = start;
    while f < end
        invariant
            frames.wf(),
            start <= f,
            // Either conjunct's term triggers the invariant: the loop's step needs it for frames
            // below `f`, whichever conjunct the solver falsifies first.
            forall|g: Frame|
                #![trigger frames@.contains_key(g)]
                #![trigger frames@[g]]
                start <= g < f ==> frames@.contains_key(g) && frames@[g] is Hv,
        decreases end - f,
    {
        if f >= frames.table().frames() {
            proof {
                assert(!frames@.contains_key(f as nat));
            }
            return false;
        }
        match frames.table().owner(f) {
            Owner::Hv => {
                proof {
                    assert(frames@.contains_key(f as nat) && frames@[f as nat] is Hv);
                }
            },
            _ => {
                proof {
                    assert(!(frames@[f as nat] is Hv));
                }
                return false;
            },
        }
        f += 1;
    }
    true
}

/// Whether the frame table marks frame `f` as hv's.
fn is_hv(frames: &Frames, f: u64) -> (r: bool)
    requires
        frames.wf(),
    ensures
        r == (frames@.contains_key(f as nat) && frames@[f as nat] is Hv),
{
    if f >= frames.table().frames() {
        proof {
            assert(!frames@.contains_key(f as nat));
        }
        return false;
    }
    match frames.table().owner(f) {
        Owner::Hv => {
            proof {
                assert(frames@.contains_key(f as nat) && frames@[f as nat] is Hv);
            }
            true
        },
        _ => {
            proof {
                assert(!(frames@[f as nat] is Hv));
            }
            false
        },
    }
}

/// Whether the frame table marks frame `f` as reserved: firmware memory or MMIO that the root may
/// access.
fn is_reserved(frames: &Frames, f: u64) -> (r: bool)
    requires
        frames.wf(),
    ensures
        r == (frames@.contains_key(f as nat) && frames@[f as nat] is Reserved),
{
    if f >= frames.table().frames() {
        proof {
            assert(!frames@.contains_key(f as nat));
        }
        return false;
    }
    match frames.table().owner(f) {
        Owner::Reserved => {
            proof {
                assert(frames@.contains_key(f as nat) && frames@[f as nat] is Reserved);
            }
            true
        },
        _ => {
            proof {
                assert(!(frames@[f as nat] is Reserved));
            }
            false
        },
    }
}

/// Whether the frame table and the platform meet what hv-spec's initial states say of the frame
/// of all ones `ones`, segment 0's ECAM frame `ecam`, and the hidden functions `hidden`
/// (`ones_ok`): the frame is reserved, and the hidden functions have an ECAM window whose pages
/// for them are hv's, and the frame of all ones that the root reads there.
#[allow(clippy::len_zero, reason = "vstd specifies no slice's `is_empty`")]
fn ones_fit(frames: &Frames, ones: Option<u64>, ecam: Option<u64>, hidden: &[u16]) -> (r: bool)
    requires
        frames.wf(),
    ensures
        r == ones_ok(frames@, ones, ecam, hidden@),
{
    let ghost platform = boot_platform(ones, ecam, hidden@);
    proof {
        lemma_hidden_pages(platform);
    }
    let fits = match ones {
        Some(o) => is_reserved(frames, o),
        // The root reads the frame of all ones at the hidden functions' ECAM pages.
        None => hidden.len() == 0,
    };
    if !fits {
        return false;
    }
    let e = match ecam {
        Some(e) => e,
        None => {
            proof {
                assert(hidden_pages(platform) =~= Set::empty());
            }
            return hidden.len() == 0;
        },
    };
    let n = frames.table().frames();
    proof {
        assert forall|f: Frame| #[trigger] frames@.contains_key(f) implies f < n by {}
    }
    let mut i: usize = 0;
    while i < hidden.len()
        invariant
            frames.wf(),
            forall|f: Frame| #[trigger] frames@.contains_key(f) ==> f < n,
            platform == boot_platform(ones, ecam, hidden@),
            ecam == Some(e),
            ones matches Some(o) ==> frames@.contains_key(o as nat)
                && frames@[o as nat] is Reserved,
            ones is Some || hidden@.len() == 0,
            forall|f: Frame| #[trigger]
                hidden_pages(platform).contains(f) <==> exists|k: int|
                    0 <= k < hidden@.len() && f == e
                        + #[trigger] platform.root_intercepts.hidden[k],
            i <= hidden@.len(),
            forall|k: int|
                0 <= k < i ==> frames@.contains_key(
                    (e + #[trigger] platform.root_intercepts.hidden[k]) as nat,
                ) && frames@[(e + platform.root_intercepts.hidden[k]) as nat] is Hv,
        decreases hidden.len() - i,
    {
        let d = hidden[i];
        assert(platform.root_intercepts.hidden[i as int] == d as nat);
        assert(hidden_pages(platform).contains((e + d) as nat));
        if d as u64 > u64::MAX - e || e + d as u64 >= n {
            proof {
                assert(!frames@.contains_key((e + d) as nat));
            }
            return false;
        }
        let page = e + d as u64;
        if !is_hv(frames, page) {
            return false;
        }
        proof {
            assert((e + platform.root_intercepts.hidden[i as int]) as nat == page as nat);
        }
        i += 1;
    }
    proof {
        assert forall|f: Frame| #[trigger]
            hidden_pages(platform).contains(f) implies frames@.contains_key(f)
            && frames@[f] is Hv by {
            let k = choose|k: int|
                0 <= k < hidden@.len() && f == e + #[trigger] platform.root_intercepts.hidden[k];
        }
    }
    true
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// The table at boot, with slots for `capacity` identifiers, the root's included, which is the
    /// platform's partition cap; the root's EPT and identity domain: the root's space and identity
    /// domain (`root_space`, `root_domain`) on a platform whose frame of all ones is `ones`, whose
    /// ECAM frame for segment 0 is `ecam`, and whose root's port policy hides the PCI functions
    /// `hidden` (`boot_platform`), which hid the pool's frames, with no IOTLB caching a hidden
    /// frame; the generations, where only the root has one; and the VP directory, with no child.
    /// It refines every initial state of hv-spec with hv's frames, that cap, those generations, and
    /// that frame of all ones, ECAM frame and hidden functions, on a platform whose TSC runs at
    /// `tsc_hz` Hz, which bounds a partition's `APIC_FREQUENCY`, with the enlightenments' fast
    /// paths that hv has at that frequency (`fast_paths`), which its discovery leaf reports, and
    /// that runs stage B partitions if `apic`. It refuses what hv-spec's initial states can't have
    /// (`ones_ok`): a frame of all ones that isn't reserved, hidden functions without an ECAM frame
    /// or a frame of all ones, or an ECAM page of theirs that isn't hv's. The root's generation
    /// begins at its EPT's last memory, so its EPT is `settled`, and it has no child and nothing
    /// quarantined, so physical memory holds every table once it holds the root's current EPT
    /// memory (`lemma_system_base`). The table keeps the shootdown port that it's given, so
    /// a state of hv-shootdown's protocol agrees with it once it agrees with the port's view
    /// (`agrees`). It refuses an EPT whose root table isn't
    /// one of hv's frames: no partition's EPT may share it, since CPUs tag what they cache with it
    /// (T4). It also refuses an EPT or a domain whose reserve, where its tables come from, the boot
    /// pool in hv, holds a frame that isn't in hv's own memory: no guest or device may write a
    /// table that CPUs or IOMMUs walk (T4's O1). The table keeps `iommu` as the root's identity
    /// domain (`domain`), so boot's traces of the IOMMUs reach it (`o1::takeover`). The children's
    /// address spaces lie below a bound that the VP directory's nested roots may reach: both come
    /// from the physical-address width that hv's CPUs share.
    #[allow(
        clippy::too_many_arguments,
        reason = "the table's frames, ports, and capacity, and the platform's frame of all ones, ECAM frame, hidden functions, TSC frequency, and stage"
    )]
    pub fn new(
        frames: Frames,
        capacity: usize,
        cpus: S,
        ept: E,
        iommu: I,
        vps: V,
        ones: Option<u64>,
        ecam: Option<u64>,
        hidden: &[u16],
        tsc_hz: u64,
        apic: bool,
    ) -> (table: Option<Self>)
        requires
            frames.wf(),
            1 <= capacity <= PARTITIONS,
            ept.wf(),
            iommu.wf(),
            ept.view() == root_space(frames@, boot_platform(ones, ecam, hidden@)),
            iommu.view() == root_domain(frames@, boot_platform(ones, ecam, hidden@)),
            iommu.stale().is_empty(),
            forall|f: Frame|
                #![trigger frames@[f]]
                frames@.contains_key(f) && frames@[f] is HvPool ==> ept.hidden().contains(f)
                    && iommu.hidden().contains(f),
            forall|p: nat| #[trigger] cpus.generation(p) is Some <==> p == ROOT,
            forall|p: nat| !#[trigger] cpus.pending(p),
            vps.wf(),
            vps.held() is None,
            forall|p: nat| #[trigger] vps.phase(p) is None,
            forall|p: nat| #[trigger] vps.vps(p).is_empty(),
            forall|p: nat| #[trigger] vps.metadata(p).is_empty(),
            A::bound() <= V::nested_bound(),
        ensures
            table is Some <==> frames@.contains_key(ept.root_table())
                && frames@[ept.root_table()] is Hv && (forall|f: Frame| #[trigger]
                ept.reserve().contains(f) ==> frames@.contains_key(f) && frames@[f] is Hv) && (
            forall|f: Frame| #[trigger]
                iommu.reserve().contains(f) ==> frames@.contains_key(f) && frames@[f] is Hv)
                && ones_ok(frames@, ones, ecam, hidden@),
            table is Some ==> forall|s: State|
                #![trigger table->0.refines(s)]
                init(s) && boot_params(
                    s,
                    frames@,
                    capacity as nat,
                    cpus.last(),
                    cpus.generation(ROOT)->0,
                    vps.cpus(),
                    tsc_hz as nat,
                    apic,
                    vps.enterable(),
                    ones,
                    ecam,
                    hidden@,
                ) ==> table->0.refines(s),
            table is Some ==> table->0.settled(ROOT),
            table is Some ==> forall|s: ShootdownProtocol::State|
                #![trigger table->0.agrees(s)]
                s.ops == cpus.ops() && s.gens == cpus.gens() && s.last == cpus.last()
                    ==> table->0.agrees(s),
            table is Some ==> table->0.domain() == iommu,
    {
        let root_table = ept.root() / 4096;
        proof {
            assert((ept.root_table() * 4096) / 4096 == ept.root_table()) by (nonlinear_arith);
        }
        if root_table >= frames.table().frames() {
            return None;
        }
        match frames.table().owner(root_table) {
            Owner::Hv => {},
            _ => return None,
        }
        if !ept_in_hv(&frames, &ept) || !iommu_in_hv(&frames, &iommu) {
            return None;
        }
        if !ones_fit(&frames, ones, ecam, hidden) {
            return None;
        }
        let mut children = Vec::with_capacity(capacity);
        while children.len() < capacity
            invariant
                children@.len() <= capacity,
                forall|i: int| 0 <= i < children@.len() ==> children@[i] is None,
            decreases capacity - children@.len(),
        {
            children.push(None);
        }
        let root = Root { ept, iommu, drain: false };
        proof {
            root.ept.lemma_current();
        }
        let ghost generation = cpus.generation(ROOT)->0;
        let ghost view = root.ept.view();
        let ghost current = (root.ept.memories().len() - 1) as nat;
        let table = Partitions {
            frames,
            children,
            root,
            cpus,
            pending: None,
            quarantine: Ghost(Map::empty()),
            history: Ghost(Map::empty().insert((ROOT, generation), view)),
            from: Ghost(
                |p: PartitionId, t: nat|
                    if p == ROOT {
                        current
                    } else {
                        0nat
                    },
            ),
            vps,
            tsc_hz,
            apic,
            root_flushed: Ghost(generation),
            released: Ghost(|p: PartitionId| current),
            incarnations: Ghost(|p: PartitionId| 0nat),
        };
        proof {
            assert forall|s: State|
                #![trigger table.refines(s)]
                init(s) && boot_params(
                    s,
                    table.frames@,
                    capacity as nat,
                    table.cpus.last(),
                    table.cpus.generation(ROOT)->0,
                    table.vps.cpus(),
                    table.tsc_hz as nat,
                    table.apic,
                    table.vps.enterable(),
                    ones,
                    ecam,
                    hidden@,
                ) implies table.refines(s) by {
                proofs::lemma_boot_platform(table.frames@, s.platform, ones, ecam, hidden@);
                coverage::lemma_covers_new(table);
                pool_side::lemma_hidden_new(table, s.platform);
                o1::table::lemma_discs_new(table);
                o1::release::lemma_unreached_none(table);
                o1::drops::lemma_drops_new(table);
                proofs::lemma_new(table, s);
            }
            // The root's generation begins at its EPT's last memory.
            table.lemma_settled_fresh(ROOT);
        }
        Some(table)
    }

    /// The EPT root of child `p`, if `p` is a child, which a dispatch of `p`'s VPs loads. Before
    /// it enters `p`, a CPU compares the generation that it flushed for `p` with `p`'s, which the
    /// shootdown protocol holds, and flushes `p` first if it's behind (§4.5).
    pub fn ept(&self, p: u64) -> (ept: Option<u64>)
        requires
            self.wf(),
        ensures
            forall|s: State|
                #![trigger self.refines(s)]
                self.refines(s) ==> (ept is Some <==> s.is_child(p as nat)),
    {
        let i = self.slot(p)?;
        Some(self.child_at(i).space.root())
    }

    /// The root's identity domain.
    pub closed spec fn root_iommu(&self) -> I {
        self.root.iommu
    }

    /// Takes one DMA fault that the root's IOMMUs recorded, if any, and clears its record, for
    /// the diagnostic calls to log (`Iommu::took`). Nothing that hv-spec sees changes, so the
    /// table still refines the states that it refined, between calls or between the reps of a
    /// VMCALL execution.
    pub fn next_fault(&mut self) -> (fault: Option<I::Fault>)
        requires
            old(self).wf(),
        ensures
            old(self).root_iommu().took(&final(self).root_iommu(), fault),
            final(self).wf(),
            o1::call::kept(*final(self), *old(self)),
            forall|s: State|
                #![trigger final(self).refines(s)]
                old(self).refines(s) ==> final(self).refines(s),
            forall|s: State|
                #![trigger final(self).refines_reps(s)]
                old(self).refines_reps(s) ==> final(self).refines_reps(s),
    {
        let ghost before = *self;
        let fault = self.root.iommu.next_fault();
        proof {
            proofs::lemma_faults_taken(before, *self);
            o1::call::lemma_domain_same(before.root.iommu, self.root.iommu);
            o1::call::lemma_kept_root(before, *self);
        }
        fault
    }

    /// The slot of child `p`, if it's a child.
    fn slot(&self, p: u64) -> (slot: Option<usize>)
        requires
            self.wf(),
        ensures
            match slot {
                Some(i) => i == p && self.live(p as nat),
                None => !self.live(p as nat),
            },
    {
        if 0 < p && p < self.children.len() as u64 && self.children[p as usize].is_some() {
            Some(p as usize)
        } else {
            None
        }
    }

    /// Child `i`, which is live.
    fn child_at(&self, i: usize) -> (child: &Child<A>)
        requires
            self.live(i as nat),
        ensures
            *child == self.child(i as nat),
    {
        self.children[i].as_ref().unwrap()
    }

    /// The first free identifier, if any.
    fn free_slot(&self) -> (slot: Option<usize>)
        requires
            self.wf(),
        ensures
            match slot {
                Some(i) => {
                    &&& 0 < i < self.children@.len()
                    &&& !self.live(i as nat)
                    &&& forall|p: nat| 0 < p < i ==> #[trigger] self.live(p)
                },
                None => forall|p: nat| 0 < p < self.children@.len() ==> #[trigger] self.live(p),
            },
    {
        let mut i: usize = 1;
        while i < self.children.len()
            invariant
                1 <= i <= self.children@.len(),
                forall|p: nat| 0 < p < i ==> #[trigger] self.live(p),
            decreases self.children@.len() - i,
        {
            if self.children[i].is_none() {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// CreatePartition: a child in setup, a stage B one if `apic`, the call's stage B flag, with the
    /// next generation and an address space that maps nothing, whose root table comes from hv's
    /// pool. The flag needs a platform that runs stage B partitions (`apic`): elsewhere the call
    /// fails with INVALID_PARAMETER before anything else, as hv-spec's decoding refuses the flag
    /// there. Once every slot is live, hv holds as many partitions as its cap, and the call is
    /// invalid: a deposit can't help.
    pub fn create_partition(&mut self, apic: bool, pre: Ghost<State>) -> (r: (
        Result<u64, Error>,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            o1::call::kept(*final(self), *old(self)),
            apic && !pre@.platform.apic ==> r.0 == Err::<u64, Error>(
                Error::Invalid(Reason::Parameter),
            ),
            match r.0 {
                Ok(id) => {
                    &&& valid(pre@, Call::CreatePartition { apic })
                    &&& output(
                        pre@,
                        Call::CreatePartition { apic },
                        Output::Partition { id: id as nat },
                    )
                    &&& spec::lowest_unused(pre@.partitions.dom(), id as nat)
                    &&& pool_moves(create(pre@, id as nat, apic), r.1@)
                },
                Err(e) => {
                    &&& r.1@ == pre@
                    &&& match e {
                        Error::InsufficientMemory => valid(pre@, Call::CreatePartition { apic }),
                        Error::Invalid(Reason::NoResources) => !has_room(pre@),
                        Error::Invalid(Reason::Parameter) => apic && !pre@.platform.apic,
                        _ => false,
                    }
                },
            },
    {
        proof {
            proofs::lemma_staged(*self, pre@);
        }
        if apic && !self.apic {
            return (Err(Error::Invalid(Reason::Parameter)), pre);
        }
        let id = match self.free_slot() {
            Some(id) => id,
            None => {
                proof {
                    proofs::lemma_full(*self, pre@);
                }
                return (Err(Error::Invalid(Reason::NoResources)), pre);
            },
        };
        proof {
            proofs::lemma_room(*self, pre@, id as nat, apic);
            proofs::lemma_lowest(*self, pre@, id as nat);
        }
        let ghost before = *self;
        let space = match A::new(&mut self.frames, id as u16) {
            Ok(space) => space,
            Err(_) => {
                proof {
                    proofs::lemma_caches_kept(before, *self);
                    proofs::lemma_frames_kept(before, *self, pre@);
                    o1::call::lemma_kept_root(before, *self);
                }
                return (Err(Error::InsufficientMemory), pre);
            },
        };
        self.cpus.create(id as u16);
        self.vps.open(id as u16);
        self.children[id] = Some(
            Child {
                phase: Phase::Setup,
                space,
                tsc_offset: None,
                apic_frequency: 0,
                mapped: 0,
                tables: 1,
                apic,
                flush: false,
            },
        );
        // The new generation's coverage starts at the address space's current memory.
        self.history = Ghost(
            self.history@.insert(
                (id as nat, self.generation(id as nat)),
                self.child(id as nat).space.view(),
            ),
        );
        self.from = Ghost(
            started(
                self.from@,
                id as nat,
                0,
                self.generation(id as nat),
                (self.child(id as nat).space.memories().len() - 1) as nat,
            ),
        );
        // Its changes count from its EPT's current memory on, as if just released.
        self.released = Ghost(self.releasing(id as nat));
        // It's another child than any that held its identifier before.
        self.incarnations = Ghost(incarnated(self.incarnations@, id as nat));
        let ghost post = State { frames: self.frames@, ..create(pre@, id as nat, apic) };
        proof {
            self.child(id as nat).space.lemma_empty();
            stats::proofs::lemma_counted_child(self.child(id as nat));
            stats::proofs::lemma_counted_update(
                before.children@,
                id as int,
                self.children@[id as int],
            );
            proofs::lemma_none_quarantined(before);
            proofs::lemma_quarantine_kept(before, *self);
            coverage::lemma_covers_create(before, *self, id as nat);
            pool_side::lemma_taken(before, *self, pre@);
            o1::table::lemma_discs_create(before, *self, id as nat);
            o1::release::lemma_unreached_none(*self);
            self.child(id as nat).space.lemma_tables();
            o1::drops::lemma_drops_create(before, *self, id as nat);
            proofs::lemma_create(before, *self, pre@, id as nat, apic);
            o1::call::lemma_kept_create(before, *self, id as nat);
        }
        (Ok(id as u64), Ghost(post))
    }

    /// GetPartitionProperty: the value of property `prop` of partition `p`. The root's properties
    /// are always 0.
    pub fn get_property(&self, p: u64, prop: u32) -> (r: Result<u64, Error>)
        requires
            self.wf(),
            abi_properties(),
        ensures
            forall|s: State|
                #![trigger self.refines(s)]
                self.refines(s) ==> {
                    let call = Call::GetProperty { partition: p as nat, prop: prop as nat };
                    match r {
                        Ok(value) => {
                            &&& valid(s, call)
                            &&& output(s, call, Output::Value { value: value as int })
                        },
                        Err(e) => {
                            &&& !valid(s, call)
                            &&& match e {
                                Error::Invalid(Reason::Partition) => !s.partitions.contains_key(
                                    p as nat,
                                ),
                                Error::Invalid(Reason::Property) => s.partitions.contains_key(
                                    p as nat,
                                ),
                                _ => false,
                            }
                        },
                    }
                },
    {
        let (tsc_offset, apic_frequency) = if p == 0 {
            (None, 0)
        } else {
            match self.slot(p) {
                Some(i) => {
                    let child = self.child_at(i);
                    (child.tsc_offset, child.apic_frequency)
                },
                None => return Err(Error::Invalid(Reason::Partition)),
            }
        };
        if prop == APIC_FREQUENCY {
            return Ok(apic_frequency);
        }
        if prop != TSC_OFFSET {
            return Err(Error::Invalid(Reason::Property));
        }
        match tsc_offset {
            Some(value) => Ok(value),
            None => Ok(0),
        }
    }

    /// SetPartitionProperty: property `prop` of child `p`, which is in setup, becomes `value`.
    /// Every 64-bit value is a valid TSC offset. The frequency of the APIC timers is a stage B
    /// child's, below the TSC's, and only while the child has no VP.
    pub fn set_property(&mut self, p: u64, prop: u32, value: u64, pre: Ghost<State>) -> (r: (
        Result<(), Error>,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
            abi_properties(),
        ensures
            final(self).refines(r.1@),
            o1::call::kept(*final(self), *old(self)),
            ({
                let call = Call::SetProperty {
                    partition: p as nat,
                    prop: prop as nat,
                    value: value as int,
                };
                match r.0 {
                    Ok(()) => {
                        &&& valid(pre@, call)
                        &&& r.1@ == set_property(pre@, p as nat, prop as nat, value as int)
                    },
                    Err(e) => {
                        &&& !valid(pre@, call)
                        &&& r.1@ == pre@
                        &&& match e {
                            Error::Invalid(Reason::Partition) => !pre@.is_child(p as nat),
                            Error::Invalid(Reason::State) => pre@.is_child(p as nat)
                                && pre@.partitions[p as nat].phase is Finalized,
                            Error::Invalid(Reason::Property) => in_setup(pre@, p as nat) && prop
                                != TSC_OFFSET && prop != APIC_FREQUENCY,
                            Error::Invalid(Reason::Feature) => in_setup(pre@, p as nat) && prop
                                == APIC_FREQUENCY && !pre@.partitions[p as nat].apic,
                            Error::Invalid(Reason::InUse) => in_setup(pre@, p as nat) && prop
                                == APIC_FREQUENCY && !pre@.partitions[p as nat].vps.is_empty(),
                            Error::Invalid(Reason::Value) => in_setup(pre@, p as nat) && prop
                                == APIC_FREQUENCY && value >= pre@.platform.tsc_frequency,
                            _ => false,
                        }
                    },
                }
            }),
    {
        let i = match self.slot(p) {
            Some(i) => i,
            None => return (Err(Error::Invalid(Reason::Partition)), pre),
        };
        match self.child_at(i).phase {
            Phase::Setup => {},
            Phase::Finalized => return (Err(Error::Invalid(Reason::State)), pre),
        }
        if prop == APIC_FREQUENCY {
            if !self.child_at(i).apic {
                return (Err(Error::Invalid(Reason::Feature)), pre);
            }
            if !self.vps.is_empty(i as u16) {
                return (Err(Error::Invalid(Reason::InUse)), pre);
            }
            if value >= self.tsc_hz {
                return (Err(Error::Invalid(Reason::Value)), pre);
            }
        } else if prop != TSC_OFFSET {
            return (Err(Error::Invalid(Reason::Property)), pre);
        }
        let ghost before = *self;
        let child = self.children[i].take().unwrap();
        self.children[i] = Some(
            if prop == APIC_FREQUENCY {
                Child { apic_frequency: value, ..child }
            } else {
                Child { tsc_offset: Some(value), ..child }
            },
        );
        if prop == TSC_OFFSET {
            self.vps.set_tsc_offset(i as u16, value);
        }
        proof {
            assert(self.children@ =~= before.children@.update(i as int, self.children@[i as int]));
            stats::proofs::lemma_counted_slot(before, p as nat);
            stats::proofs::lemma_counted_same(before.child(p as nat), self.child(p as nat));
            stats::proofs::lemma_counted_update(
                before.children@,
                i as int,
                self.children@[i as int],
            );
            proofs::lemma_caches_kept(before, *self);
            proofs::lemma_set_property(before, *self, pre@, p as nat, prop, value as int);
            o1::call::lemma_kept_root(before, *self);
        }
        (Ok(()), Ghost(set_property(pre@, p as nat, prop as nat, value as int)))
    }

    /// FinalizePartition: child `p`'s setup ends. A child whose hypercall policy holds the remote TLB
    /// flush's calls needs the hypercall page's MSRs in its MSR policy, as fast path 1 needs fast
    /// path 0, and a stage B child's VPs must have distinct APIC IDs (docs/abi.md, "Stage B"): the
    /// call fails with INVALID_PARAMETER otherwise. Each VP of a stage B child has its APIC side
    /// written into its slot as the state after the call has the VP (`Vps::handed`).
    pub fn finalize_partition(&mut self, p: u64, pre: Ghost<State>) -> (r: (
        Result<(), Error>,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            o1::call::kept(*final(self), *old(self)),
            match r.0 {
                Ok(()) => {
                    &&& valid(pre@, Call::FinalizePartition { partition: p as nat })
                    &&& r.1@ == finalize(pre@, p as nat)
                    &&& forall|i: nat| #[trigger]
                        r.1@.partitions[p as nat].vps.contains_key(i)
                            && r.1@.partitions[p as nat].apic ==> final(self).handed(
                            p as nat,
                            i,
                            r.1@.partitions[p as nat].vps[i],
                        )
                },
                Err(e) => {
                    &&& !valid(pre@, Call::FinalizePartition { partition: p as nat })
                    &&& r.1@ == pre@
                    &&& match e {
                        Error::Invalid(Reason::Partition) => !pre@.is_child(p as nat),
                        Error::Invalid(Reason::State) => pre@.is_child(p as nat)
                            && pre@.partitions[p as nat].phase is Finalized,
                        Error::Invalid(Reason::Parameter) => in_setup(pre@, p as nat) && !(
                        needs_met(pre@.partitions[p as nat]) && ids_unique(
                            pre@.partitions[p as nat],
                        )),
                        _ => false,
                    }
                },
            },
    {
        let i = match self.slot(p) {
            Some(i) => i,
            None => return (Err(Error::Invalid(Reason::Partition)), pre),
        };
        match self.child_at(i).phase {
            Phase::Setup => {},
            Phase::Finalized => return (Err(Error::Invalid(Reason::State)), pre),
        }
        proof {
            assert(pre@.partitions[p as nat] == self.child_view(p as nat));
            o1::call::lemma_kept_refl(*self);
            hv_spec::hypercall::fast_path::proofs::lemma_needs_met_flush(pre@.partitions[p as nat]);
        }
        // The remote TLB flush's calls need the hypercall page.
        if self.child_at(i).flush && !self.vps.keeps_page(i as u16) {
            proof {
                let part = pre@.partitions[p as nat];
                assert(part.hypercall_policy == hv_spec::hypercall::fast_path::calls(1));
                assert(!hv_spec::hypercall::fast_path::page_msrs().subset_of(part.policy.msrs));
            }
            return (Err(Error::Invalid(Reason::Parameter)), pre);
        }
        // A stage B child's VPs need distinct APIC IDs.

        if self.child_at(i).apic && !self.apic_ids_unique(i, pre) {
            return (Err(Error::Invalid(Reason::Parameter)), pre);
        }
        let ghost before = *self;
        let child = self.children[i].take().unwrap();
        self.children[i] = Some(Child { phase: Phase::Finalized, ..child });
        self.vps.finalize(i as u16);
        proof {
            assert(self.children@ =~= before.children@.update(i as int, self.children@[i as int]));
            stats::proofs::lemma_counted_slot(before, p as nat);
            stats::proofs::lemma_counted_same(before.child(p as nat), self.child(p as nat));
            stats::proofs::lemma_counted_update(
                before.children@,
                i as int,
                self.children@[i as int],
            );
            proofs::lemma_caches_kept(before, *self);
            proofs::lemma_finalize(before, *self, pre@, p as nat);
            o1::call::lemma_kept_root(before, *self);
            o1::call::lemma_kept_trans(*self, before, *old(self));
        }
        (Ok(()), Ghost(finalize(pre@, p as nat)))
    }

    /// DeletePartition: child `p`, which maps nothing and has no VPs, goes away. Every CPU drops
    /// what it caches of `p`, so that `p`'s identifier and its EPT root can be reused (T4), and
    /// `p`'s last table, its EPT's root, returns to the pool: the call's work is bounded.
    pub fn delete_partition(&mut self, p: u64, pre: Ghost<State>) -> (r: (
        Result<(), Error>,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            o1::call::kept(*final(self), *old(self)),
            match r.0 {
                Ok(()) => {
                    &&& valid(pre@, Call::DeletePartition { partition: p as nat })
                    &&& r.1@ == delete(pre@, p as nat)
                    &&& pool_of(pre@.frames, p as nat).len() == 1
                },
                Err(e) => {
                    &&& !valid(pre@, Call::DeletePartition { partition: p as nat })
                    &&& r.1@ == pre@
                    &&& match e {
                        Error::Invalid(Reason::Partition) => !pre@.is_child(p as nat),
                        Error::Invalid(Reason::InUse) => pre@.is_child(p as nat),
                        _ => false,
                    }
                },
            },
    {
        let i = match self.slot(p) {
            Some(i) => i,
            None => return (Err(Error::Invalid(Reason::Partition)), pre),
        };
        if !self.child_at(i).space.is_empty() || !self.vps.is_empty(i as u16) {
            return (Err(Error::Invalid(Reason::InUse)), pre);
        }
        proof {
            self.child(p as nat).space.lemma_empty();
            assert(self.vps.metadata(p as nat) =~= Set::empty());
            assert(self.metadata(p as nat) =~= self.child(p as nat).space.tables());
            assert(pool_of(pre@.frames, p as nat) == self.metadata(p as nat));
        }
        let ghost before = *self;
        let child = self.children[i].take().unwrap();
        self.cpus.retire(i as u16);
        self.vps.close(i as u16);
        child.space.destroy(&mut self.frames, i as u16);
        proof {
            stats::proofs::lemma_counted_update(before.children@, i as int, None);
            assert(self.children@ == before.children@.update(i as int, None));
            proofs::lemma_none_quarantined(before);
            proofs::lemma_caches_kept(before, *self);
            proofs::lemma_delete(before, *self, child, pre@, p as nat);
            o1::call::lemma_kept_root(before, *self);
        }
        (Ok(()), Ghost(delete(pre@, p as nat)))
    }
}

} // verus!

#[cfg(test)]
impl<A, S, E, I, V> Partitions<A, S, E, I, V> {
    /// The VP directory, for tests elsewhere in the crate that run its VPs.
    pub(crate) fn directory(&mut self) -> &mut V {
        &mut self.vps
    }
}
