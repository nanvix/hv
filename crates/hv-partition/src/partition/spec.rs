// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_shootdown::refinement::covered;
use hv_spec::hypercall::fast_path::calls;
use hv_spec::hypercall::memory::in_page;
use hv_spec::hypercall::partition::{default_msrs, default_props, property_valid};
use hv_spec::intercepts::RootIntercepts;
use hv_spec::prim::*;
use hv_spec::state::{
    Activity, Domain, FrameState, Partition, Platform, Policy, State, Vp, hidden_pages,
};
use vstd::prelude::*;

use super::*;
use crate::ports::spec::{hypercall_stored, pool_of, stage_b, tsc_stored};
use crate::ports::vps::MAX_VPS;
use crate::ports::{MAX_GFN, Stores};
use hv_abi_verus::policy::{MSR_HYPERCALL, MSR_REFERENCE_TSC};
use hv_spec::exit::time::tsc_page_gfn;
use hv_spec::exit::{page_enabled, page_gfn};
use hv_spec::state::Backend;

verus! {

impl View for Phase {
    type V = hv_spec::state::Phase;

    open spec fn view(&self) -> hv_spec::state::Phase {
        match *self {
            Phase::Setup => hv_spec::state::Phase::Setup,
            Phase::Finalized => hv_spec::state::Phase::Finalized,
        }
    }
}

/// What v0 has of the components that no partition or memory call creates: one device domain,
/// the root's identity domain, no interrupt routes, and no run pages of the root's VPs.
pub open spec fn v0(s: State) -> bool {
    &&& s.domains.dom() == set![ROOT_DOMAIN]
    &&& s.routes.is_empty()
    &&& s.partitions.contains_key(ROOT) ==> forall|i: VpIndex| #[trigger]
        s.partitions[ROOT].vps.contains_key(i) ==> s.partitions[ROOT].vps[i].run_page.is_empty()
}

/// `platform` runs stage B partitions exactly if `apic`, the table's setting (`represents`). It's
/// opaque, so that the proofs that only carry the refinement over a step that keeps the platform
/// don't unfold it: only those that need the platform's stage reveal it, CreatePartition's and the
/// table's boot. It holds whichever the stage, so no proof can lean on stage B being off.
#[verifier::opaque]
pub open spec fn staged(platform: Platform, apic: bool) -> bool {
    platform.apic == apic
}

/// A partition's properties, with TSC offset `tsc_offset` if it's set, and APIC timer frequency
/// `apic_frequency`, whose default is 0.
pub open spec fn props(tsc_offset: Option<u64>, apic_frequency: u64) -> Map<nat, int> {
    let with_offset = match tsc_offset {
        Some(value) => default_props().insert(TSC_OFFSET as nat, value as int),
        None => default_props(),
    };
    if apic_frequency == 0 {
        with_offset
    } else {
        with_offset.insert(APIC_FREQUENCY as nat, apic_frequency as int)
    }
}

/// The TLFS call codes `codes` (hv-spec's `decode::policy::tlfs_codes`).
pub open spec fn code_set(codes: Seq<u16>) -> Set<nat>
    decreases codes.len(),
{
    if codes.len() == 0 {
        Set::empty()
    } else {
        code_set(codes.drop_last()).insert(codes.last() as nat)
    }
}

/// What hv-abi fixes about the partitions' properties, both 0 by default: the TSC offset, which
/// takes any 64-bit value, and the frequency of the APIC timers, which a stage B partition without
/// a VP takes, below the TSC's. hv-spec's ABI definitions imply it, so the calls that need it take
/// it as a precondition, which their caller discharges.
pub open spec fn abi_properties() -> bool {
    &&& default_props() == Map::<nat, int>::empty().insert(TSC_OFFSET as nat, 0).insert(
        APIC_FREQUENCY as nat,
        0,
    )
    &&& forall|s: State, p: PartitionId, prop: nat, value: int| #[trigger]
        property_valid(s, p, prop, value) == if prop == APIC_FREQUENCY as nat {
            &&& s.partitions[p].apic
            &&& s.partitions[p].vps.is_empty()
            &&& 0 <= value < s.platform.tsc_frequency
        } else {
            prop == TSC_OFFSET as nat && 0 <= value < 0x1_0000_0000_0000_0000
        }
}

/// The reps of the current VMCALL execution, which leave the invalidation in `pending` for its
/// end, leave one of partition `p`.
pub open spec fn pends(pending: Option<u16>, p: PartitionId) -> bool {
    match pending {
        Some(q) => q as nat == p,
        None => false,
    }
}

/// Frame `f` is RAM that the root reaches: its own, or shared with a child.
pub open spec fn root_ram(s: State, f: Frame) -> bool {
    s.frames.contains_key(f) && (s.frames[f] is Root || s.frames[f] is Shared)
}

/// Frame `f` is a pool frame that holds a partition's metadata: hv uses it.
pub open spec fn holds_metadata(frames: Map<Frame, FrameState>, f: Frame) -> bool {
    frames.contains_key(f) && frames[f] is HvPool && frames[f]->user is Some
}

/// Child `part` maps guest page `gfn` to frame `f` with write access: where hv writes a page that
/// the child's MSR places at `gfn`, the hypercall page or the reference TSC page.
pub open spec fn mapped_writable(part: Partition, gfn: Gfn, f: Frame) -> bool {
    &&& part.aspace.contains_key(gfn)
    &&& part.aspace[gfn].frame == f
    &&& part.aspace[gfn].perms.write
}

/// A page's MSR that changes from `old` to `msr` places the page anew: `msr` enables it, where
/// `old` doesn't enable it at the same guest page (hv-spec's `exit::page_mapped`). The hypercall
/// MSR and the reference TSC MSR place their pages by the same bits (`time::tsc_page_mapped`).
pub open spec fn places(old: nat, msr: nat) -> bool {
    page_enabled(msr) && !(page_enabled(old) && page_gfn(old) == page_gfn(msr))
}

/// A WRMSR of synthetic MSR `msr` with `value` places child `part`'s hypercall page or reference
/// TSC page anew (`places`): where hv writes the page.
pub open spec fn page_placed(part: Partition, msr: u32, value: nat) -> bool {
    ||| msr == MSR_HYPERCALL && places(part.hypercall_page.msr, value)
    ||| msr == MSR_REFERENCE_TSC && places(part.hypercall_page.reference_tsc, value)
}

/// `s` is the evidence of the stores of the page that a WRMSR of `msr` with `value` places for
/// child `part` (`page_placed`), where the TSC counts `hz` Hz and hv's processors' backend is
/// `backend`: into the frame that the child maps with write access at the guest page that `value`
/// names, the hypercall page's code, or a reference TSC page with the scale for that TSC
/// (`ports::spec::hypercall_stored`, `ports::spec::tsc_stored`).
pub open spec fn page_stored(
    part: Partition,
    msr: u32,
    value: nat,
    hz: nat,
    backend: Backend,
    s: Stores,
) -> bool {
    if msr == MSR_HYPERCALL {
        mapped_writable(part, page_gfn(value), s.page() as nat) && hypercall_stored(s, backend)
    } else {
        mapped_writable(part, tsc_page_gfn(value), s.page() as nat) && tsc_stored(s, hz)
    }
}

/// Frame number `f`, if any, as hv-spec numbers frames.
pub open spec fn frame_of(f: Option<u64>) -> Option<nat> {
    match f {
        Some(f) => Some(f as nat),
        None => None,
    }
}

/// A platform whose frame of all ones is `ones`, whose ECAM frame for segment 0 is `ecam`, and
/// whose root's port policy hides the PCI functions `hidden`, by DeviceID: what the root's space
/// and identity domain read of a platform (`root_space`, `root_domain`). The rest is any.
pub open spec fn boot_platform(ones: Option<u64>, ecam: Option<u64>, hidden: Seq<u16>) -> Platform {
    Platform {
        ones: frame_of(ones),
        ecam: frame_of(ecam),
        root_intercepts: RootIntercepts {
            hidden: hidden.map_values(|d: u16| d as nat),
            ..arbitrary()
        },
        ..arbitrary()
    }
}

/// The parameters of hv-spec's state `s` that `Partitions::new`'s refinement takes, and boot's
/// record states (`Boot::starts`): hv's frames `frames`, the partition cap `cap`, the port's last
/// generation `last` and the root's `root_gen`, CPUs 0 to `cpus`, the TSC's frequency `tsc_hz`
/// and the enlightenments' fast paths for it, whether the platform runs stage B partitions `apic`,
/// the VP states that the CPUs can enter `enterable`, the frame of all ones `ones`, the ECAM frame
/// `ecam`, and the hidden functions `hidden`.
pub open spec fn boot_params(
    s: State,
    frames: Map<Frame, FrameState>,
    cap: nat,
    last: nat,
    root_gen: nat,
    cpus: nat,
    tsc_hz: nat,
    apic: bool,
    enterable: ISet<(Regs, Activity)>,
    ones: Option<u64>,
    ecam: Option<u64>,
    hidden: Seq<u16>,
) -> bool {
    &&& s.frames == frames
    &&& s.platform.partition_cap == cap
    &&& s.last_gen == last
    &&& s.partitions[ROOT].ept_gen == root_gen
    &&& s.cpus.dom() == Set::<nat>::range(0, cpus)
    &&& s.platform.fast_paths == fast_paths_at(tsc_hz)
    &&& s.platform.tsc_frequency == tsc_hz
    &&& s.platform.apic == apic
    &&& s.platform.enterable == enterable
    &&& s.platform.ones == frame_of(ones)
    &&& s.platform.ecam == frame_of(ecam)
    &&& s.platform.root_intercepts.hidden == hidden.map_values(|d: u16| d as nat)
}

/// What hv-spec's initial states say of the frame of all ones `ones` and of the ECAM pages of the
/// hidden functions `hidden` (`system::init`, `invariant::inv_platform`): the frame is reserved,
/// a platform that hides a function has an ECAM frame `ecam` and the frame of all ones, which the
/// root reads at their pages, and every hidden page is hv's.
pub open spec fn ones_ok(
    frames: Map<Frame, FrameState>,
    ones: Option<u64>,
    ecam: Option<u64>,
    hidden: Seq<u16>,
) -> bool {
    &&& ones matches Some(o) ==> frames.contains_key(o as nat) && frames[o as nat] is Reserved
    &&& hidden.len() > 0 ==> ecam is Some && ones is Some
    &&& forall|f: Frame| #[trigger]
        hidden_pages(boot_platform(ones, ecam, hidden)).contains(f) ==> frames.contains_key(f)
            && frames[f] is Hv
}

/// What `reason` says about a map rep of guest frame `g` of child `p` to frame `f` with rights
/// `perms`, a large page from there on if `large`, that isn't valid in `s`.
pub open spec fn map_refused(
    s: State,
    p: PartitionId,
    g: Gfn,
    f: Frame,
    perms: Perms,
    large: bool,
    reason: Reason,
) -> bool {
    match reason {
        Reason::Partition => !s.is_child(p),
        Reason::Parameter => if large {
            !perms.wf() || g % LARGE_PAGE_FRAMES != 0 || f % LARGE_PAGE_FRAMES != 0 || g
                + LARGE_PAGE_FRAMES > MAX_GFN as nat
        } else {
            !perms.wf() || g >= MAX_GFN as nat
        },
        Reason::InUse => if large {
            ||| s.is_child(p) && exists|x: Gfn|
                in_page(g, x) && #[trigger] s.aspace(p).contains_key(x)
            ||| exists|h: Frame|
                in_page(f, h) && #[trigger] s.frames.contains_key(h) && s.frames[h] is Shared
            ||| exists|h: Frame| in_page(f, h) && #[trigger] s.in_run_page(h)
        } else {
            ||| s.is_child(p) && s.aspace(p).contains_key(g)
            ||| s.frames.contains_key(f) && s.frames[f] is Shared
            ||| s.in_run_page(f)
        },
        Reason::Access => if large {
            exists|h: Frame| in_page(f, h) && !#[trigger] root_ram(s, h)
        } else {
            !root_ram(s, f)
        },
        _ => false,
    }
}

/// Which frames are in VPs' run pages in `s`, any partition's: the root picks them in CreateVp.
pub open spec fn run_pages(s: State) -> spec_fn(Frame) -> bool {
    |f: Frame| s.in_run_page(f)
}

/// The reason that hv gives for a map rep of guest frame `g` to frame `f` with rights `perms`, a
/// large page from there on if `large`, that isn't valid: the first of its checks that fails, in
/// their order. hv-spec lets hv name any precondition that fails. hv's pick depends only on what
/// this reads (T6): whether the partition is a child, its address space `aspace`, the frame
/// table `frames`, which frames are in VPs' run pages (`run_page`), and the rep's inputs.
pub open spec fn map_reason(
    child: bool,
    aspace: Map<Gfn, Mapping>,
    frames: Map<Frame, FrameState>,
    run_page: spec_fn(Frame) -> bool,
    g: Gfn,
    f: Frame,
    perms: Perms,
    large: bool,
) -> Reason {
    if !child {
        Reason::Partition
    } else if large {
        large_map_reason(aspace, frames, run_page, g, f, perms)
    } else if !perms.wf() || g >= MAX_GFN as nat {
        Reason::Parameter
    } else if aspace.contains_key(g) || (frames.contains_key(f) && (frames[f] is Shared || (
    frames[f] is Root && run_page(f)))) {
        Reason::InUse
    } else {
        Reason::Access
    }
}

/// `map_reason` for a large map.
#[verifier::opaque]
pub open spec fn large_map_reason(
    aspace: Map<Gfn, Mapping>,
    frames: Map<Frame, FrameState>,
    run_page: spec_fn(Frame) -> bool,
    g: Gfn,
    f: Frame,
    perms: Perms,
) -> Reason {
    if !perms.wf() || g % LARGE_PAGE_FRAMES != 0 || f % LARGE_PAGE_FRAMES != 0 || g
        + LARGE_PAGE_FRAMES > MAX_GFN as nat {
        Reason::Parameter
    } else if exists|x: Gfn| in_page(g, x) && #[trigger] aspace.contains_key(x) {
        Reason::InUse
    } else if exists|h: Frame| in_page(f, h) && !#[trigger] frames.contains_key(h) {
        Reason::Access
    } else {
        large_frames_reason(frames, run_page, f, 0)
    }
}

/// The reason for the frames of a large map from frame `f` on, from the `k`-th one on, which
/// `frames` holds: at the first one that isn't the root's alone and in no VP's run page, InUse if
/// it's shared or in a run page, and Access otherwise.
#[verifier::opaque]
pub open spec fn large_frames_reason(
    frames: Map<Frame, FrameState>,
    run_page: spec_fn(Frame) -> bool,
    f: Frame,
    k: nat,
) -> Reason
    decreases LARGE_PAGE_FRAMES - k,
{
    if k < LARGE_PAGE_FRAMES {
        if frames[f + k] is Root && !run_page(f + k) {
            large_frames_reason(frames, run_page, f, k + 1)
        } else if frames[f + k] is Shared || frames[f + k] is Root {
            Reason::InUse
        } else {
            Reason::Access
        }
    } else {
        Reason::Access
    }
}

/// `id` is the lowest identifier that isn't the root's and isn't in `ids`, the identifiers in use:
/// the one that CreatePartition gives a new child, which depends on `ids` alone (T6).
pub open spec fn lowest_unused(ids: Set<PartitionId>, id: PartitionId) -> bool {
    &&& id != ROOT
    &&& !ids.contains(id)
    &&& forall|q: PartitionId| 0 < q < id ==> #[trigger] ids.contains(q)
}

/// The TSC offset of a child whose VMM set `tsc_offset`, if it did: 0 until then.
pub open spec fn tsc_offset_of(tsc_offset: Option<u64>) -> u64 {
    match tsc_offset {
        Some(value) => value,
        None => 0,
    }
}

/// `after` is the VP directory `before` with the phase of slot `p` set to `phase`, and nothing else
/// changed but `p`'s TSC offset, MSR policy, and hypercall page.
pub open spec fn rephased<V: Vps>(
    before: V,
    after: V,
    p: PartitionId,
    phase: Option<hv_spec::state::Phase>,
) -> bool {
    &&& after.wf()
    &&& after.phase(p) == phase
    &&& forall|q: PartitionId| q != p ==> #[trigger] after.phase(q) == before.phase(q)
    &&& forall|q: PartitionId| #[trigger] after.vps(q) == before.vps(q)
    &&& forall|q: PartitionId| #[trigger] after.metadata(q) == before.metadata(q)
    &&& after.held() == before.held()
    &&& after.cpus() == before.cpus()
    &&& after.enterable() == before.enterable()
    &&& forall|q: PartitionId| q != p ==> #[trigger] after.tsc_offset(q) == before.tsc_offset(q)
    &&& forall|q: PartitionId| q != p ==> #[trigger] after.msrs(q) == before.msrs(q)
    &&& forall|q: PartitionId|
        q != p ==> #[trigger] after.hypercall_page(q) == before.hypercall_page(q)
}

/// `post` is `pre` once hv moved pool frames between the free pool and the metadata of live
/// partitions (hv-spec's `PoolTake` and `PoolRelease` steps).
pub open spec fn pool_moves(pre: State, post: State) -> bool {
    &&& post == State { frames: post.frames, ..pre }
    &&& post.frames.dom() == pre.frames.dom()
    &&& forall|f: Frame|
        #![trigger post.frames[f]]
        post.frames.contains_key(f) && post.frames[f] != pre.frames[f] ==> {
            &&& pre.frames[f] is HvPool
            &&& post.frames[f] is HvPool
            &&& pre.frames[f]->user is Some ==> pre.partitions.contains_key(pre.frames[f]->user->0)
            &&& post.frames[f]->user is Some ==> pre.partitions.contains_key(
                post.frames[f]->user->0,
            )
        }
}

/// `s` once the root wrote an MTRR: two invalidations of the root that keep its address space,
/// one for the large pages that the new memory types split and one for the types, whatever the
/// write's outcome, since hv-spec sees neither the MTRRs nor hv's memory.
pub open spec fn retyped(s: State) -> State {
    let a = s.aspace(ROOT);
    s.shrunk(ROOT, a).shrunk(ROOT, a)
}

/// `quarantine` once the frames that leave child `p`'s tables, as they change from `from` to `to`,
/// join it with `p`.
pub open spec fn unlink(
    quarantine: Map<Frame, PartitionId>,
    p: PartitionId,
    from: Set<Frame>,
    to: Set<Frame>,
) -> Map<Frame, PartitionId> {
    quarantine.union_prefer_right(Map::new(from.difference(to), |f: Frame| p))
}

/// `quarantine` once partition `p`'s invalidation is done: `p`'s frames leave it.
pub open spec fn released(quarantine: Map<Frame, PartitionId>, p: PartitionId) -> Map<
    Frame,
    PartitionId,
> {
    Map::new(quarantine.dom().filter(|f: Frame| quarantine[f] != p), |f: Frame| quarantine[f])
}

/// `quarantine` once partition `p`'s invalidation is pending, with `pending` the one that was:
/// another partition's is done first.
pub open spec fn pended(quarantine: Map<Frame, PartitionId>, pending: Option<u16>, p: u16) -> Map<
    Frame,
    PartitionId,
> {
    match pending {
        Some(q) => if q != p {
            released(quarantine, q as nat)
        } else {
            quarantine
        },
        None => quarantine,
    }
}

/// `from` once child `p`'s generations from `lo` to `hi` start at memory `k` of its EPT.
pub open spec fn started(
    from: spec_fn(PartitionId, nat) -> nat,
    p: PartitionId,
    lo: nat,
    hi: nat,
    k: nat,
) -> spec_fn(PartitionId, nat) -> nat {
    |q: PartitionId, t: nat|
        if q == p && lo <= t <= hi {
            k
        } else {
            from(q, t)
        }
}

/// `incarnations` once a child takes identifier `p`: one more child has held it.
pub open spec fn incarnated(incarnations: spec_fn(PartitionId) -> nat, p: PartitionId) -> spec_fn(
    PartitionId,
) -> nat {
    |q: PartitionId|
        if q == p {
            incarnations(q) + 1
        } else {
            incarnations(q)
        }
}

/// Child `c`'s counts are its address space's, which GetStats reports: the guest frames that it
/// maps, a large mapping's 512 included, and the pool frames that hold its tables. So what Stats
/// says of a child is a function of its view and of the pool (T6). Its guest frames are below the
/// address width, which keeps the first count far from `u64::MAX`.
#[verifier::opaque]
pub open(super) spec fn counted_child<A: AddressSpace>(c: Child<A>) -> bool {
    &&& c.mapped == c.space.view().len()
    &&& c.tables == c.space.tables().len()
    &&& forall|g: Gfn| #[trigger] c.space.view().contains_key(g) ==> g < MAX_GFN as nat
}

/// Every child in the slots `children` has its address space's counts (`counted_child`).
#[verifier::opaque]
pub open(super) spec fn counted<A: AddressSpace>(children: Seq<Option<Child<A>>>) -> bool {
    forall|i: int|
        0 <= i < children.len() && #[trigger] children[i] is Some ==> counted_child(children[i]->0)
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Partition `p` is a child in the table.
    pub open(super) spec fn live(&self, p: PartitionId) -> bool {
        0 < p < self.children@.len() && self.children@[p as int] is Some
    }

    pub open(super) spec fn child(&self, p: PartitionId) -> Child<A> {
        self.children@[p as int]->0
    }

    /// FinalizePartition moved the APIC side of stage B VP `i` of child `p` into the VP's slot as
    /// VP `vp` has it: the VP directory keeps that write's entry of the side's history, which holds
    /// `vp`'s side (`Vps::handed`).
    pub open(super) spec fn handed(&self, p: PartitionId, i: nat, vp: Vp) -> bool {
        self.vps.handed(p, i, vp)
    }

    /// The pool frames that hold partition `p`'s metadata: its address space's tables, and its VPs'
    /// records.
    pub open(super) spec fn metadata(&self, p: PartitionId) -> Set<Frame> {
        if self.live(p) {
            self.child(p).space.tables() + self.vps.metadata(p)
        } else {
            Set::empty()
        }
    }

    /// The pool frames that hold child `p`'s address space's tables.
    pub open(super) spec fn table_frames(&self, p: PartitionId) -> Set<Frame> {
        if self.live(p) {
            self.child(p).space.tables()
        } else {
            Set::empty()
        }
    }

    /// The table's invariant: the root's slot is empty, every child's address space is well
    /// formed, the pool frames that hold metadata are exactly the children's tables and their VPs'
    /// records, the root's EPT's root table and every frame of its reserve, where its tables come
    /// from, are in hv's own memory, the root's EPT and identity domain hid every pool frame, so
    /// that a withdrawal needs no memory, and the IOTLBs cache no hidden frame unless a drain is
    /// pending. The root and the children are the partitions with generations, and only the
    /// pending invalidation is pending in the protocol. The VP directory holds the children's
    /// phases and TSC offsets, and only children have VPs, whose indices are below `MAX_VPS` and
    /// whose records hold metadata. A child's VPs are stage B ones (`ports::spec::stage_b`) exactly
    /// if it's a stage B child, as the VP port's stage B calls need. Every VP is idle in the lock
    /// holder's view: dispatches, which don't take the lock, are invisible from inside it. Between
    /// calls, the lock holder holds no VP. Every child's counts, which GetStats reports, are its
    /// address space's (`counted`). The children's address spaces lie below a bound that the VP
    /// directory's nested roots may reach (`AddressSpace::bound`, `Vps::nested_bound`).
    pub open(super) spec fn wf(&self) -> bool {
        &&& self.frames.wf()
        &&& 1 <= self.children@.len() <= PARTITIONS
        &&& self.children@[0] is None
        &&& forall|p: PartitionId| #[trigger] self.live(p) ==> self.child(p).space.wf()
        &&& forall|p: PartitionId| #[trigger] pool_of(self.frames@, p) == self.metadata(p)
        &&& self.root.ept.wf()
        &&& self.frames@.contains_key(self.root.ept.root_table())
        &&& self.frames@[self.root.ept.root_table()] is Hv
        &&& forall|f: Frame| #[trigger]
            self.root.ept.reserve().contains(f) ==> self.frames@.contains_key(f)
                && self.frames@[f] is Hv
        &&& forall|f: Frame| #[trigger]
            self.root.iommu.reserve().contains(f) ==> self.frames@.contains_key(f)
                && self.frames@[f] is Hv
        &&& self.root.iommu.wf()
        &&& forall|f: Frame|
            #![trigger self.frames@[f]]
            self.frames@.contains_key(f) && self.frames@[f] is HvPool ==> self.hides(f)
        &&& !self.root.drain ==> self.root.iommu.stale().is_empty()
        &&& forall|p: PartitionId| #[trigger]
            self.cpus.generation(p) is Some <==> (p == ROOT || self.live(p))
        &&& forall|p: PartitionId| #[trigger] self.cpus.pending(p) == pends(self.pending, p)
        &&& self.vps.wf()
        &&& A::bound() <= V::nested_bound()
        &&& forall|p: PartitionId| #[trigger] self.vps.phase(p) == self.phase(p)
        &&& forall|p: PartitionId|
            #![trigger self.vps.vps(p)]
            self.vps.vps(p).is_empty() ==> self.vps.metadata(p).is_empty()
        &&& forall|p: PartitionId|
            #![trigger self.vps.vps(p)]
            !self.live(p) ==> self.vps.vps(p).is_empty()
        &&& forall|p: PartitionId| #[trigger]
            self.live(p) ==> self.child(p).space.tables().disjoint(self.vps.metadata(p))
        &&& forall|p: PartitionId, i: nat|
            #![trigger self.vps.vps(p)[i]]
            self.vps.vps(p).contains_key(i) ==> {
                &&& self.vps.vps(p)[i].run is Idle
                &&& i < MAX_VPS
                &&& stage_b(self.vps.vps(p)[i]) == self.child(p).apic
            }
        &&& self.vps.held() is None
        &&& forall|p: PartitionId|
            #![trigger self.vps.tsc_offset(p)]
            self.live(p) ==> self.vps.tsc_offset(p) == tsc_offset_of(self.child(p).tsc_offset)
        &&& counted(self.children@)
    }

    /// The phase of the child in slot `p`, if there's one.
    pub open(super) spec fn phase(&self, p: PartitionId) -> Option<hv_spec::state::Phase> {
        if self.live(p) {
            Some(self.child(p).phase@)
        } else {
            None
        }
    }

    /// The root's EPT and identity domain hid frame `f`.
    pub open(super) spec fn hides(&self, f: Frame) -> bool {
        self.root.ept.hidden().contains(f) && self.root.iommu.hidden().contains(f)
    }

    /// The frames that left a child's tables since its pending invalidation began are free pool
    /// frames, and that invalidation is the one pending: no call takes them before it's done.
    pub open(super) spec fn quarantines(&self) -> bool {
        forall|f: Frame| #[trigger]
            self.quarantine@.contains_key(f) ==> {
                &&& self.frames@.contains_key(f)
                &&& self.frames@[f] == (FrameState::HvPool { user: None })
                &&& pends(self.pending, self.quarantine@[f])
            }
    }

    /// What the CPUs may still walk of the partitions' EPTs is safe to walk (T4): a table that an
    /// unmap unlinked stays a free pool frame until the invalidation that follows the unmap is
    /// done, what a CPU may read of a partition's EPT is within what the partition's address
    /// space held from the generation at which the CPU flushed it on, and hardware that walks the
    /// EPT from there reads only well-formed entries, through changes that keep what it cached
    /// and drop only quarantined tables.
    pub open(super) spec fn caches_safe(&self) -> bool {
        &&& self.quarantines()
        &&& self.covers()
        &&& self.pool_hidden()
        &&& self.discs()
        &&& self.unreached()
        &&& self.drops()
    }

    /// Partition `p`'s generation: the root's, or a live child's.
    pub open(super) spec fn generation(&self, p: PartitionId) -> nat {
        self.cpus.generation(p)->0
    }

    /// The memory of partition `p`'s EPT at which generation `t` began.
    pub open(super) spec fn start(&self, p: PartitionId, t: nat) -> int {
        (self.from@)(p, t) as int
    }

    /// How many children have held identifier `p`.
    pub open(super) spec fn incarnation(&self, p: PartitionId) -> nat {
        (self.incarnations@)(p)
    }

    /// What each partition's address space held at each of its generations (hv-shootdown's
    /// `History`).
    pub open(super) spec fn history(&self) -> Map<(PartitionId, nat), Map<Gfn, Mapping>> {
        self.history@
    }

    /// The memories of partition `p`'s EPT, the root's or a child's, in the order of hv's writes
    /// (hv-shootdown's `Memories`).
    pub open(super) spec fn memories(&self, p: PartitionId) -> Seq<Map<Gfn, Mapping>> {
        if p == ROOT {
            self.root.ept.memories()
        } else {
            self.child(p).space.memories()
        }
    }

    /// As for the children (`covers`), for the root: the history holds the root's address space
    /// at its generation, and from the memory at which each generation up to the root's began,
    /// one of the root EPT's memories, the memories hold only translations that the root's address
    /// space held from that generation on. A deposit hides a frame, and the root takes a new
    /// generation once the EPT's writes are done; a withdrawal reveals one within the generation;
    /// a retype keeps the translations. The root's generation is one that the protocol issued.
    pub open(super) spec fn root_covers(&self) -> bool {
        let g = self.generation(ROOT);
        &&& g <= self.cpus.last()
        &&& self.history@.contains_key((ROOT, g))
        &&& self.history@[(ROOT, g)] == self.root.ept.view()
        &&& forall|t: nat|
            #![trigger self.start(ROOT, t)]
            t <= g ==> {
                &&& self.start(ROOT, t) < self.root.ept.memories().len()
                &&& covered(
                    self.root.ept.memories(),
                    self.start(ROOT, t),
                    self.history@,
                    ROOT,
                    t,
                    g,
                )
            }
    }

    /// The root's generation when its invalidation was last done: every CPU that runs the root
    /// flushed it at that generation or a later one.
    pub open(super) spec fn root_flushed(&self) -> nat {
        self.root_flushed@
    }

    /// The pool frames that hold metadata are out of reach of what the root's CPUs and devices
    /// may still cache (T4's pool side, T2). The root was flushed at its generation unless its
    /// invalidation is pending. No memory of the root's EPT that a CPU that runs the root may read
    /// translates to such a frame: the memories from the one at which the generation that it
    /// flushed began. And the IOTLBs cache none.
    pub open(super) spec fn pool_hidden(&self) -> bool {
        &&& self.root_flushed() <= self.generation(ROOT)
        &&& !pends(self.pending, ROOT) ==> self.root_flushed() == self.generation(ROOT)
        &&& forall|t: nat, k: int, g: Gfn|
            #![trigger self.start(ROOT, t), self.root.ept.memories()[k].contains_key(g)]
            self.root_flushed() <= t <= self.generation(ROOT) && self.start(ROOT, t) <= k
                < self.root.ept.memories().len() && self.root.ept.memories()[k].contains_key(g)
                ==> !holds_metadata(self.frames@, self.root.ept.memories()[k][g].frame)
        &&& forall|f: Frame| #[trigger]
            self.root.iommu.stale().contains(f) ==> !holds_metadata(self.frames@, f)
    }

    /// The history holds each child's address space at its generation, and from the memory at
    /// which each generation up to the child's began, one of its EPT's memories, the memories
    /// hold only translations that the child's address space held from that generation on
    /// (hv-shootdown's `covered`): what a CPU that flushed the child then may read. So do the
    /// root's (`root_covers`).
    pub open(super) spec fn covers(&self) -> bool {
        &&& self.root_covers()
        &&& forall|p: PartitionId| #[trigger]
            self.live(p) ==> self.history@.contains_key((p, self.generation(p))) && self.history@[(
                p,
                self.generation(p),
            )] == self.child(p).space.view()
        &&& forall|p: PartitionId, t: nat|
            #![trigger self.start(p, t)]
            self.live(p) && t <= self.generation(p) ==> {
                &&& self.start(p, t) < self.child(p).space.memories().len()
                &&& covered(
                    self.child(p).space.memories(),
                    self.start(p, t),
                    self.history@,
                    p,
                    t,
                    self.generation(p),
                )
            }
    }

    /// The root's MTRR values, which the memory types of its EPT follow.
    pub open(super) spec fn mtrrs(&self) -> E::Mtrrs {
        self.root.ept.mtrrs()
    }

    /// The root's identity device domain, which every device uses.
    pub open(super) spec fn domain(&self) -> I {
        self.root.iommu
    }

    /// Child `p` as hv-spec sees it. Its properties are the defaults, with the TSC offset and the
    /// APIC timer frequency that the VMM set, if any. Its MSR policy is the one that the VMM set in
    /// the VP directory, or the default, and its hypercall page is the one that the VP directory
    /// keeps for it. Its hypercall policy is the remote TLB flush's calls or none (`Child::flush`),
    /// and no remote flush marks or waits yet (#2820). Its VPs are the VP directory's, as the lock
    /// holder sees them. Its stage is the one that CreatePartition gave it.
    pub open(super) spec fn child_view(&self, p: PartitionId) -> Partition {
        let c = self.child(p);
        Partition {
            phase: c.phase@,
            props: props(c.tsc_offset, c.apic_frequency),
            policy: Policy {
                msrs: match self.vps.msrs(p) {
                    Some(msrs) => msrs,
                    None => default_msrs(),
                },
            },
            hypercall_policy: if c.flush {
                calls(1)
            } else {
                Set::empty()
            },
            hypercall_page: self.vps.hypercall_page(p),
            stale: Set::empty(),
            flushes: Map::empty(),
            aspace: c.space.view(),
            large: c.space.large(),
            vps: self.vps.vps(p),
            ept_gen: self.cpus.generation(p)->0,
            apic: c.apic,
        }
    }

    /// The table refines `s` between calls: it's well formed, its parts are `s`'s, no
    /// invalidation or drain is pending, so the IOTLBs cache no hidden frame, and what the CPUs
    /// may still walk of the children's EPTs is safe. What the CPUs and the IOTLBs cache is the
    /// shootdown protocol's and the identity domain's: hv-spec asks of them only its invariant
    /// when each call returns (`caches_settle`).
    pub open spec fn refines(&self, s: State) -> bool {
        &&& self.wf()
        &&& self.represents(s)
        &&& self.quiet()
        &&& self.caches_safe()
    }

    /// The table refines `s` between two reps of a VMCALL execution. The invalidation and the
    /// drain that the reps leave pending are done by `end_reps`, before the call returns.
    pub open spec fn refines_reps(&self, s: State) -> bool {
        &&& self.wf()
        &&& self.represents(s)
        &&& self.caches_safe()
    }

    /// A drain of the IOMMUs is pending, which `end_reps` makes before the call returns.
    pub open(super) spec fn drain_pending(&self) -> bool {
        self.root.drain
    }

    /// No invalidation or drain is pending.
    pub open(super) spec fn quiet(&self) -> bool {
        self.pending is None && !self.root.drain
    }

    /// The table's frames, children, and generations are `s`'s, as are the root's address space and
    /// identity domain, and its capacity is the platform's partition cap; the platform's TSC runs
    /// at the frequency that boot calibrated, for which it has the enlightenments' fast paths that
    /// hv has (`fast_paths`), and its enterable states are the VP directory's, which hv's backend
    /// fixes at boot (`Vps::enterable`). The platform runs stage B partitions exactly if the
    /// table's boot said so (`apic`, `staged`). The root has the default properties, and `s` has
    /// v0's shape. The root's VPs are other components'. `s`'s CPUs are the VP directory's, which a
    /// dispatch runs VPs on.
    pub open(super) spec fn represents(&self, s: State) -> bool {
        &&& s.frames == self.frames@
        &&& s.last_gen == self.cpus.last()
        &&& s.cpus.dom() == Set::<nat>::range(0, self.vps.cpus())
        &&& s.platform.partition_cap == self.children@.len()
        &&& s.platform.fast_paths == fast_paths_at(self.tsc_hz as nat)
        &&& s.platform.tsc_frequency == self.tsc_hz as nat
        &&& staged(s.platform, self.apic)
        &&& s.platform.enterable == self.vps.enterable()
        &&& s.partitions.contains_key(ROOT)
        &&& s.partitions[ROOT].props == default_props()
        &&& s.partitions[ROOT].aspace == self.root.ept.view()
        &&& s.partitions[ROOT].ept_gen == self.cpus.generation(ROOT)->0
        &&& s.domains[ROOT_DOMAIN] == (Domain { owner: ROOT, map: self.root.iommu.view() })
        &&& forall|p: PartitionId|
            p != ROOT ==> (#[trigger] s.partitions.contains_key(p) <==> self.live(p))
        &&& forall|p: PartitionId| #[trigger] self.live(p) ==> s.partitions[p] == self.child_view(p)
        &&& v0(s)
    }
}

} // verus!
