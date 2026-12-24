// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The interfaces through which the partition, memory, and VP calls change what other components
//! own: a child's address space (its EPT), the root's EPT and identity device domain, what the
//! CPUs and IOMMUs cache of them, and the children's VPs.
//!
//! Their views are hv-spec's: the components that implement them refine their part of hv-spec's
//! state, as the partition table refines its own (docs/architecture/memory.md).

#[cfg(verus_only)]
use hv_hwspec::addr::{PhysAddr, PhysMem, frame_number};
use hv_mm::frames::Frames;
#[cfg(verus_only)]
use hv_mm::table::PARTITIONS;
#[cfg(verus_only)]
use hv_paging::format::MAX_PHYS;
use hv_paging::nested::Nested;
#[cfg(verus_only)]
use hv_paging::table::spec::{agrees, disciplined, growing, shrinking, translates, walk, walk_wf};
#[cfg(verus_only)]
use hv_shootdown::protocol::Op;
#[cfg(verus_only)]
use hv_shootdown::refinement::{holds, old_or_new};
#[cfg(verus_only)]
use hv_spec::prim::{Frame, Gfn, Mapping, Perms};
#[cfg(verus_only)]
use hv_virt::nested::spec::perms;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod fold;
pub mod interrupt;
pub mod nested_root;
pub mod ram;
#[cfg(verus_keep_ghost)]
pub mod spec;
pub mod stores;
pub mod vps;

pub use hv_hwspec::iommu::IommuModel;
pub use nested_root::{CurrentRoot, NestedRoot};
pub use ram::HostRam;
pub use stores::Stores;
pub use vps::Vps;

verus! {

/// The largest guest frame of a child, plus one: hv's EPTs have 4 levels, so a child's
/// guest-physical addresses have 48 bits.
pub const MAX_GFN: u64 = 1 << 36;

/// The guest frames of a large page: 512 of them, 2 MiB, mapped as one whole. The EPT translates
/// them with one 2 MiB leaf. On CPUs that don't enumerate PSCHANGE_MC_NO, it uses one table of
/// 512 4 KiB entries instead, so that a child can't raise the iTLB-multihit machine check
/// (CVE-2018-12207).
pub const LARGE_PAGE: u64 = 512;

/// hv has no free frame for a table that a change needs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoMemory;

/// An IOMMU didn't complete an invalidation in time, so hv can't show that DMA through the
/// translations it removed has ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Timeout;

/// The access rights of a guest page.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rights {
    pub read: bool,
    pub write: bool,
    pub execute: bool,
}

/// A child's address space: the EPT that translates its guest frames to host frames, 4 KiB at a
/// time or 2 MiB at a time in its large mappings, write-back. The child's PAT is in effect where
/// the CPUs self-snoop; where they don't, the EPT ignores it, so that every access is write-back
/// and the child can't make an incoherent alias of a frame that the root maps too (docs/abi.md,
/// MapGpaPages).
///
/// Its tables are pool frames that hold the child's metadata: they come from hv's pool as the
/// address space grows, and go back to it when they empty, so an address space that maps nothing
/// keeps only its root table, which stays the same for as long as the address space lives, so an
/// EPT pointer that names it stays valid. A large mapping is whole: nothing maps or unmaps part of
/// it, so unmapping never needs memory. It never invalidates what CPUs cache: its callers do that
/// once a change removes or narrows a translation, or unlinks a table, which only an unmap does.
///
/// CPUs walk the EPT while a change writes it, so each change says what they may read meanwhile:
/// every memory that its writes leave translates each guest frame as before the change or as
/// after it (hv-shootdown's `refinement::old_or_new`). With the generations, that's what keeps
/// what CPUs cache within what hv-spec allows (T4).
pub trait AddressSpace: Sized {
    /// The nested-paging format of its tables, EPT's or NPT's, in which its contracts state the
    /// walks that its memories allow.
    type F: Nested;

    /// The translations, by guest frame, those of large mappings included.
    spec fn view(&self) -> Map<Gfn, Mapping>;

    /// What each memory of the EPT, in the order of its writes, translates each guest frame to:
    /// what a CPU that walks the EPT reads.
    spec fn memories(&self) -> Seq<Map<Gfn, Mapping>>;

    /// The first guest frames of its large mappings.
    spec fn large(&self) -> Set<Gfn>;

    /// The pool frames that hold its tables.
    spec fn tables(&self) -> Set<Frame>;

    /// The pool frame that holds its root table, one of its tables.
    spec fn root_table(&self) -> Frame;

    /// What the memory that holds the EPT's tables held after each change so far: hardware that
    /// walks the tables while they change may read any of these memories (T4's O1).
    spec fn history(&self) -> Seq<Map<u64, Seq<u64>>>;

    /// The bound below which the EPT's tables and pages lie.
    spec fn max_phys(&self) -> u64;

    /// The bound below which every address space's tables and pages lie: they all take it from the
    /// width that the processors that walk them share (`lemma_bound`).
    spec fn bound() -> u64;

    spec fn wf(&self) -> bool;

    /// Every address space's tables and pages lie below the same bound.
    proof fn lemma_bound(&self)
        requires
            self.wf(),
        ensures
            self.max_phys() == Self::bound(),
    ;

    /// An empty address space for child `p`, with a root table from the pool. When it fails, the
    /// frames are as they were.
    fn new(frames: &mut Frames, p: u16) -> (r: Result<Self, NoMemory>)
        requires
            old(frames).wf(),
            0 < p < PARTITIONS,
        ensures
            final(frames).wf(),
            final(frames).capacity() == old(frames).capacity(),
            match r {
                Ok(space) => {
                    &&& space.wf()
                    &&& space.view().is_empty()
                    &&& space.large().is_empty()
                    &&& spec::retabled(
                        old(frames)@,
                        final(frames)@,
                        p as nat,
                        Set::empty(),
                        space.tables(),
                    )
                },
                Err(_) => final(frames)@ == old(frames)@,
            },
    ;

    /// The physical address of the root table, which the EPT pointer names: the address of the
    /// root table's frame, which is one of the address space's tables.
    fn root(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r as nat == self.root_table() * 4096,
            self.tables().contains(self.root_table()),
            r < self.max_phys(),
    ;

    /// Whether the address space translates no guest frame.
    fn is_empty(&self) -> (empty: bool)
        requires
            self.wf(),
        ensures
            empty == self.view().is_empty(),
    ;

    /// An address space that maps nothing holds only its root table, since unmapping returns the
    /// tables that empty to the pool. So deleting a child, which maps nothing, frees one table.
    proof fn lemma_empty(&self)
        requires
            self.wf(),
            self.view().is_empty(),
        ensures
            self.tables().len() == 1,
            self.large().is_empty(),
    ;

    /// The EPT's last memory is the current one, which translates as the view does: a CPU that
    /// walks the EPT now reads it. Each memory is what one memory of the history translates, so a
    /// generation that begins at the last memory begins at the history's last.
    proof fn lemma_current(&self)
        requires
            self.wf(),
        ensures
            0 < self.memories().len(),
            self.memories().len() == self.history().len(),
            self.memories().last() == self.view(),
    ;

    /// What a walk of memory `k` of the tables finds is what memory `k` of `memories` holds
    /// (T4's O1): if the walk of guest-physical address `gpa` from the root table, which reads only
    /// well-formed entries, finds a page that holds the address `pa` (`translates`), memory `k`
    /// maps `gpa`'s guest frame to `pa`'s frame, with the format's rights for the page. What a
    /// processor's walk of the memory finds is the format's step (EPT: hv-paging's
    /// `lemma_translated_walk`).
    proof fn lemma_walked(&self, k: int, gpa: u64, pa: u64, max_leaf: nat, max_phys: u64)
        requires
            0 <= k < self.history().len(),
            walk::<Self::F>(
                self.history()[k],
                (self.root_table() * 4096) as u64,
                4,
                gpa,
            ) matches Some(leaf) && translates(Some(leaf), gpa, pa as int, leaf.attrs),
            walk_wf::<Self::F>(
                self.history()[k],
                (self.root_table() * 4096) as u64,
                4,
                gpa,
                max_leaf,
                max_phys,
            ),
            max_leaf <= 3,
            max_phys <= MAX_PHYS,
            gpa < 0x1_0000_0000_0000,
        ensures
            self.memories().len() == self.history().len(),
            holds(
                self.memories()[k],
                gpa as nat / 4096,
                Mapping {
                    frame: pa as nat / 4096,
                    perms: perms(
                        Self::F::rights(
                            walk::<Self::F>(
                                self.history()[k],
                                (self.root_table() * 4096) as u64,
                                4,
                                gpa,
                            )->0.attrs,
                        ),
                    ),
                },
            ),
    ;

    /// The EPT's raw history, as hardware that walks it needs it (T4's O1): a memory for each
    /// memory of the view's, the walks of the last one reading only well-formed entries of
    /// tables in it, from the root table, which is one of the tables.
    proof fn lemma_history(&self)
        requires
            self.wf(),
        ensures
            self.memories().len() == self.history().len(),
            disciplined::<Self::F>(
                self.history(),
                self.history().len() - 1,
                (self.root_table() * 4096) as u64,
                4,
                2,
                self.max_phys(),
            ),
            self.tables().contains(self.root_table()),
    ;

    /// The EPT's last memory holds exactly its tables' frames. So a table that a change gives
    /// back is in no later memory while the changes only lose frames (`shrinking`).
    proof fn lemma_tables(&self)
        requires
            self.wf(),
        ensures
            0 < self.history().len(),
            forall|a: u64| #[trigger]
                self.history().last().contains_key(a) <==> a % 4096 == 0 && self.tables().contains(
                    (a / 4096) as nat,
                ),
    ;

    /// The frame that guest frame `gfn` translates to, and its rights, if it's mapped.
    fn lookup(&self, gfn: u64) -> (r: Option<(u64, Rights)>)
        requires
            self.wf(),
        ensures
            match r {
                Some((frame, rights)) => {
                    &&& self.view().contains_key(gfn as nat)
                    &&& self.view()[gfn as nat] == (Mapping { frame: frame as nat, perms: rights@ })
                },
                None => !self.view().contains_key(gfn as nat),
            },
    ;

    /// Maps guest frame `gfn` of child `p`, which isn't mapped, to frame `frame` with rights
    /// `rights`, which are readable. The tables it adds come from the pool. When it fails, the
    /// translations and the tables are unchanged: it links no table that it would have to unlink
    /// again, which a CPU could still reach through what it caches, with no invalidation to follow.
    fn map(&mut self, frames: &mut Frames, p: u16, gfn: u64, frame: u64, rights: Rights) -> (r:
        Result<(), NoMemory>)
        requires
            old(self).wf(),
            old(frames).wf(),
            0 < p < PARTITIONS,
            old(self).tables() <= spec::pool_of(old(frames)@, p as nat),
            gfn < MAX_GFN,
            !old(self).view().contains_key(gfn as nat),
            rights.read,
        ensures
            final(self).wf(),
            final(self).root_table() == old(self).root_table(),
            final(self).max_phys() == old(self).max_phys(),
            growing(final(self).history(), old(self).history().len() - 1),
            old(self).history().len() <= final(self).history().len(),
            forall|k: int|
                0 <= k < old(self).history().len() ==> #[trigger] final(self).history()[k] == old(
                    self,
                ).history()[k],
            disciplined::<Self::F>(
                final(self).history(),
                old(self).history().len() - 1,
                (final(self).root_table() * 4096) as u64,
                4,
                2,
                final(self).max_phys(),
            ),
            old_or_new(
                old(self).memories(),
                final(self).memories(),
                old(self).view(),
                final(self).view(),
            ),
            old(self).tables() <= final(self).tables(),
            final(frames).wf(),
            final(frames).capacity() == old(frames).capacity(),
            spec::retabled(
                old(frames)@,
                final(frames)@,
                p as nat,
                old(self).tables(),
                final(self).tables(),
            ),
            r is Ok ==> final(self).view() == old(self).view().insert(
                gfn as nat,
                Mapping { frame: frame as nat, perms: rights@ },
            ),
            r is Err ==> final(self).view() == old(self).view() && final(self).tables() == old(
                self,
            ).tables(),
            final(self).large() == old(self).large(),
    ;

    /// Unmaps guest frame `gfn` of child `p`, if it's mapped, and returns the frame it translated
    /// to. The guest frame isn't in a large mapping. It needs no memory, and returns the tables
    /// that empty to the pool.
    fn unmap(&mut self, frames: &mut Frames, p: u16, gfn: u64) -> (r: Option<u64>)
        requires
            old(self).wf(),
            old(frames).wf(),
            0 < p < PARTITIONS,
            old(self).tables() <= spec::pool_of(old(frames)@, p as nat),
            !old(self).large().contains(spec::large_base(gfn as nat)),
        ensures
            final(self).wf(),
            final(self).root_table() == old(self).root_table(),
            final(self).max_phys() == old(self).max_phys(),
            shrinking(final(self).history(), old(self).history().len() - 1),
            old(self).history().len() <= final(self).history().len(),
            forall|k: int|
                0 <= k < old(self).history().len() ==> #[trigger] final(self).history()[k] == old(
                    self,
                ).history()[k],
            disciplined::<Self::F>(
                final(self).history(),
                old(self).history().len() - 1,
                (final(self).root_table() * 4096) as u64,
                4,
                2,
                final(self).max_phys(),
            ),
            old_or_new(
                old(self).memories(),
                final(self).memories(),
                old(self).view(),
                final(self).view(),
            ),
            final(frames).wf(),
            final(frames).capacity() == old(frames).capacity(),
            final(self).tables() <= old(self).tables(),
            spec::retabled(
                old(frames)@,
                final(frames)@,
                p as nat,
                old(self).tables(),
                final(self).tables(),
            ),
            final(self).view() == old(self).view().remove(gfn as nat),
            final(self).large() == old(self).large(),
            match r {
                Some(frame) => {
                    &&& old(self).view().contains_key(gfn as nat)
                    &&& old(self).view()[gfn as nat].frame == frame as nat
                },
                None => !old(self).view().contains_key(gfn as nat),
            },
            r is None ==> final(self).tables() == old(self).tables(),
    ;

    /// Gives guest frame `gfn`, which is mapped and isn't in a large mapping, the rights
    /// `rights`, which are readable. It needs no memory.
    fn protect(&mut self, gfn: u64, rights: Rights)
        requires
            old(self).wf(),
            old(self).view().contains_key(gfn as nat),
            !old(self).large().contains(spec::large_base(gfn as nat)),
            rights.read,
        ensures
            final(self).wf(),
            final(self).root_table() == old(self).root_table(),
            final(self).max_phys() == old(self).max_phys(),
            shrinking(final(self).history(), old(self).history().len() - 1),
            old(self).history().len() <= final(self).history().len(),
            forall|k: int|
                0 <= k < old(self).history().len() ==> #[trigger] final(self).history()[k] == old(
                    self,
                ).history()[k],
            disciplined::<Self::F>(
                final(self).history(),
                old(self).history().len() - 1,
                (final(self).root_table() * 4096) as u64,
                4,
                2,
                final(self).max_phys(),
            ),
            old_or_new(
                old(self).memories(),
                final(self).memories(),
                old(self).view(),
                final(self).view(),
            ),
            final(self).tables() == old(self).tables(),
            final(self).view() == old(self).view().insert(
                gfn as nat,
                Mapping { perms: rights@, ..old(self).view()[gfn as nat] },
            ),
            final(self).large() == old(self).large(),
    ;

    /// The first guest frame of the large mapping that holds guest frame `gfn`, if one does.
    fn large_base(&self, gfn: u64) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            match r {
                Some(base) => {
                    &&& base as nat == spec::large_base(gfn as nat)
                    &&& self.large().contains(base as nat)
                },
                None => !self.large().contains(spec::large_base(gfn as nat)),
            },
    ;

    /// Whether any guest frame of the large page from guest frame `gfn` on is mapped.
    fn maps_any(&self, gfn: u64) -> (r: bool)
        requires
            self.wf(),
            gfn % LARGE_PAGE == 0,
        ensures
            r == exists|g: nat|
                spec::large_range(gfn as nat).contains(g) && #[trigger] self.view().contains_key(g),
    ;

    /// Maps the large page of child `p` from guest frame `gfn` on, none of whose guest frames is
    /// mapped, to the frames from `frame` on with rights `rights`, which are readable, as one
    /// whole: a 2 MiB leaf, or a table of 512 4 KiB entries (`LARGE_PAGE`). Both are multiples of
    /// 512. The tables it adds come from the pool. When it fails, the translations and the tables
    /// are unchanged, as for `map`.
    fn map_large(
        &mut self,
        frames: &mut Frames,
        p: u16,
        gfn: u64,
        frame: u64,
        rights: Rights,
    ) -> (r: Result<(), NoMemory>)
        requires
            old(self).wf(),
            old(frames).wf(),
            0 < p < PARTITIONS,
            old(self).tables() <= spec::pool_of(old(frames)@, p as nat),
            gfn % LARGE_PAGE == 0,
            frame % LARGE_PAGE == 0,
            gfn + LARGE_PAGE <= MAX_GFN,
            forall|g: nat| gfn <= g < gfn + LARGE_PAGE ==> !old(self).view().contains_key(g),
            rights.read,
        ensures
            final(self).wf(),
            final(self).root_table() == old(self).root_table(),
            final(self).max_phys() == old(self).max_phys(),
            growing(final(self).history(), old(self).history().len() - 1),
            old(self).history().len() <= final(self).history().len(),
            forall|k: int|
                0 <= k < old(self).history().len() ==> #[trigger] final(self).history()[k] == old(
                    self,
                ).history()[k],
            disciplined::<Self::F>(
                final(self).history(),
                old(self).history().len() - 1,
                (final(self).root_table() * 4096) as u64,
                4,
                2,
                final(self).max_phys(),
            ),
            old_or_new(
                old(self).memories(),
                final(self).memories(),
                old(self).view(),
                final(self).view(),
            ),
            old(self).tables() <= final(self).tables(),
            final(frames).wf(),
            final(frames).capacity() == old(frames).capacity(),
            spec::retabled(
                old(frames)@,
                final(frames)@,
                p as nat,
                old(self).tables(),
                final(self).tables(),
            ),
            r is Ok ==> {
                &&& final(self).view() == old(self).view().union_prefer_right(
                    spec::large_pages(gfn as nat, frame as nat, rights@),
                )
                &&& final(self).large() == old(self).large().insert(gfn as nat)
            },
            r is Err ==> {
                &&& final(self).view() == old(self).view()
                &&& final(self).large() == old(self).large()
                &&& final(self).tables() == old(self).tables()
            },
    ;

    /// Unmaps the large mapping of child `p` from guest frame `gfn` on, if there's one, and
    /// returns its first frame. It needs no memory, and returns the tables that empty to the
    /// pool.
    fn unmap_large(&mut self, frames: &mut Frames, p: u16, gfn: u64) -> (r: Option<u64>)
        requires
            old(self).wf(),
            old(frames).wf(),
            0 < p < PARTITIONS,
            old(self).tables() <= spec::pool_of(old(frames)@, p as nat),
        ensures
            final(self).wf(),
            final(self).root_table() == old(self).root_table(),
            final(self).max_phys() == old(self).max_phys(),
            shrinking(final(self).history(), old(self).history().len() - 1),
            old(self).history().len() <= final(self).history().len(),
            forall|k: int|
                0 <= k < old(self).history().len() ==> #[trigger] final(self).history()[k] == old(
                    self,
                ).history()[k],
            disciplined::<Self::F>(
                final(self).history(),
                old(self).history().len() - 1,
                (final(self).root_table() * 4096) as u64,
                4,
                2,
                final(self).max_phys(),
            ),
            old_or_new(
                old(self).memories(),
                final(self).memories(),
                old(self).view(),
                final(self).view(),
            ),
            final(frames).wf(),
            final(frames).capacity() == old(frames).capacity(),
            final(self).tables() <= old(self).tables(),
            spec::retabled(
                old(frames)@,
                final(frames)@,
                p as nat,
                old(self).tables(),
                final(self).tables(),
            ),
            match r {
                Some(frame) => {
                    &&& old(self).large().contains(gfn as nat)
                    &&& old(self).view()[gfn as nat].frame == frame as nat
                    &&& final(self).view() == old(self).view().remove_keys(
                        spec::large_range(gfn as nat),
                    )
                    &&& final(self).large() == old(self).large().remove(gfn as nat)
                },
                None => {
                    &&& !old(self).large().contains(gfn as nat)
                    &&& final(self).view() == old(self).view()
                    &&& final(self).large() == old(self).large()
                    &&& final(self).tables() == old(self).tables()
                },
            },
    ;

    /// Gives the large mapping from guest frame `gfn` on the rights `rights`, which are
    /// readable. It needs no memory.
    fn protect_large(&mut self, gfn: u64, rights: Rights)
        requires
            old(self).wf(),
            old(self).large().contains(gfn as nat),
            rights.read,
        ensures
            final(self).wf(),
            final(self).root_table() == old(self).root_table(),
            final(self).max_phys() == old(self).max_phys(),
            shrinking(final(self).history(), old(self).history().len() - 1),
            old(self).history().len() <= final(self).history().len(),
            forall|k: int|
                0 <= k < old(self).history().len() ==> #[trigger] final(self).history()[k] == old(
                    self,
                ).history()[k],
            disciplined::<Self::F>(
                final(self).history(),
                old(self).history().len() - 1,
                (final(self).root_table() * 4096) as u64,
                4,
                2,
                final(self).max_phys(),
            ),
            old_or_new(
                old(self).memories(),
                final(self).memories(),
                old(self).view(),
                final(self).view(),
            ),
            final(self).tables() == old(self).tables(),
            final(self).view() == old(self).view().union_prefer_right(
                spec::large_pages(gfn as nat, old(self).view()[gfn as nat].frame, rights@),
            ),
            final(self).large() == old(self).large(),
    ;

    /// Returns the tables of child `p`'s address space, which maps nothing, to the pool: its root
    /// table alone (`lemma_empty`).
    fn destroy(self, frames: &mut Frames, p: u16)
        requires
            self.wf(),
            self.view().is_empty(),
            old(frames).wf(),
            0 < p < PARTITIONS,
            self.tables() <= spec::pool_of(old(frames)@, p as nat),
        ensures
            final(frames).wf(),
            final(frames).capacity() == old(frames).capacity(),
            spec::retabled(old(frames)@, final(frames)@, p as nat, self.tables(), Set::empty()),
    ;
}

/// The root's EPT: the identity map, with every right, over the frames that the root may access
/// (§4.2). A deposit hides the frame from it, and a withdrawal reveals the frame again. The memory
/// types of its translations follow the root's MTRRs (§4.3), whose values it keeps.
///
/// Hiding a frame may split a large page, with a table from hv's own memory rather than the pool,
/// whose frames the root may still reach until the invalidation that ends a deposit. Revealing a
/// frame that it hid needs no memory: the split left the table. It never invalidates what CPUs
/// cache: its callers do that once a hide, and around a retype.
///
/// A retype comes in two steps, because no CPU may hold a large translation and a smaller one of
/// another memory type for one frame. The SDM's TLB application note leaves that undefined, and
/// on CPUs without PSCHANGE_MC_NO it's the iTLB-multihit machine check (CVE-2018-12207). So it
/// first splits the large pages that the new types cut, keeping their types, and changes the
/// types only after the CPUs have dropped the large translations.
pub trait RootEpt: Sized {
    /// The nested-paging format of its tables, EPT's or NPT's, in which its contracts state the
    /// walks that its memories allow.
    type F: Nested;

    /// The root's MTRR values.
    type Mtrrs;

    /// The translations, by guest frame.
    spec fn view(&self) -> Map<Gfn, Mapping>;

    /// What each memory of the EPT, in the order of its writes, translates each guest frame to:
    /// what a CPU that walks the EPT reads. Each change goes through memories that translate as the
    /// view before or after it (hv-shootdown's `refinement::old_or_new`); splits and retypes keep
    /// the view, so every memory that they write translates as it.
    spec fn memories(&self) -> Seq<Map<Gfn, Mapping>>;

    /// What the memory that holds the EPT's tables held after each change so far: hardware that
    /// walks the tables while they change may read any of these memories (T4's O1).
    spec fn history(&self) -> Seq<Map<u64, Seq<u64>>>;

    /// The frame that holds the root table, which the EPT pointer names.
    spec fn root_table(&self) -> Frame;

    /// The largest page level that the EPT maps with one entry.
    spec fn max_leaf(&self) -> nat;

    /// The bound below which the EPT's tables and pages lie.
    spec fn max_phys(&self) -> u64;

    /// The frames that it hid, which it can reveal without memory.
    spec fn hidden(&self) -> Set<Frame>;

    /// The frames that hold the EPT's tables.
    spec fn tables(&self) -> Set<Frame>;

    /// The frames that the EPT's tables come from: the ones that hold them, and the ones that it
    /// may take for more tables, in hv's own memory. They don't change, and `Partitions::new`
    /// checks that the frame table marks them as hv's.
    spec fn reserve(&self) -> Set<Frame>;

    /// The MTRR values that the memory types of its translations follow.
    spec fn mtrrs(&self) -> Self::Mtrrs;

    /// Each of its translations maps frames with one memory type under MTRR values `mtrrs`, so
    /// giving them those types changes no page size.
    spec fn fits(&self, mtrrs: Self::Mtrrs) -> bool;

    spec fn wf(&self) -> bool;

    /// The EPT's last memory is the current one, which translates as the view does. Each memory is
    /// what one memory of the history translates.
    proof fn lemma_current(&self)
        requires
            self.wf(),
        ensures
            0 < self.memories().len(),
            self.memories().len() == self.history().len(),
            self.memories().last() == self.view(),
    ;

    /// What a walk of memory `k` of the tables finds is what memory `k` of `memories` holds
    /// (T4's O1): if the walk of guest-physical address `gpa` from the root table, which reads only
    /// well-formed entries, finds a page that holds the address `pa` (`translates`), memory `k`
    /// maps `gpa`'s guest frame to `pa`'s frame, with the format's rights for the page. What a
    /// processor's walk of the memory finds is the format's step (EPT: hv-paging's
    /// `lemma_translated_walk`).
    proof fn lemma_walked(&self, k: int, gpa: u64, pa: u64, max_leaf: nat, max_phys: u64)
        requires
            0 <= k < self.history().len(),
            walk::<Self::F>(
                self.history()[k],
                (self.root_table() * 4096) as u64,
                4,
                gpa,
            ) matches Some(leaf) && translates(Some(leaf), gpa, pa as int, leaf.attrs),
            walk_wf::<Self::F>(
                self.history()[k],
                (self.root_table() * 4096) as u64,
                4,
                gpa,
                max_leaf,
                max_phys,
            ),
            max_leaf <= 3,
            max_phys <= MAX_PHYS,
            gpa < 0x1_0000_0000_0000,
        ensures
            self.memories().len() == self.history().len(),
            holds(
                self.memories()[k],
                gpa as nat / 4096,
                Mapping {
                    frame: pa as nat / 4096,
                    perms: perms(
                        Self::F::rights(
                            walk::<Self::F>(
                                self.history()[k],
                                (self.root_table() * 4096) as u64,
                                4,
                                gpa,
                            )->0.attrs,
                        ),
                    ),
                },
            ),
    ;

    /// The EPT's raw history, as hardware that walks it needs it (T4's O1): a memory for each
    /// memory of the view's, the walks of the last one reading only well-formed entries of
    /// tables in it, from the root table, with pages of at most 1 GiB.
    proof fn lemma_history(&self)
        requires
            self.wf(),
        ensures
            self.memories().len() == self.history().len(),
            disciplined::<Self::F>(
                self.history(),
                self.history().len() - 1,
                (self.root_table() * 4096) as u64,
                4,
                self.max_leaf(),
                self.max_phys(),
            ),
            self.max_leaf() <= 3,
    ;

    /// The EPT's last memory holds exactly its tables' frames, which are among its reserve's.
    proof fn lemma_tables(&self)
        requires
            self.wf(),
        ensures
            0 < self.history().len(),
            forall|a: u64| #[trigger]
                self.history().last().contains_key(a) <==> a % 4096 == 0 && self.tables().contains(
                    (a / 4096) as nat,
                ),
            self.tables() <= self.reserve(),
    ;

    /// Removes the translation of guest frame `frame`. When it fails, nothing changes.
    fn hide(&mut self, frame: u64) -> (r: Result<(), NoMemory>)
        requires
            old(self).wf(),
            old(self).view().contains_key(frame as nat),
        ensures
            final(self).wf(),
            final(self).root_table() == old(self).root_table(),
            final(self).reserve() == old(self).reserve(),
            final(self).max_leaf() == old(self).max_leaf(),
            final(self).max_phys() == old(self).max_phys(),
            growing(final(self).history(), old(self).history().len() - 1),
            old(self).history().len() <= final(self).history().len(),
            forall|k: int|
                0 <= k < old(self).history().len() ==> #[trigger] final(self).history()[k] == old(
                    self,
                ).history()[k],
            disciplined::<Self::F>(
                final(self).history(),
                old(self).history().len() - 1,
                (final(self).root_table() * 4096) as u64,
                4,
                final(self).max_leaf(),
                final(self).max_phys(),
            ),
            old_or_new(
                old(self).memories(),
                final(self).memories(),
                old(self).view(),
                final(self).view(),
            ),
            match r {
                Ok(()) => {
                    &&& final(self).view() == old(self).view().remove(frame as nat)
                    &&& final(self).hidden() == old(self).hidden().insert(frame as nat)
                },
                Err(_) => {
                    &&& final(self).view() == old(self).view()
                    &&& final(self).hidden() == old(self).hidden()
                },
            },
    ;

    /// Translates guest frame `frame`, which it hid, to frame `frame` again, with every right.
    fn reveal(&mut self, frame: u64)
        requires
            old(self).wf(),
            old(self).hidden().contains(frame as nat),
        ensures
            final(self).wf(),
            final(self).root_table() == old(self).root_table(),
            final(self).reserve() == old(self).reserve(),
            final(self).max_leaf() == old(self).max_leaf(),
            final(self).max_phys() == old(self).max_phys(),
            growing(final(self).history(), old(self).history().len() - 1),
            old(self).history().len() <= final(self).history().len(),
            forall|k: int|
                0 <= k < old(self).history().len() ==> #[trigger] final(self).history()[k] == old(
                    self,
                ).history()[k],
            disciplined::<Self::F>(
                final(self).history(),
                old(self).history().len() - 1,
                (final(self).root_table() * 4096) as u64,
                4,
                final(self).max_leaf(),
                final(self).max_phys(),
            ),
            old_or_new(
                old(self).memories(),
                final(self).memories(),
                old(self).view(),
                final(self).view(),
            ),
            final(self).view() == old(self).view().insert(
                frame as nat,
                Mapping { frame: frame as nat, perms: Perms::all() },
            ),
            final(self).hidden() == old(self).hidden().remove(frame as nat),
    ;

    /// The MTRR values that the memory types of its translations follow.
    fn current_mtrrs(&self) -> (mtrrs: &Self::Mtrrs)
        requires
            self.wf(),
        ensures
            *mtrrs == self.mtrrs(),
    ;

    /// The physical address of the root table, which the EPT pointer names.
    fn root(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r as nat == self.root_table() * 4096,
            r < self.max_phys(),
    ;

    /// The frame that the root's guest frame `gfn` translates to, and its rights, if the EPT maps
    /// it (`view`): what the root's QueryGpa returns.
    fn translate(&self, gfn: u64) -> (r: Option<(u64, Rights)>)
        requires
            self.wf(),
        ensures
            match r {
                Some((frame, rights)) => {
                    &&& self.view().contains_key(gfn as nat)
                    &&& self.view()[gfn as nat] == (Mapping { frame: frame as nat, perms: rights@ })
                },
                None => !self.view().contains_key(gfn as nat),
            },
    ;

    /// The frames of the reserve: `r.0` up to `r.1`.
    fn reserve_span(&self) -> (r: (u64, u64))
        requires
            self.wf(),
        ensures
            forall|f: Frame| #[trigger] self.reserve().contains(f) <==> r.0 <= f < r.1,
    ;

    /// Splits the large pages that the memory types of MTRR values `new` cut, keeping every
    /// translation and its memory type, and returns whether it split any. The tables come from
    /// hv's own memory. When there aren't enough, it fails with the translations, their types and
    /// the MTRR values as they were; pages that it split may stay split. When it returns that it
    /// split none, every page already fit the new types. CPUs may still cache large translations
    /// that an earlier split cut, such as a hide's that failed, so that's no reason to skip the
    /// invalidation before a retype. The memory types follow the MTRR values, which it keeps.
    fn split_mtrrs(&mut self, new: &Self::Mtrrs) -> (r: Result<bool, NoMemory>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).root_table() == old(self).root_table(),
            final(self).reserve() == old(self).reserve(),
            final(self).max_leaf() == old(self).max_leaf(),
            final(self).max_phys() == old(self).max_phys(),
            growing(final(self).history(), old(self).history().len() - 1),
            old(self).history().len() <= final(self).history().len(),
            forall|k: int|
                0 <= k < old(self).history().len() ==> #[trigger] final(self).history()[k] == old(
                    self,
                ).history()[k],
            disciplined::<Self::F>(
                final(self).history(),
                old(self).history().len() - 1,
                (final(self).root_table() * 4096) as u64,
                4,
                final(self).max_leaf(),
                final(self).max_phys(),
            ),
            final(self).view() == old(self).view(),
            old_or_new(
                old(self).memories(),
                final(self).memories(),
                old(self).view(),
                final(self).view(),
            ),
            final(self).hidden() == old(self).hidden(),
            final(self).mtrrs() == old(self).mtrrs(),
            r is Ok ==> final(self).fits(*new),
            r == Ok::<bool, NoMemory>(false) ==> old(self).fits(*new),
    ;

    /// Gives the root's frames, the hidden ones included, the memory types of MTRR values `new`,
    /// which it fits, and returns whether any frame's type changed. It splits nothing and needs
    /// no memory. The translations and the hidden frames stay as they are: hv-spec's mappings
    /// have no memory type.
    fn retype_mtrrs(&mut self, new: &Self::Mtrrs) -> (changed: bool)
        requires
            old(self).wf(),
            old(self).fits(*new),
        ensures
            final(self).wf(),
            final(self).root_table() == old(self).root_table(),
            final(self).reserve() == old(self).reserve(),
            final(self).max_leaf() == old(self).max_leaf(),
            final(self).max_phys() == old(self).max_phys(),
            growing(final(self).history(), old(self).history().len() - 1),
            old(self).history().len() <= final(self).history().len(),
            forall|k: int|
                0 <= k < old(self).history().len() ==> #[trigger] final(self).history()[k] == old(
                    self,
                ).history()[k],
            disciplined::<Self::F>(
                final(self).history(),
                old(self).history().len() - 1,
                (final(self).root_table() * 4096) as u64,
                4,
                final(self).max_leaf(),
                final(self).max_phys(),
            ),
            final(self).view() == old(self).view(),
            old_or_new(
                old(self).memories(),
                final(self).memories(),
                old(self).view(),
                final(self).view(),
            ),
            final(self).hidden() == old(self).hidden(),
            final(self).mtrrs() == *new,
    ;
}

/// The root's identity device domain, which every device uses: the identity map, with DMA rights,
/// over the frames that the root may access (§4.2), on every IOMMU of the platform, VT-d's units
/// or AMD-Vi's IOMMUs. As in the root's EPT, a deposit hides the frame, a withdrawal reveals it,
/// and only hiding needs memory. The IOMMUs' caches may keep a hidden frame's translation until a
/// drain. The IOMMUs record the DMA that the domain refuses, which hv collects as faults.
///
/// The port takes each IOMMU's registers and caches, and the hardware's steps over them, from the
/// vendor's model (`Model`, hv-hwspec's `IommuModel`, which hv-iommu implements for each vendor;
/// docs/architecture/verification.md, "The IOMMU port over the vendors"), so that what the
/// partition table proves of the IOMMUs holds for either vendor.
pub trait Iommu: Sized {
    /// A DMA that an IOMMU refused, as it recorded it.
    type Fault;

    /// What the vendor's model reads of an IOMMU's registers: a VT-d unit's capabilities, with the
    /// address of the root table that it translates with, or an AMD IOMMU's registers.
    type Caps;

    /// What an IOMMU caches, as the vendor's model has it: VT-d's context-cache, IOTLB, and
    /// paging-structure caches, or AMD-Vi's caches of device table entries, page directory
    /// entries, and translations.
    type Cache;

    /// The vendor's model, whose relations are the hardware's steps that the port names: DMA's
    /// reach, fills, evictions, the drain's invalidation, and boot's takeover.
    type Model: IommuModel<Caps = Self::Caps, Cache = Self::Cache>;

    /// Whether a call that reveals frames drains before it returns. Isolation needs no drain after
    /// a reveal, but an AMD IOMMU may hold the walk that faulted on a hidden frame, and fault a
    /// device's DMA to it until its next invalidation: AMD-Vi's reveals drain. VT-d's don't, since
    /// hv's units cache no absent translation.
    const REVEAL_DRAINS: bool;

    /// The translations, by guest frame.
    spec fn view(&self) -> Map<Gfn, Mapping>;

    /// The frames that it hid, which it can reveal without memory.
    spec fn hidden(&self) -> Set<Frame>;

    /// The hidden frames whose translations the IOMMUs may still cache.
    spec fn stale(&self) -> Set<Frame>;

    /// The frames that hold the tables that the IOMMUs walk: VT-d's root and context tables, or
    /// AMD-Vi's device table, and the domain's tables.
    spec fn tables(&self) -> Set<Frame>;

    /// What those tables hold now, by address: what the IOMMUs read when they translate DMA.
    spec fn memory(&self) -> Map<u64, Seq<u64>>;

    /// The frames that the tables come from, in hv's own memory. They don't change, and
    /// `Partitions::new` checks that the frame table marks them as hv's.
    spec fn reserve(&self) -> Set<Frame>;

    /// The number of IOMMUs.
    spec fn units(&self) -> nat;

    /// IOMMU `i`'s registers, as the vendor's model reads them.
    spec fn unit_caps(&self, i: nat) -> Self::Caps;

    /// What IOMMU `i` caches, `cache`, lets DMA reach, with physical memory `pm`, only frames that
    /// the domain translates or that are stale: hv-iommu's invariant for the IOMMU's caches.
    spec fn dma_ok(&self, pm: PhysMem, i: nat, cache: Self::Cache) -> bool;

    /// `new` keeps what this domain had (hv-iommu's `kept_by`):
    /// - as many IOMMUs, each with the same registers (`unit_caps`), and nothing more of them:
    ///   drains and fault reads change their other state;
    /// - the same tables of the IOMMUs other than the domain's: VT-d's root and context tables,
    ///   with their bound, or AMD-Vi's device table;
    /// - the identity domain's root, and every entry of its paging structures that links a table.
    ///   Hides may add tables to those structures, as when a hide splits a large page.
    ///
    /// Hides, reveals, drains, even timed-out ones, and fault reads each keep it.
    spec fn kept_by(&self, new: &Self) -> bool;

    /// How many drains have succeeded: hv-iommu's ghost count, which only `drain` changes.
    spec fn drains(&self) -> nat;

    /// `new` is this domain after `next_fault` returned `fault` (hv-iommu's `took`): a fault that
    /// an IOMMU recorded, whose record it cleared, and no other, or none, with no record cleared.
    spec fn took(&self, new: &Self, fault: Option<Self::Fault>) -> bool;

    /// `new` is this domain after hides and reveals (`kept_by`), whose stores to the domain's
    /// tables hv-iommu's ghost history accounts for one at a time (hv-iommu's `written`).
    spec fn written(&self, new: &Self) -> bool;

    /// How many entries `new`'s history adds to this domain's: hv's stores to the domain's tables,
    /// and the frames that it takes over for them, in order.
    spec fn writes(&self, new: &Self) -> nat;

    /// What the tables that the IOMMUs walk hold, by address, after the first `j` of those
    /// entries: the IOMMUs' own tables, VT-d's root and context tables or AMD-Vi's device table,
    /// and the domain's tables as those entries left them.
    spec fn memory_after(&self, new: &Self, j: nat) -> Map<u64, Seq<u64>>;

    /// IOMMU `i`'s caches `cache` let DMA reach, with physical memory `pm`, only frames in
    /// `allowed`, and the tables that `pm` holds translate only to them: hv-iommu's `cache_ok`
    /// and `tables_ok` over `allowed`, at the IOMMU's registers. Partway through a hide or a
    /// reveal, it stands for `dma_ok` (`lemma_dma_within`).
    spec fn dma_within(&self, pm: PhysMem, i: nat, cache: Self::Cache, allowed: Set<Frame>) -> bool;

    spec fn wf(&self) -> bool;

    /// A domain keeps itself, and is itself after no write (hv-iommu's `lemma_kept_by_refl`).
    proof fn lemma_kept_by_refl(&self)
        requires
            self.wf(),
        ensures
            self.kept_by(self),
            self.written(self),
    ;

    /// `kept_by` composes: if `mid` keeps what this domain had, and `new` keeps what `mid` had,
    /// then `new` keeps what this domain had, whichever steps took it there: hides, reveals,
    /// drains or fault reads (hv-iommu's `lemma_kept_by_trans`).
    proof fn lemma_kept_by_trans(&self, mid: &Self, new: &Self)
        requires
            self.kept_by(mid),
            mid.kept_by(new),
        ensures
            self.kept_by(new),
    ;

    /// The tables' memory holds exactly their frames, which are among the reserve's (T4's O1).
    proof fn lemma_tables(&self)
        requires
            self.wf(),
        ensures
            forall|a: u64| #[trigger]
                self.memory().contains_key(a) <==> a % 4096 == 0 && self.tables().contains(
                    (a / 4096) as nat,
                ),
            self.tables() <= self.reserve(),
    ;

    /// DMA through IOMMU `i`, while physical memory `pm` holds the tables and the IOMMU's caches
    /// are within bounds, reaches only a frame that the domain translates to itself, or a stale
    /// one (hv-iommu's `lemma_dma_reach`).
    proof fn lemma_dma_reach(&self, pm: PhysMem, i: nat, cache: Self::Cache, pa: PhysAddr)
        requires
            self.wf(),
            i < self.units(),
            agrees(pm, self.memory()),
            self.dma_ok(pm, i, cache),
            Self::Model::dma_reaches(pm, self.unit_caps(i), cache, pa),
        ensures
            ({
                let f = frame_number(pa) as nat;
                ||| self.view().contains_key(f) && self.view()[f].frame == f
                ||| self.stale().contains(f)
            }),
    ;

    /// A write that misses the tables keeps each IOMMU's caches within bounds: the invariant reads
    /// physical memory only through the tables.
    proof fn lemma_dma_framed(&self, pm: PhysMem, pn: PhysMem, i: nat, cache: Self::Cache)
        requires
            self.wf(),
            i < self.units(),
            agrees(pm, self.memory()),
            agrees(pn, self.memory()),
            self.dma_ok(pm, i, cache),
        ensures
            self.dma_ok(pn, i, cache),
    ;

    /// A fill keeps IOMMU `i`'s caches within bounds while physical memory `pm` holds the tables
    /// (hv-iommu's `lemma_dma_fill`).
    proof fn lemma_dma_fill(&self, pm: PhysMem, i: nat, pre: Self::Cache, post: Self::Cache)
        requires
            self.wf(),
            i < self.units(),
            agrees(pm, self.memory()),
            self.dma_ok(pm, i, pre),
            Self::Model::fill(pm, self.unit_caps(i), pre, post),
        ensures
            self.dma_ok(pm, i, post),
    ;

    /// Evictions keep IOMMU `i`'s caches within bounds (hv-iommu's `lemma_dma_evict`).
    proof fn lemma_dma_evict(&self, pm: PhysMem, i: nat, pre: Self::Cache, post: Self::Cache)
        requires
            i < self.units(),
            self.dma_ok(pm, i, pre),
            Self::Model::evicts(pre, post),
        ensures
            self.dma_ok(pm, i, post),
    ;

    /// Once IOMMU `i` completes the first invalidation of boot's takeover of it, its caches are
    /// ready for the last (hv-iommu's `lemma_ready_begins`), with the tables that it walks.
    proof fn lemma_ready_begins(&self, i: nat, pre: Self::Cache, post: Self::Cache)
        requires
            i < self.units(),
            Self::Model::begins(pre, post),
        ensures
            Self::Model::ready(self.unit_caps(i), self.memory(), post),
    ;

    /// A fill of IOMMU `i`'s caches from the tables that physical memory `pm` holds, or evictions
    /// from them, keep them ready for the last invalidation of boot's takeover of the IOMMU
    /// (hv-iommu's `lemma_ready_step`).
    proof fn lemma_ready_step(&self, i: nat, pm: PhysMem, pre: Self::Cache, post: Self::Cache)
        requires
            i < self.units(),
            Self::Model::ready(self.unit_caps(i), self.memory(), pre),
            (agrees(pm, self.memory()) && Self::Model::fill(pm, self.unit_caps(i), pre, post))
                || Self::Model::evicts(pre, post),
        ensures
            Self::Model::ready(self.unit_caps(i), self.memory(), post),
    ;

    /// Once IOMMU `i` completes the last invalidation of boot's takeover of it, a global one, its
    /// caches are within bounds, with physical memory `pm`, which holds the tables, if they were
    /// ready for it (hv-iommu's `lemma_dma_global`).
    proof fn lemma_dma_global(&self, pm: PhysMem, i: nat, pre: Self::Cache, post: Self::Cache)
        requires
            self.wf(),
            i < self.units(),
            agrees(pm, self.memory()),
            Self::Model::ready(self.unit_caps(i), self.memory(), pre),
            Self::Model::global(self.unit_caps(i), pre, post),
        ensures
            self.dma_ok(pm, i, post),
    ;

    /// Once IOMMU `i` completes the drain's invalidation of the domain's entries, its caches are
    /// within bounds for `new`, any domain in which the IOMMU has the same registers, whatever it
    /// translates or hid (hv-iommu's `lemma_dma_drain`).
    proof fn lemma_dma_drain(
        &self,
        new: &Self,
        pm: PhysMem,
        i: nat,
        pre: Self::Cache,
        post: Self::Cache,
    )
        requires
            self.wf(),
            new.wf(),
            i < self.units(),
            i < new.units(),
            self.dma_ok(pm, i, pre),
            Self::Model::drained(self.unit_caps(i), pre, post),
            new.unit_caps(i) == self.unit_caps(i),
        ensures
            new.dma_ok(pm, i, post),
    ;

    /// Hides and reveals keep IOMMU `i`'s caches within bounds: `new` is this domain after them,
    /// physical memory `pn` holds its tables as `pm` holds this domain's, and `new` lets DMA reach
    /// every frame that this domain does, translated or stale (hv-iommu's `lemma_dma_kept`).
    proof fn lemma_dma_kept(&self, new: &Self, i: nat, pm: PhysMem, pn: PhysMem, cache: Self::Cache)
        requires
            self.wf(),
            new.wf(),
            self.kept_by(new),
            i < self.units(),
            agrees(pm, self.memory()),
            agrees(pn, new.memory()),
            self.dma_ok(pm, i, cache),
            self.view().dom() + self.stale() <= new.view().dom() + new.stale(),
        ensures
            new.dma_ok(pn, i, cache),
    ;

    /// IOMMU `i`'s caches stay within bounds, in the same physical memory, for `new`, a domain in
    /// which the IOMMU has the same registers, and that lets DMA reach every frame that this one
    /// does (hv-iommu's `lemma_dma_same`).
    proof fn lemma_dma_same(&self, new: &Self, pm: PhysMem, i: nat, cache: Self::Cache)
        requires
            self.wf(),
            new.wf(),
            i < self.units(),
            i < new.units(),
            new.unit_caps(i) == self.unit_caps(i),
            self.view().dom() + self.stale() <= new.view().dom() + new.stale(),
            self.dma_ok(pm, i, cache),
        ensures
            new.dma_ok(pm, i, cache),
    ;

    /// The memory before the first of the writes that took this domain's tables to `new`'s holds
    /// this domain's tables, and the memory after the last holds `new`'s (hv-iommu's
    /// `lemma_written_ends`).
    proof fn lemma_written_ends(&self, new: &Self)
        requires
            self.wf(),
            new.wf(),
            self.written(new),
        ensures
            self.memory_after(new, 0) == self.memory(),
            self.memory_after(new, self.writes(new)) == new.memory(),
    ;

    /// Where physical memory `pm` holds the tables, IOMMU `i`'s caches are within bounds
    /// (`dma_ok`) just when they're within the frames that the domain translates or that are
    /// stale (`dma_within`), and then within any frames that include those; and what they're
    /// within is the same for `new`, a domain that keeps this one (hv-iommu's `lemma_dma_within`,
    /// `lemma_within_widen`, and `lemma_within_kept`).
    proof fn lemma_dma_within(
        &self,
        new: &Self,
        pm: PhysMem,
        i: nat,
        cache: Self::Cache,
        allowed: Set<Frame>,
    )
        requires
            self.wf(),
            new.wf(),
            self.kept_by(new),
            i < self.units(),
        ensures
            agrees(pm, self.memory()) ==> (self.dma_ok(pm, i, cache) <==> self.dma_within(
                pm,
                i,
                cache,
                self.view().dom() + self.stale(),
            )),
            agrees(pm, self.memory()) && self.dma_ok(pm, i, cache) && self.view().dom()
                + self.stale() <= allowed ==> self.dma_within(pm, i, cache, allowed),
            self.dma_within(pm, i, cache, allowed) == new.dma_within(pm, i, cache, allowed),
    ;

    /// Write `j` of those that took this domain's tables to `new`'s keeps IOMMU `i`'s caches
    /// within frames `allowed`, if they include every frame that this domain or `new` translates:
    /// physical memory goes from `pm`, which holds the tables after the first `j`, to `pn`, which
    /// holds them after `j + 1` (hv-iommu's `Iommu::lemma_write` or `AmdVi::lemma_write`).
    proof fn lemma_dma_write(
        &self,
        new: &Self,
        j: nat,
        i: nat,
        pm: PhysMem,
        pn: PhysMem,
        cache: Self::Cache,
        allowed: Set<Frame>,
    )
        requires
            self.wf(),
            self.written(new),
            j < self.writes(new),
            i < self.units(),
            agrees(pm, self.memory_after(new, j)),
            agrees(pn, self.memory_after(new, j + 1)),
            self.view().dom() + new.view().dom() <= allowed,
            self.dma_within(pm, i, cache, allowed),
        ensures
            self.dma_within(pn, i, cache, allowed),
    ;

    /// A fill keeps IOMMU `i`'s caches within frames `allowed` (hv-iommu's `lemma_within_fill`).
    proof fn lemma_within_fill(
        &self,
        pm: PhysMem,
        i: nat,
        allowed: Set<Frame>,
        pre: Self::Cache,
        post: Self::Cache,
    )
        requires
            i < self.units(),
            self.dma_within(pm, i, pre, allowed),
            Self::Model::fill(pm, self.unit_caps(i), pre, post),
        ensures
            self.dma_within(pm, i, post, allowed),
    ;

    /// Evictions keep IOMMU `i`'s caches within frames `allowed` (hv-iommu's
    /// `lemma_within_evict`).
    proof fn lemma_within_evict(
        &self,
        pm: PhysMem,
        i: nat,
        allowed: Set<Frame>,
        pre: Self::Cache,
        post: Self::Cache,
    )
        requires
            i < self.units(),
            self.dma_within(pm, i, pre, allowed),
            Self::Model::evicts(pre, post),
        ensures
            self.dma_within(pm, i, post, allowed),
    ;

    /// A write that misses the tables after `j` of the writes that took this domain's tables to
    /// `new`'s keeps IOMMU `i`'s caches within frames `allowed`, if they include every frame that
    /// this domain or `new` translates (hv-iommu's `lemma_within_framed`).
    proof fn lemma_within_framed(
        &self,
        new: &Self,
        j: nat,
        pm: PhysMem,
        pn: PhysMem,
        i: nat,
        allowed: Set<Frame>,
        cache: Self::Cache,
    )
        requires
            self.wf(),
            self.written(new),
            j <= self.writes(new),
            i < self.units(),
            agrees(pm, self.memory_after(new, j)),
            agrees(pn, self.memory_after(new, j)),
            self.view().dom() + new.view().dom() <= allowed,
            self.dma_within(pm, i, cache, allowed),
        ensures
            self.dma_within(pn, i, cache, allowed),
    ;

    /// DMA through IOMMU `i`, whose caches are within frames `allowed`, reaches only those frames
    /// (hv-iommu's `lemma_within_reach`).
    proof fn lemma_within_reach(
        &self,
        pm: PhysMem,
        i: nat,
        allowed: Set<Frame>,
        cache: Self::Cache,
        pa: PhysAddr,
    )
        requires
            self.wf(),
            i < self.units(),
            self.dma_within(pm, i, cache, allowed),
            Self::Model::dma_reaches(pm, self.unit_caps(i), cache, pa),
        ensures
            allowed.contains(frame_number(pa) as nat),
    ;

    /// A request that IOMMU `i` admits, from caches within frames `allowed` and tables that
    /// physical memory `pm` holds after `j` of the writes that took this domain's tables to
    /// `new`'s, is one that the drain's invalidation drains, and it reaches a frame in `allowed`
    /// (hv-iommu's `lemma_admits_covered`). With `new` this domain and `j` zero, it covers the
    /// states between calls.
    proof fn lemma_admits_covered(
        &self,
        new: &Self,
        j: nat,
        pm: PhysMem,
        i: nat,
        allowed: Set<Frame>,
        cache: Self::Cache,
        p: <Self::Model as IommuModel>::Pending,
    )
        requires
            self.wf(),
            self.written(new),
            j <= self.writes(new),
            i < self.units(),
            agrees(pm, self.memory_after(new, j)),
            self.dma_within(pm, i, cache, allowed),
            Self::Model::admits(pm, self.unit_caps(i), cache, p),
        ensures
            Self::Model::drain_covers(self.unit_caps(i), p),
            allowed.contains(Self::Model::pending_frame(p)),
    ;

    /// The frames of the reserve: `r.0` up to `r.1`.
    fn reserve_span(&self) -> (r: (u64, u64))
        requires
            self.wf(),
        ensures
            forall|f: Frame| #[trigger] self.reserve().contains(f) <==> r.0 <= f < r.1,
    ;

    /// Removes the translation of guest frame `frame`. When it fails, nothing changes.
    fn hide(&mut self, frame: u64) -> (r: Result<(), NoMemory>)
        requires
            old(self).wf(),
            old(self).view().contains_key(frame as nat),
        ensures
            final(self).reserve() == old(self).reserve(),
            final(self).wf(),
            old(self).kept_by(final(self)),
            old(self).written(final(self)),
            final(self).drains() == old(self).drains(),
            final(self).units() == old(self).units(),
            forall|i: nat|
                i < old(self).units() ==> #[trigger] final(self).unit_caps(i) == old(
                    self,
                ).unit_caps(i),
            match r {
                Ok(()) => {
                    &&& final(self).view() == old(self).view().remove(frame as nat)
                    &&& final(self).hidden() == old(self).hidden().insert(frame as nat)
                    &&& final(self).stale() == old(self).stale().insert(frame as nat)
                },
                Err(_) => {
                    &&& final(self).view() == old(self).view()
                    &&& final(self).hidden() == old(self).hidden()
                    &&& final(self).stale() == old(self).stale()
                },
            },
    ;

    /// Translates guest frame `frame`, which it hid, to frame `frame` again, with DMA rights. Where
    /// reveals drain (`REVEAL_DRAINS`), the call that reveals it drains before it returns.
    fn reveal(&mut self, frame: u64)
        requires
            old(self).wf(),
            old(self).hidden().contains(frame as nat),
        ensures
            final(self).reserve() == old(self).reserve(),
            final(self).wf(),
            old(self).kept_by(final(self)),
            old(self).written(final(self)),
            final(self).drains() == old(self).drains(),
            final(self).units() == old(self).units(),
            forall|i: nat|
                i < old(self).units() ==> #[trigger] final(self).unit_caps(i) == old(
                    self,
                ).unit_caps(i),
            final(self).view() == old(self).view().insert(
                frame as nat,
                Mapping { frame: frame as nat, perms: Perms::dma() },
            ),
            final(self).hidden() == old(self).hidden().remove(frame as nat),
            final(self).stale() == old(self).stale().remove(frame as nat),
    ;

    /// Has every IOMMU drop what it caches of hidden frames' translations, and complete the DMA
    /// reads and writes that it admitted through them, and returns once each one has: VT-d's IOTLB
    /// invalidation with both drain hints, or AMD-Vi's INVALIDATE_IOMMU_PAGES, and a wait for it,
    /// on every IOMMU. It fails if one doesn't in time, and the IOMMU is then left unusable: DMA to
    /// the hidden frames may not have ended, so hv must never use them, and stops. Either way, the
    /// IOMMUs and the domain's tables stay, and only a drain that succeeds counts.
    fn drain(&mut self) -> (r: Result<(), Timeout>)
        requires
            old(self).wf(),
        ensures
            final(self).reserve() == old(self).reserve(),
            final(self).view() == old(self).view(),
            final(self).hidden() == old(self).hidden(),
            final(self).memory() == old(self).memory(),
            old(self).kept_by(final(self)),
            final(self).units() == old(self).units(),
            forall|i: nat|
                i < old(self).units() ==> #[trigger] final(self).unit_caps(i) == old(
                    self,
                ).unit_caps(i),
            final(self).drains() == old(self).drains() + if r is Ok {
                1nat
            } else {
                0nat
            },
            r is Ok ==> final(self).wf() && final(self).stale().is_empty(),
            r is Err ==> final(self).stale() == old(self).stale(),
    ;

    /// Takes one fault that an IOMMU recorded, if any, and clears its record (`took`). The domain
    /// doesn't change.
    fn next_fault(&mut self) -> (fault: Option<Self::Fault>)
        requires
            old(self).wf(),
        ensures
            old(self).took(final(self), fault),
            final(self).reserve() == old(self).reserve(),
            final(self).wf(),
            final(self).view() == old(self).view(),
            final(self).hidden() == old(self).hidden(),
            final(self).stale() == old(self).stale(),
            final(self).memory() == old(self).memory(),
            old(self).kept_by(final(self)),
            final(self).drains() == old(self).drains(),
            final(self).units() == old(self).units(),
            forall|i: nat|
                i < old(self).units() ==> #[trigger] final(self).unit_caps(i) == old(
                    self,
                ).unit_caps(i),
    ;
}

/// Domain `new` has the IOMMUs of domain `old`, each with its registers: what `hide`, `reveal`,
/// `next_fault` and `drain` ensure, a drain that times out included, though only one that succeeds
/// keeps `wf`. Their contracts spell it out, since a trait's contracts can't name a function over
/// the trait itself.
pub open spec fn same_units<I: Iommu>(old: &I, new: &I) -> bool {
    &&& new.units() == old.units()
    &&& forall|i: nat| i < old.units() ==> #[trigger] new.unit_caps(i) == old.unit_caps(i)
}

/// The EPT generations, and the cross-CPU invalidation that keeps what the CPUs cache of the
/// address spaces safe (§4.5, T4): hv-shootdown's protocol, over hv's mailboxes and NMI kicks, and
/// each CPU's comparison of generations when it enters a partition. What the CPUs cache is the
/// protocol's to relate to hv-spec, when each call returns (hv-spec's `caches_settle`).
/// Generations are never reused; if they run out, at 2^48 of them, the implementation stops hv,
/// since no call may fail for that.
pub trait Shootdown {
    /// The last generation issued.
    spec fn last(&self) -> nat;

    /// The generation of partition `p`, while a partition holds identifier `p`.
    spec fn generation(&self, p: nat) -> Option<nat>;

    /// A CPU that runs partition `p` may still use translations that `p`'s last generation
    /// removed or narrowed, until a wait.
    spec fn pending(&self, p: nat) -> bool;

    /// What each partition identifier is doing in hv-shootdown's protocol, which the partition
    /// table's lock holds: its `ops` field.
    spec fn ops(&self) -> Map<nat, Op>;

    /// The generation of each partition identifier in hv-shootdown's protocol: its `gens` field.
    /// The lock doesn't hold it, since CPUs read the generation words without the lock, but only
    /// the partition table's calls change it, under the lock. `last` is its `last` field, which
    /// the lock holds.
    spec fn gens(&self) -> Map<nat, nat>;

    /// The protocol's fields that the table's calls keep, as the calls above see them: an
    /// identifier has a generation while it's live or in an unmap, its invalidation is pending
    /// while the unmap waits, and no retirement is in progress, since `retire` returns once it's
    /// done.
    proof fn lemma_view(&self)
        ensures
            self.ops().dom() == self.gens().dom(),
            forall|p: nat| #[trigger]
                self.generation(p) is Some <==> self.ops().contains_key(p) && (self.ops()[p] is Live
                    || self.ops()[p] is Unmap),
            forall|p: nat| #[trigger]
                self.generation(p) is Some ==> self.generation(p)->0 == self.gens()[p],
            forall|p: nat| #[trigger]
                self.pending(p) <==> self.ops().contains_key(p) && self.ops()[p] is Unmap,
            forall|p: nat| #[trigger]
                self.ops().contains_key(p) ==> !(self.ops()[p] is Closing) && !(
                self.ops()[p] is Purging),
    ;

    /// Takes identifier `p`, which is free, for a new partition with the next generation.
    fn create(&mut self, p: u16) -> (generation: u64)
        requires
            old(self).generation(p as nat) is None,
        ensures
            final(self).last() == old(self).last() + 1,
            generation == final(self).last(),
            final(self).generation(p as nat) == Some(generation as nat),
            !final(self).pending(p as nat),
            forall|q: nat|
                q != p ==> #[trigger] final(self).generation(q) == old(self).generation(q),
            forall|q: nat| q != p ==> #[trigger] final(self).pending(q) == old(self).pending(q),
    ;

    /// Gives partition `p` the next generation, after a change removed or narrowed one of its
    /// translations: a CPU that enters `p` from then on flushes it first.
    fn bump(&mut self, p: u16) -> (generation: u64)
        requires
            old(self).generation(p as nat) is Some,
        ensures
            final(self).last() == old(self).last() + 1,
            generation == final(self).last(),
            final(self).generation(p as nat) == Some(generation as nat),
            final(self).pending(p as nat),
            forall|q: nat|
                q != p ==> #[trigger] final(self).generation(q) == old(self).generation(q),
            forall|q: nat| q != p ==> #[trigger] final(self).pending(q) == old(self).pending(q),
    ;

    /// Has every CPU that runs partition `p` (for the root, every CPU in root mode) flush `p` at
    /// its generation, and returns once each one has: the acked unmap. The others flush `p` when
    /// they next enter it, because the generation that they flushed is behind.
    fn wait(&mut self, p: u16)
        requires
            old(self).pending(p as nat),
        ensures
            final(self).last() == old(self).last(),
            forall|q: nat| #[trigger] final(self).generation(q) == old(self).generation(q),
            forall|q: nat| #[trigger] final(self).pending(q) == (old(self).pending(q) && q != p),
    ;

    /// Has every CPU drop what it caches of partition `p`, and frees identifier `p`. A
    /// partition's identifier and its EPT root are the tags under which CPUs cache its
    /// translations, so hv reuses them only after this (T4).
    fn retire(&mut self, p: u16)
        requires
            old(self).generation(p as nat) is Some,
            !old(self).pending(p as nat),
        ensures
            final(self).last() == old(self).last(),
            forall|q: nat| #[trigger]
                final(self).generation(q) == if q == p {
                    None
                } else {
                    old(self).generation(q)
                },
            forall|q: nat| #[trigger] final(self).pending(q) == old(self).pending(q),
    ;
}

} // verus!
