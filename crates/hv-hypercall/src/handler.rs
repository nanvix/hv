// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The interfaces through which the dispatcher hands the calls to hv's components, one trait per
//! class, and the contracts that tie each call and each rep to its hv-spec transition.
//!
//! The dispatcher decodes the ABI's encodings and passes typed arguments; a component checks the
//! state's preconditions and performs the call. The components hold hv's state, and the
//! dispatcher holds the system's abstract state as ghost state: each operation takes the state
//! that the components refine before it, and returns the one they refine after it. An operation
//! may also move pool frames between free and a live partition's metadata, as hv-spec's pool
//! steps do (`spec`), but a withdraw rep's.

use vstd::prelude::*;

use hv_abi_verus::diag::{ExitStats, FrameStats, HvStats, PartitionStats, VpStats};
#[cfg(verus_only)]
use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_abi_verus::hypercall::Status;
#[cfg(verus_only)]
use hv_abi_verus::hypercall::status;
use hv_abi_verus::memory::Access;
#[cfg(verus_only)]
use hv_spec::abi::decode::{Inputs, decode, generic_failure, root_ram};
use hv_spec::hypercall::Output;
#[cfg(verus_only)]
use hv_spec::hypercall::{Call, Rep, StatsScope, valid};
#[cfg(verus_only)]
use hv_spec::invariant::{inv, inv_tlbs};
use hv_spec::prim::VpIndex;
#[cfg(verus_only)]
use hv_spec::prim::{CpuId, VpRef};
#[cfg(verus_only)]
use hv_spec::state::TlbEntry;
use hv_spec::state::{State, Vp};
#[cfg(verus_only)]
use hv_spec::system::lock::runs_settle;

use crate::page::Page;
use crate::vmcall::VmcallRegs;

#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// A receiver's hold in a VMCALL: its position among the call's holds, and the VP before and after
/// it, as hv-spec's `hypercall::interrupt::scan::Hold` has them (`spec::model`), which plain builds
/// don't compile.
pub ghost struct Hold {
    pub at: nat,
    pub before: Vp,
    pub after: Vp,
}

/// The holds of a VMCALL's receivers, by VP index, which T7 takes
/// (`hv_spec::theorems::t7_hypercall_correctness`): those of a finalized child's
/// AssertVirtualInterrupt (0303h), and none for any other call.
pub type Holds = Map<VpIndex, Hold>;

/// What a VP call returns (`VpCalls::vp_call`): its status, the length of its output, the state
/// after it as the components hold it, its output, the state that it ran in, the state after it, and
/// its receivers' holds.
pub type VpCallResult = (
    Status,
    usize,
    Ghost<State>,
    Ghost<Output>,
    Ghost<State>,
    Ghost<State>,
    Ghost<Holds>,
);

/// One of hv's copies to the root's memory (`RootPages::copy_out`): `bytes`, at offset `at` of
/// frame `frame`.
pub ghost struct RootCopy {
    pub frame: u64,
    pub at: nat,
    pub bytes: Seq<u8>,
}

/// hv's state, as the components that handle the calls hold it.
pub trait Model {
    /// hv's copies to the root's pages, oldest first: a ghost log, to which only
    /// [`RootPages::copy_out`] adds, and which every other call keeps.
    spec fn copies(&self) -> Seq<RootCopy>;

    /// The components' state refines abstract state `s` in the parts that they own, between
    /// calls. The root's VP registers, which a VMCALL's return changes, aren't among them.
    spec fn refines(&self, s: State) -> bool;

    /// The same while a rep call runs its reps, which may leave work for
    /// [`MemoryCalls::end_reps`], such as one TLB shootdown for every unmap rep.
    spec fn refines_reps(&self, s: State) -> bool;

    /// The CPUs' real caches are `reads` while the components refine `st`: `reads(c)` holds the
    /// translations that CPU `c` may use. The components define it from what they know of the
    /// CPUs: hv-partition from their state in hv's shootdown protocol and the hardware's reads.
    spec fn caches(&self, st: State, reads: spec_fn(CpuId) -> Set<TlbEntry>) -> bool;

    /// T4 for the CPUs' real caches: while the components refine `st` with caches `reads`, `st`
    /// keeps hv-spec's TLB invariant, and each CPU's real cache lies within the one that `st` has.
    proof fn lemma_t4(&self, st: State, reads: spec_fn(CpuId) -> Set<TlbEntry>)
        requires
            self.refines(st),
            self.caches(st, reads),
        ensures
            inv_tlbs(st),
            forall|c: CpuId| #[trigger]
                st.cpus.contains_key(c) ==> reads(c).subset_of(st.cpus[c].tlb),
    ;

    /// The components went from `old` to `self` through their own calls: what hv's run loop needs
    /// of each hold of the partition table's lock besides refinement, such as how the EPTs'
    /// histories move (hv-partition's `o1::call::kept`). Every call that changes the components
    /// keeps it, and so does a whole VMCALL ([`crate::vmcall::handle`]).
    spec fn kept(&self, old: &Self) -> bool;

    /// The components keep their own state.
    proof fn lemma_kept_refl(&self)
        ensures
            self.kept(self),
    ;

    /// Calls after calls keep the state that the first ones started from.
    proof fn lemma_kept_trans(&self, mid: &Self, old: &Self)
        requires
            self.kept(mid),
            mid.kept(old),
        ensures
            self.kept(old),
    ;
}

/// The partition calls (class 0). Partitions are named by ID, as hv-abi's `PartitionId`.
pub trait PartitionCalls: Model {
    /// Creates a child in setup, a stage B one if `apic`, CreatePartition's stage B flag, and
    /// returns its ID. On a platform that runs no stage B partition (`Platform::apic`), the flag
    /// fails with INVALID_PARAMETER and changes nothing, as hv-spec's decoding refuses it there.
    fn create_partition(&mut self, pre: Ghost<State>, apic: bool) -> (r: (
        Result<u64, Status>,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            final(self).kept(old(self)),
            final(self).copies() == old(self).copies(),
            apic && !pre@.platform.apic ==> r.0 == Err::<u64, Status>(status::INVALID_PARAMETER)
                && r.1@ == pre@,
            match r.0 {
                Ok(id) => spec::simple_ok(
                    pre@,
                    r.1@,
                    Call::CreatePartition { apic },
                    Output::Partition { id: id as nat },
                ),
                Err(status) => spec::simple_failed(
                    pre@,
                    r.1@,
                    Call::CreatePartition { apic },
                    status,
                ),
            },
    ;

    /// Deletes child `partition`, which has no guest pages mapped and no VPs.
    fn delete_partition(&mut self, pre: Ghost<State>, partition: u64) -> (r: (
        Result<(), Status>,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            final(self).kept(old(self)),
            final(self).copies() == old(self).copies(),
            ({
                let call = Call::DeletePartition { partition: partition as nat };
                match r.0 {
                    Ok(()) => spec::simple_ok(pre@, r.1@, call, Output::None),
                    Err(status) => spec::simple_failed(pre@, r.1@, call, status),
                }
            }),
    ;

    /// Reads property `property` of partition `partition`, the root included.
    fn get_property(&self, pre: Ghost<State>, partition: u64, property: u32) -> (r: Result<
        u64,
        Status,
    >)
        requires
            self.refines(pre@),
            inv(pre@),
        ensures
            ({
                let call = Call::GetProperty { partition: partition as nat, prop: property as nat };
                match r {
                    Ok(value) => spec::simple_ok(
                        pre@,
                        pre@,
                        call,
                        Output::Value { value: value as int },
                    ),
                    Err(status) => spec::simple_failed(pre@, pre@, call, status),
                }
            }),
    ;

    /// Writes property `property` of child `partition`, in setup.
    fn set_property(&mut self, pre: Ghost<State>, partition: u64, property: u32, value: u64) -> (r:
        (Result<(), Status>, Ghost<State>))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            final(self).kept(old(self)),
            final(self).copies() == old(self).copies(),
            ({
                let call = Call::SetProperty {
                    partition: partition as nat,
                    prop: property as nat,
                    value: value as int,
                };
                match r.0 {
                    Ok(()) => spec::simple_ok(pre@, r.1@, call, Output::None),
                    Err(status) => spec::simple_failed(pre@, r.1@, call, status),
                }
            }),
    ;

    /// Ends the setup of child `partition`.
    fn finalize_partition(&mut self, pre: Ghost<State>, partition: u64) -> (r: (
        Result<(), Status>,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            final(self).kept(old(self)),
            final(self).copies() == old(self).copies(),
            ({
                let call = Call::FinalizePartition { partition: partition as nat };
                match r.0 {
                    Ok(()) => spec::simple_ok(pre@, r.1@, call, Output::None),
                    Err(status) => spec::simple_failed(pre@, r.1@, call, status),
                }
            }),
    ;
}

/// The memory calls' reps (class 1). Frames and guest pages are named by page number.
pub trait MemoryCalls: Model {
    /// Starts the reps of one execution of a rep call.
    fn begin_reps(&mut self, s: Ghost<State>)
        requires
            old(self).refines(s@),
            inv(s@),
        ensures
            final(self).refines_reps(s@),
            final(self).kept(old(self)),
            final(self).copies() == old(self).copies(),
    ;

    /// Ends the reps of one execution of a rep call, before hv returns to the root: the work that
    /// the reps left, such as the invalidation of the translations that they removed, is done.
    fn end_reps(&mut self, s: Ghost<State>)
        requires
            old(self).refines_reps(s@),
            inv(s@),
        ensures
            final(self).refines(s@),
            final(self).kept(old(self)),
            final(self).copies() == old(self).copies(),
    ;

    /// Moves root frame `frame` into hv's pool.
    fn deposit(&mut self, pre: Ghost<State>, frame: u64) -> (r: (Result<(), Status>, Ghost<State>))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
        ensures
            final(self).refines_reps(r.1@),
            final(self).kept(old(self)),
            final(self).copies() == old(self).copies(),
            ({
                let rep = Rep::Deposit { frame: frame as nat };
                match r.0 {
                    Ok(()) => spec::rep_ok(pre@, r.1@, rep, Output::None),
                    Err(status) => spec::rep_failed(pre@, r.1@, rep, status),
                }
            }),
    ;

    /// Returns a free pool frame of hv's choosing to the root.
    fn withdraw(&mut self, pre: Ghost<State>) -> (r: (Result<u64, Status>, Ghost<State>))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
        ensures
            final(self).refines_reps(r.1@),
            final(self).kept(old(self)),
            final(self).copies() == old(self).copies(),
            match r.0 {
                Ok(frame) => spec::rep_ok(
                    pre@,
                    r.1@,
                    Rep::Withdraw,
                    Output::Frame { frame: frame as nat },
                ),
                Err(status) => spec::rep_failed(pre@, r.1@, Rep::Withdraw, status),
            },
    ;

    /// Maps guest page `gfn` of child `partition` to root frame `frame`, with rights `access`,
    /// which set no reserved bit; with `large`, the large page from guest page `gfn` to the one
    /// from root frame `frame`.
    fn map_gpa(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
        gfn: u64,
        frame: u64,
        access: Access,
        large: bool,
    ) -> (r: (Result<(), Status>, Ghost<State>))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
        ensures
            final(self).refines_reps(r.1@),
            final(self).kept(old(self)),
            final(self).copies() == old(self).copies(),
            ({
                let rep = Rep::MapGpa {
                    partition: partition as nat,
                    gfn: gfn as nat,
                    frame: frame as nat,
                    perms: spec::perms(access),
                    large,
                };
                match r.0 {
                    Ok(()) => spec::rep_ok(pre@, r.1@, rep, Output::None),
                    Err(status) => spec::rep_failed(pre@, r.1@, rep, status),
                }
            }),
    ;

    /// Unmaps guest page `gfn` of child `partition`, if it's mapped; with `large`, every guest
    /// page that is mapped in the large page from guest page `gfn`.
    fn unmap_gpa(&mut self, pre: Ghost<State>, partition: u64, gfn: u64, large: bool) -> (r: (
        Result<(), Status>,
        Ghost<State>,
    ))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
        ensures
            final(self).refines_reps(r.1@),
            final(self).kept(old(self)),
            final(self).copies() == old(self).copies(),
            ({
                let rep = Rep::UnmapGpa { partition: partition as nat, gfn: gfn as nat, large };
                match r.0 {
                    Ok(()) => spec::rep_ok(pre@, r.1@, rep, Output::None),
                    Err(status) => spec::rep_failed(pre@, r.1@, rep, status),
                }
            }),
    ;

    /// Sets the rights of guest page `gfn` of child `partition` to `access`, which sets no
    /// reserved bit; with `large`, those of the large page from guest page `gfn`.
    fn protect_gpa(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
        gfn: u64,
        access: Access,
        large: bool,
    ) -> (r: (Result<(), Status>, Ghost<State>))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
        ensures
            final(self).refines_reps(r.1@),
            final(self).kept(old(self)),
            final(self).copies() == old(self).copies(),
            ({
                let rep = Rep::ProtectGpa {
                    partition: partition as nat,
                    gfn: gfn as nat,
                    perms: spec::perms(access),
                    large,
                };
                match r.0 {
                    Ok(()) => spec::rep_ok(pre@, r.1@, rep, Output::None),
                    Err(status) => spec::rep_failed(pre@, r.1@, rep, status),
                }
            }),
    ;

    /// The translation of guest page `gfn` of partition `partition`, the root included: the root
    /// frame and its rights, or `None` if the page isn't mapped.
    fn query_gpa(&self, pre: Ghost<State>, partition: u64, gfn: u64) -> (r: Result<
        Option<(u64, Access)>,
        Status,
    >)
        requires
            self.refines_reps(pre@),
            inv(pre@),
        ensures
            ({
                let rep = Rep::QueryGpa { partition: partition as nat, gfn: gfn as nat };
                match r {
                    Ok(m) => spec::rep_ok(
                        pre@,
                        pre@,
                        rep,
                        Output::Mapping { mapping: spec::mapping(m) },
                    ),
                    Err(status) => spec::rep_failed(pre@, pre@, rep, status),
                }
            }),
    ;
}

/// The VP calls (class 2) but DispatchVp, and the translation and event (3) and policy (4) calls.
/// Their component decodes their inputs itself, since some come from pages that only it knows,
/// such as a VP's run page and the pages that hold a VP's state, which it copies in itself.
pub trait VpCalls: Model {
    /// Runs the call of the VMCALL with registers `regs` from the CPU with index `cpu`, which is
    /// hv-spec's CPU `cpu`, with hv's copy of the input page `input`, once the generic checks have
    /// passed. Writes its output, if any, to the start of `output`, as hv-spec encodes it, and
    /// returns its status, the length of the output, the state after it as the components hold
    /// it, its output, the state that it ran in, and the state after it. The state that it ran in
    /// is `pre` with the VPs that other CPUs ran meanwhile as the call found them, since the call
    /// holds no VP that runs. The components' state after it is the state after it, or that state
    /// with the VPs that other CPUs run as the components last saw them, which keeps the invariant
    /// (hv-spec's `system::lock::runs_lag`): a call that finds its VP running fails, and leaves the
    /// components as they were. The call decodes from some copy of the other pages that it reads.
    /// It also returns its receivers' holds, which only a finalized child's AssertVirtualInterrupt
    /// (0303h) has. That call is instead hv-spec's execution of it with those holds
    /// (`vmcall::spec::scan_ran`), possibly none, from the state that it ran in to the state after
    /// it, before hv returns to the root, from where other CPUs' runs reach the components' state
    /// after it, as long as the CPU runs the root at CPL 0, as `execution` needs and
    /// `vmcall::proofs::lemma_t7` supplies.
    fn vp_call(
        &mut self,
        pre: Ghost<State>,
        cpu: u32,
        regs: VmcallRegs,
        input: &Page,
        output: &mut Page,
    ) -> (r: VpCallResult)
        requires
            old(self).refines(pre@),
            inv(pre@),
            pre@.cpus.contains_key(cpu as nat),
            spec::vp_class(regs.rcx),
            forall|i: Inputs|
                i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8
                    ==> #[trigger] generic_failure(pre@, i) is None,
        ensures
            final(self).refines(r.2@),
            final(self).kept(old(self)),
            final(self).copies() == old(self).copies(),
            r.1 <= PAGE_SIZE,
            runs_settle(pre@, r.4@, cpu as nat),
            spec::vp_single(cpu as nat, regs, input@, final(output)@, r) || spec::vp_scanned(
                cpu as nat,
                regs,
                input@,
                final(output)@,
                r,
            ),
    ;
}

/// The diagnostics calls' sources (class 5): hv's log, its counters, its VM exits, and its frame
/// census.
pub trait DiagCalls: Model {
    /// hv's log as the ring keeps it: its last bytes, oldest first, and the number of bytes ever
    /// logged.
    spec fn log(&self) -> (Seq<u8>, u64);

    /// Reads the log into `out` from index `at` on, as many bytes as fit: from stream position
    /// `position`, or from the oldest byte kept if the ring overwrote `position`, and nothing if
    /// `position` is past the end. Returns the position after the bytes read, how many bytes the
    /// ring overwrote from `position` on, and how many it read.
    fn log_read(&self, position: u64, out: &mut Page, at: usize) -> (r: (u64, u64, usize))
        requires
            at <= PAGE_SIZE,
        ensures
            spec::log_read(self.log(), position, old(out)@, at as nat, final(out)@, r),
    ;

    /// hv's counters, which count state `pre` (`spec::hv_counted`).
    fn hv_stats(&self, pre: Ghost<State>) -> (stats: HvStats)
        requires
            self.refines(pre@),
        ensures
            spec::hv_counted(pre@, stats),
    ;

    /// hv's VM exits by basic exit reason, from the root's VPs and from the children's.
    fn exit_stats(&self) -> ExitStats;

    /// The census of the frames that hv's frame table covers, by owner, in state `pre`
    /// (`spec::frames_counted`).
    fn frame_stats(&self, pre: Ghost<State>) -> (stats: FrameStats)
        requires
            self.refines(pre@),
        ensures
            spec::frames_counted(pre@, stats),
    ;

    /// The counters of child `partition`.
    fn partition_stats(&self, pre: Ghost<State>, partition: u64) -> (r: Result<
        PartitionStats,
        Status,
    >)
        requires
            self.refines(pre@),
            inv(pre@),
        ensures
            ({
                let call = Call::Stats {
                    scope: StatsScope::Partition { partition: partition as nat },
                };
                match r {
                    Ok(stats) => valid(pre@, call) && spec::partition_counted(
                        pre@,
                        partition as nat,
                        stats,
                    ),
                    Err(status) => spec::simple_failed(pre@, pre@, call, status),
                }
            }),
    ;

    /// The counters of VP `vp` of child `partition`.
    fn vp_stats(&self, pre: Ghost<State>, partition: u64, vp: u32) -> (r: Result<VpStats, Status>)
        requires
            self.refines(pre@),
            inv(pre@),
        ensures
            ({
                let scope = StatsScope::Vp {
                    vp: VpRef { partition: partition as nat, index: vp as nat },
                };
                match r {
                    Ok(_) => valid(pre@, Call::Stats { scope }),
                    Err(status) => spec::simple_failed(pre@, pre@, Call::Stats { scope }, status),
                }
            }),
    ;
}

/// The root's memory, which hv reaches through its direct map, where a root frame is its guest
/// page (the root's EPT is the identity).
pub trait RootPages: Model {
    /// Frame `frame` is RAM that the root reaches: its own, or shared with a child.
    fn root_ram(&self, pre: Ghost<State>, frame: u64) -> (ram: bool)
        requires
            self.refines(pre@),
        ensures
            ram == root_ram(pre@, frame as nat),
    ;

    /// hv read `bytes` from frame `frame` of the root's memory, each word once, while the
    /// components held this state: a ghost predicate, which only [`RootPages::copy_in`] makes
    /// true, as the glue promises (docs/TRUSTED.md, "hv's hypercall glue").
    spec fn read(&self, frame: u64, bytes: Seq<u8>) -> bool;

    /// Copies frame `frame` into `page` if it's root RAM, and returns whether it is. The copy is
    /// the snapshot that hv decodes and acts on, whatever the root writes to the frame meanwhile:
    /// what hv read of the frame (`read`).
    fn copy_in(&self, pre: Ghost<State>, frame: u64, page: &mut Page) -> (copied: bool)
        requires
            self.refines(pre@),
        ensures
            copied == root_ram(pre@, frame as nat),
            copied ==> self.read(frame, final(page)@),
            !copied ==> final(page)@ == old(page)@,
    ;

    /// Copies `page[at..at + len]` to the same bytes of frame `frame` if it's still root RAM, and
    /// returns whether it is. The log of copies (`Model::copies`) grows by this one if it is.
    fn copy_out(
        &mut self,
        pre: Ghost<State>,
        frame: u64,
        page: &Page,
        at: usize,
        len: usize,
    ) -> (copied: bool)
        requires
            old(self).refines(pre@),
            at + len <= PAGE_SIZE,
        ensures
            final(self).refines(pre@),
            final(self).kept(old(self)),
            final(self).copies() == if copied {
                old(self).copies().push(
                    RootCopy { frame, at: at as nat, bytes: page@.subrange(at as int, at + len) },
                )
            } else {
                old(self).copies()
            },
            copied == root_ram(pre@, frame as nat),
    ;
}

} // verus!
