// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The directory of the child partitions' VPs, which DispatchVp reads without the lock that the
//! partition calls hold (docs/architecture/partitions-and-world-switch.md, "VP run ownership").
//!
//! hv allocates it once at boot and never frees it: an entry per partition identifier, with the
//! partition's phase, its TSC offset, its MSR policy, its hypercall policy, its hypercall page's
//! MSRs, its reference TSC MSR, its VPs' stale marks (`Directory::mark_stale`) and which of them
//! flush (`flush`), a slot per VP index (`slot`), and the rules by which its CPUs take the values
//! of the MSRs that hv switches (`exits::MsrRules`), which DispatchVp checks every VP's values by.
//! A slot's word holds the physical address of the VP's record, a frame from hv's pool, and the VP's
//! run-owner status:
//!
//! - `EMPTY`: there's no VP.
//! - `SETUP`: the VP's partition is in setup, and the partition calls own its record.
//! - `IDLE`: the VP is idle in a finalized partition, and the slot keeps its record.
//! - `SHUT`: the VP is idle after a triple fault shut it down, and the slot keeps its record: no
//!   dispatch takes it, and only the holder of the token that parked it holds it again
//!   (`Slot::park_shut`, `Slot::hold_shut`), to make the VP active again.
//! - `HELD`: a partition call holds the record, or a dispatch does while it checks the VP.
//! - `RUNNING + c`: CPU `c` runs the VP. The directory's CPUs are those below a bound that it
//!   fixes at boot.
//!
//! The run-owner protocol (`protocol`) gives a VP's record to one owner at a time, so a VP never
//! runs on two CPUs, nor while a call reads or writes its state. Only the owner changes the word
//! of an owned VP, and it parks the record before the VP is idle again: a parked record's control
//! block is clear (VMX: the CPU that ran the VP has VMCLEARed its VMCS), so any CPU may load it,
//! which is what lets a VP move between CPUs. A dispatch holds the VP while it checks it, and runs
//! it only if the checks pass, so a call never sees a VP running whose dispatch fails. A call that
//! finds the VP held waits for the dispatch's checks, which are bounded, and a dispatch that finds
//! it held waits for the call.

use alloc::vec::Vec;
use hv_intrinsics::cpu::pause;
use vstd::atomic_ghost::{AtomicBool, AtomicU64};
use vstd::atomic_with_ghost;
use vstd::prelude::*;
use vstd::raw_ptr::PointsTo;

pub mod count;
pub mod events;
pub mod flush;
pub mod interrupt;
pub mod ipi;
#[cfg(verus_keep_ghost)]
pub mod proofs;
pub mod protocol;
pub mod rearm;
pub mod slot;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::exits::MsrRules;
#[cfg(verus_only)]
use crate::tags::spec_child_vp_tag;
use count::CountProtocol;
#[cfg(verus_only)]
use count::{Writer, unwritten};
#[cfg(verus_only)]
use proofs::lemma_key_parts;
use slot::Slot;
#[cfg(verus_only)]
use spec::key;

verus! {

/// The most VPs that a partition has: their indices are below it (hv-abi's
/// `discovery::MAX_VPS`).
pub const MAX_VPS: u64 = 256;

/// The most partition identifiers that a directory has entries for.
pub const MAX_PARTITIONS: u64 = 0x1_0000;

/// A partition entry's phase word when no partition holds the identifier.
pub const PHASE_NONE: u64 = 0;

/// The phase word of a partition in setup.
pub const PHASE_SETUP: u64 = 1;

/// The phase word of a finalized partition.
pub const PHASE_FINALIZED: u64 = 2;

/// Where hv reaches the frames of its pool that hold VP records, and the areas that records name,
/// and what an idle VP's record satisfies. The hv glue implements it.
pub trait Records<R> {
    /// The address at which hv reaches the frame at physical address `frame`, as a `T`.
    spec fn page<T>(frame: nat) -> *mut T;

    /// `record` can be an idle VP's, in the slot of key `key` (`slot::Slot::key`), whose VPs run
    /// under VP tag `tag` (`slot::Slot::tag`): any CPU may load its control block (VMX: its VMCS is
    /// clear), which carries that tag and the root of the nested tables of the slot's partition.
    spec fn parked(key: nat, tag: nat, record: R) -> bool;

    fn exec_page<T>(frame: u64) -> (p: *mut T)
        ensures
            p == Self::page::<T>(frame as nat),
    ;

    /// The permission to reach the frame at physical address `frame` as a `T`.
    ///
    /// # Safety
    ///
    /// The frame is one that the caller just took from hv's pool for a `T`, which fits in a frame,
    /// and the caller takes each such frame's permission once.
    unsafe fn take<T>(frame: u64) -> (perm: Tracked<PointsTo<T>>)
        ensures
            perm@.ptr() == Self::page::<T>(frame as nat),
            perm@.is_uninit(),
    ;
}

/// A partition identifier's phase.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    /// No partition holds the identifier.
    None,
    Setup,
    Finalized,
}

/// A word of a partition's entry that DispatchVp reads without the lock, under the entry's count
/// (`Directory::word`).
#[derive(Clone, Copy)]
enum Word {
    TscOffset,
    GuestOsId,
    HypercallMsr,
    ReferenceTsc,
}

struct_with_invariants! {
    /// A diagnostic count that any CPU reads and changes, which no proof reads.
    struct Counter {
        value: AtomicU64<_, (), _>,
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        invariant on value is (v: u64, g: ()) {
            true
        }
    }
}

impl Counter {
    fn new() -> Self {
        Counter { value: AtomicU64::new(Ghost(()), 0, Tracked(())) }
    }

    fn get(&self) -> u64 {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(&self.value => load(); ghost g => {})
    }

    /// Adds `n`, wrapping around.
    fn add(&self, n: u64) {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(&self.value => fetch_add_wrapping(n); ghost g => {});
    }

    fn clear(&self) {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(&self.value => store(0); ghost g => {});
    }
}

struct_with_invariants! {
    /// A bit for each of 64 VPs of a partition: their stale marks (`Directory::mark_stale`), or
    /// which of them flush (`Directory::flush`). Any CPU sets and clears them, and no ghost state
    /// follows them: a proof sees only the values that a load returns (`flush::Wait`).
    struct VpBits {
        value: AtomicU64<_, (), _>,
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        invariant on value is (v: u64, g: ()) {
            true
        }
    }
}

impl VpBits {
    fn new() -> Self {
        VpBits { value: AtomicU64::new(Ghost(()), 0, Tracked(())) }
    }

    fn get(&self) -> u64 {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(&self.value => load(); ghost g => {})
    }

    /// Sets the bits of `bits`.
    fn set(&self, bits: u64) {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(&self.value => fetch_or(bits); ghost g => {});
    }

    /// Clears `bit`, and returns the bits as they were.
    fn take(&self, bit: u64) -> u64 {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(&self.value => fetch_and(!bit); ghost g => {})
    }

    fn clear(&self) {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(&self.value => store(0); ghost g => {});
    }
}

/// The words of a set of a partition's VPs, as its stale marks and its flushing VPs hold them, and
/// as a flush names its targets (`Directory::flush`): VP `i` is bit `i % 64` of word `i / 64`.
pub const VP_WORDS: usize = (MAX_VPS / 64) as usize;

struct_with_invariants! {
    /// The entry of a partition identifier.
    pub struct Entry {
        phase: AtomicU64<_, (), _>,
        /// Whether the right to write the words under the count is out; until it is, the entry
        /// holds it (`Directory::writer`).
        writer: AtomicBool<_, Option<CountProtocol::writing>, _>,
        // Only ghost code reads it, and plain builds erase ghost code.
        #[allow(dead_code)]
        instance: Tracked<CountProtocol::Instance>,
        tsc_offset: AtomicU64<_, CountProtocol::tsc_offset, _>,
        msrs: AtomicU64<_, (), _>,
        calls: AtomicU64<_, (), _>,
        guest_os_id: AtomicU64<_, CountProtocol::guest_os_id, _>,
        hypercall_msr: AtomicU64<_, CountProtocol::hypercall_msr, _>,
        count: AtomicU64<_, CountProtocol::count, _>,
        reference_tsc: AtomicU64<_, CountProtocol::reference_tsc, _>,
        empty_destinations: Counter,
        stale: [VpBits; VP_WORDS],
        flushing: [VpBits; VP_WORDS],
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        invariant on phase is (v: u64, g: ()) {
            true
        }

        invariant on writer with (instance) is (v: bool, g: Option<CountProtocol::writing>) {
            &&& v == g is None
            &&& g matches Some(w) ==> w.instance_id() == instance@.id() && w.value() == unwritten()
        }

        invariant on tsc_offset with (instance) is (v: u64, g: CountProtocol::tsc_offset) {
            g.instance_id() == instance@.id() && g.value() == v
        }

        invariant on msrs is (v: u64, g: ()) {
            true
        }

        invariant on calls is (v: u64, g: ()) {
            true
        }

        invariant on guest_os_id with (instance) is (v: u64, g: CountProtocol::guest_os_id) {
            g.instance_id() == instance@.id() && g.value() == v
        }

        invariant on hypercall_msr with (instance) is (v: u64, g: CountProtocol::hypercall_msr) {
            g.instance_id() == instance@.id() && g.value() == v
        }

        invariant on count with (instance) is (v: u64, g: CountProtocol::count) {
            g.instance_id() == instance@.id() && g.value() == v
        }

        invariant on reference_tsc with (instance) is (v: u64, g: CountProtocol::reference_tsc) {
            g.instance_id() == instance@.id() && g.value() == v
        }
    }
}

/// The writer `w` after a write that sets the words that are given (`Directory::set_words`): the
/// TSC offset to `offset`, the hypercall page's MSRs to `page`, and the reference TSC MSR to
/// `reference_tsc`. The other words keep their values.
pub open spec fn written(
    w: Writer,
    offset: Option<u64>,
    page: Option<(u64, u64)>,
    reference_tsc: Option<u64>,
) -> Writer {
    Writer {
        open: false,
        tsc_offset: match offset {
            Some(o) => o,
            None => w.tsc_offset,
        },
        guest_os_id: match page {
            Some(m) => m.0,
            None => w.guest_os_id,
        },
        hypercall_msr: match page {
            Some(m) => m.1,
            None => w.hypercall_msr,
        },
        reference_tsc: match reference_tsc {
            Some(r) => r,
            None => w.reference_tsc,
        },
    }
}

/// The directory, of records of type `R` that `M` locates.
pub struct Directory<R, M: Records<R>> {
    entries: Vec<Entry>,
    /// VP `i` of partition `p` has slot `p * MAX_VPS + i`.
    slots: Vec<Slot<R, M>>,
    cpus: u64,
    rules: MsrRules,
    /// Whether each VP takes a VP tag of its own (`tags`), which its slot keeps.
    own: bool,
}

impl<R, M: Records<R>> Directory<R, M> {
    /// Each partition identifier has a slot per VP index, for VPs that run on the directory's CPUs,
    /// under the VP tag that CreateVp gives the slot's VP (`tags::spec_child_vp_tag`).
    pub closed spec fn wf(&self) -> bool {
        &&& self.slots.len() == self.entries.len() * MAX_VPS
        &&& forall|k: int| 0 <= k < self.slots.len() ==> #[trigger] self.slots[k].key() == k
        &&& forall|k: int|
            0 <= k < self.slots.len() ==> #[trigger] self.slots[k].cpus() == self.cpus as nat
        &&& forall|k: int|
            0 <= k < self.slots.len() ==> #[trigger] self.slots[k].tag() == spec_child_vp_tag(
                self.own,
                k as nat / MAX_VPS as nat,
                k as nat % MAX_VPS as nat,
            )
    }

    /// The number of partition identifiers.
    pub closed spec fn len(&self) -> nat {
        self.entries.len() as nat
    }

    /// The CPUs that may run VPs: those below it.
    pub closed spec fn cpus(&self) -> nat {
        self.cpus as nat
    }

    /// The APIC history of VP `i` of partition `p`.
    pub closed spec fn history_id(&self, p: nat, i: nat) -> vstd::tokens::InstanceId {
        self.slots[(p * MAX_VPS as nat + i) as int].apic_id()
    }

    /// The run-owner protocol whose word a scan of VP `i` of partition `p` reads.
    pub closed spec fn run_id(&self, p: nat, i: nat) -> vstd::tokens::InstanceId {
        self.slots[(p * MAX_VPS as nat + i) as int].instance_id()
    }

    /// The protocol instance of the event words of VP `i` of partition `p`.
    pub closed spec fn events_id(&self, p: nat, i: nat) -> vstd::tokens::InstanceId {
        self.slots[(p * MAX_VPS as nat + i) as int].events_id()
    }

    /// The count protocol of partition `p`'s words (`count`).
    pub closed spec fn count_id(&self, p: nat) -> vstd::tokens::InstanceId {
        self.entries[p as int].instance@.id()
    }

    /// `w` is the right to write partition `p`'s words (`set_words`), with no write open.
    pub open spec fn writes(&self, p: nat, w: CountProtocol::writing) -> bool {
        &&& w.instance_id() == self.count_id(p)
        &&& !w.value().open
    }

    /// The CPUs that may run VPs: those below it.
    pub fn cpu_count(&self) -> (c: u64)
        ensures
            c == self.cpus(),
    {
        self.cpus
    }

    /// The rules by which the directory's CPUs take the values of the MSRs that hv switches,
    /// which it keeps from its start.
    pub closed spec fn rules(&self) -> MsrRules {
        self.rules
    }

    /// The rules by which the directory's CPUs take the values of the MSRs that hv switches.
    pub fn msr_rules(&self) -> (r: MsrRules)
        ensures
            r == self.rules(),
    {
        self.rules
    }

    /// Whether each VP takes a VP tag of its own (`tags::child_vp_tag`), as hv's processors give
    /// each child VP one, which its slot keeps for good.
    pub closed spec fn own(&self) -> bool {
        self.own
    }

    /// Whether each VP takes a VP tag of its own (`own`).
    pub fn own_tags(&self) -> (own: bool)
        ensures
            own == self.own(),
    {
        self.own
    }

    /// The VP tag under which VP `i` of partition `p` runs, for good: its slot's.
    pub closed spec fn tag(&self, p: nat, i: nat) -> nat {
        self.slots[(p * MAX_VPS as nat + i) as int].tag()
    }

    /// A directory for the partition identifiers below `n`, without partitions or VPs, whose VPs
    /// run on the CPUs below `cpus`, which take the values of the MSRs that hv switches by `rules`,
    /// and under VP tags of their own if `own` (as VMX's VPIDs are, one per VP), or under the
    /// children's shared one otherwise (as under SVM, whose processors map it to ASIDs of their
    /// own on each CPU): each VP slot's tag, for good (`tags::child_vp_tag`).
    pub fn new(n: u64, cpus: u64, rules: MsrRules, own: bool) -> (d: Self)
        requires
            n <= MAX_PARTITIONS,
            cpus <= slot::MAX_CPUS,
        ensures
            d.wf(),
            d.len() == n,
            d.cpus() == cpus,
            d.rules() == rules,
            d.own() == own,
    {
        let slots = slot::slots(n * MAX_VPS, Ghost(cpus as nat), Ghost(own));
        // hv's allocator never frees, so the vector takes its final size at once rather than grow.
        let mut entries: Vec<Entry> = Vec::with_capacity(n as usize);
        let mut p: u64 = 0;
        while p < n
            invariant
                p <= n,
                entries.len() == p,
            decreases n - p,
        {
            let tracked (
                Tracked(instance),
                Tracked(count),
                Tracked(writing),
                Tracked(tsc_offset),
                Tracked(guest_os_id),
                Tracked(hypercall_msr),
                Tracked(reference_tsc),
            ) = CountProtocol::Instance::initialize();
            let instance = Tracked(instance);
            let phase = AtomicU64::new(Ghost(()), PHASE_NONE, Tracked(()));
            let writer = AtomicBool::new(Ghost(instance), false, Tracked(Some(writing)));
            let tsc_offset = AtomicU64::new(Ghost(instance), 0, Tracked(tsc_offset));
            let msrs = AtomicU64::new(Ghost(()), 0, Tracked(()));
            let calls = AtomicU64::new(Ghost(()), 0, Tracked(()));
            let guest_os_id = AtomicU64::new(Ghost(instance), 0, Tracked(guest_os_id));
            let hypercall_msr = AtomicU64::new(Ghost(instance), 0, Tracked(hypercall_msr));
            let count = AtomicU64::new(Ghost(instance), 0, Tracked(count));
            let reference_tsc = AtomicU64::new(Ghost(instance), 0, Tracked(reference_tsc));
            entries.push(
                Entry {
                    phase,
                    writer,
                    instance,
                    tsc_offset,
                    msrs,
                    calls,
                    guest_os_id,
                    hypercall_msr,
                    count,
                    reference_tsc,
                    empty_destinations: Counter::new(),
                    stale: [VpBits::new(), VpBits::new(), VpBits::new(), VpBits::new()],
                    flushing: [VpBits::new(), VpBits::new(), VpBits::new(), VpBits::new()],
                },
            );
            p += 1;
        }
        Directory { entries, slots, cpus, rules, own }
    }

    /// The slot of VP `i` of partition `p`, whose VPs run under the tag that CreateVp gives the VP
    /// (`tags::spec_child_vp_tag`).
    pub fn slot(&self, p: u64, i: u64) -> (s: &Slot<R, M>)
        requires
            self.wf(),
            p < self.len(),
            i < MAX_VPS,
        ensures
            s.key() == key(p as nat, i as nat),
            s.cpus() == self.cpus(),
            s.apic_id() == self.history_id(p as nat, i as nat),
            s.instance_id() == self.run_id(p as nat, i as nat),
            s.events_id() == self.events_id(p as nat, i as nat),
            s.tag() == self.tag(p as nat, i as nat),
            s.tag() == spec_child_vp_tag(self.own(), p as nat, i as nat),
    {
        proof {
            assert(p * MAX_VPS + i < self.entries.len() * MAX_VPS) by (nonlinear_arith)
                requires
                    p < self.entries.len(),
                    i < MAX_VPS,
            ;
            lemma_key_parts(p as nat, i as nat);
        }
        &self.slots[(p * MAX_VPS + i) as usize]
    }

    /// The key of the slot of VP `i` of partition `p` (`slot`).
    pub fn key(&self, p: u64, i: u64) -> (k: u64)
        requires
            self.wf(),
            p < self.len(),
            i < MAX_VPS,
        ensures
            k == key(p as nat, i as nat),
    {
        proof {
            assert(p * MAX_VPS + i < self.entries.len() * MAX_VPS) by (nonlinear_arith)
                requires
                    p < self.entries.len(),
                    i < MAX_VPS,
            ;
        }
        p * MAX_VPS + i
    }

    /// Partition `p`'s phase.
    pub fn phase(&self, p: u64) -> Phase
        requires
            p < self.len(),
    {
        let entry = &self.entries[p as usize];
        proof {
            use_type_invariant(entry);
        }
        let v = atomic_with_ghost!(&entry.phase => load(); ghost g => {});
        if v == PHASE_SETUP {
            Phase::Setup
        } else if v == PHASE_FINALIZED {
            Phase::Finalized
        } else {
            Phase::None
        }
    }

    /// Sets partition `p`'s phase. Setup starts a new child's counters, with no stale VPs
    /// (`mark_stale`), no flushes (`flush`), and an empty hypercall policy (`calls`), even when it
    /// reuses an ID.
    pub fn set_phase(&self, p: u64, phase: Phase)
        requires
            p < self.len(),
    {
        let entry = &self.entries[p as usize];
        proof {
            use_type_invariant(entry);
        }
        let v = match phase {
            Phase::None => PHASE_NONE,
            Phase::Setup => {
                entry.empty_destinations.clear();
                atomic_with_ghost!(&entry.calls => store(0); ghost g => {});
                // A new partition has no stale VPs and no flushes, as in hv-spec's
                // `partition::create`.
                let mut w: usize = 0;
                while w < VP_WORDS
                    decreases VP_WORDS - w,
                {
                    entry.stale[w].clear();
                    entry.flushing[w].clear();
                    w += 1;
                }
                PHASE_SETUP
            },
            Phase::Finalized => PHASE_FINALIZED,
        };
        atomic_with_ghost!(&entry.phase => store(v); ghost g => {});
    }

    /// The VMM interrupts whose destination named no VP of this child.
    pub(crate) fn empty_destinations(&self, p: u64) -> u64
        requires
            p < self.len(),
    {
        self.entries[p as usize].empty_destinations.get()
    }

    pub(crate) fn count_empty_destination(&self, p: u64)
        requires
            p < self.len(),
    {
        self.entries[p as usize].empty_destinations.add(1);
    }

    /// Partition `p`'s entry.
    fn entry(&self, p: u64) -> (e: &Entry)
        requires
            p < self.len(),
    {
        &self.entries[p as usize]
    }

    /// Marks VP `i` of partition `p` stale, as hv-spec's `fast_call` adds it to the partition's
    /// `stale` set: a CPU may hold translations for it that a remote TLB flush dropped, so its
    /// next run flushes them first (`take_stale`). A flush marks its target before it reads the
    /// target's runner (`Slot::runner`), and a dispatch publishes its run (`Slot::run`) before it
    /// takes the mark, so, the atomics being sequentially consistent, either the flush sees the
    /// run, or the dispatch sees the mark.
    pub fn mark_stale(&self, p: u64, i: u64)
        requires
            p < self.len(),
            i < MAX_VPS,
    {
        self.entries[p as usize].stale[(i / 64) as usize].set(1u64 << (i % 64));
    }

    /// Takes VP `i` of partition `p`'s stale mark (`mark_stale`): whether it was set, which clears
    /// it, in one atomic step, so that a mark set later stays for the next run. A dispatch takes
    /// it after it publishes the run and before it flushes, as hv-spec's `fresh` drops the VP from
    /// the partition's `stale` set when the VP enters.
    pub fn take_stale(&self, p: u64, i: u64) -> bool
        requires
            p < self.len(),
            i < MAX_VPS,
    {
        let bit = 1u64 << (i % 64);
        self.entries[p as usize].stale[(i / 64) as usize].take(bit) & bit != 0
    }

    /// Whether VP `i` of partition `p` has a stale mark (`mark_stale`), which stays for its next
    /// dispatch. A run looks for one before each plan, once it has opened its CPU's entry gate
    /// (`child::run`). A flush marks its target, then closes that gate and kicks the CPU, so either
    /// the run sees the mark and ends, or the closed gate holds its next entry back.
    pub fn is_stale(&self, p: u64, i: u64) -> bool
        requires
            p < self.len(),
            i < MAX_VPS,
    {
        self.entries[p as usize].stale[(i / 64) as usize].get() & (1u64 << (i % 64)) != 0
    }

    /// Partition `p`'s TSC offset, which every entry of its VPs writes to their control blocks,
    /// and which reference time adds to the host's TSC, read without the lock (`word`).
    pub fn tsc_offset(&self, p: u64) -> u64
        requires
            p < self.len(),
    {
        self.word(p, Word::TscOffset)
    }

    /// Partition `p`'s MSR policy, which DispatchVp reads without the lock: the MSRs that hv
    /// handles for its VPs rather than their VMM, as bits over a fixed list of the MSRs that hv can
    /// handle, which the partition calls define.
    pub fn msrs(&self, p: u64) -> u64
        requires
            p < self.len(),
    {
        let entry = &self.entries[p as usize];
        proof {
            use_type_invariant(entry);
        }
        atomic_with_ghost!(&entry.msrs => load(); ghost g => {})
    }

    /// Sets partition `p`'s MSR policy to `bits`.
    pub fn set_msrs(&self, p: u64, bits: u64)
        requires
            p < self.len(),
    {
        let entry = &self.entries[p as usize];
        proof {
            use_type_invariant(entry);
        }
        atomic_with_ghost!(&entry.msrs => store(bits); ghost g => {});
    }

    /// Partition `p`'s hypercall policy, which DispatchVp reads without the lock: the fast paths
    /// whose TLFS hypercalls hv serves for its VPs rather than their VMM, by bit, as discovery
    /// reports them (bit 1 for the remote TLB flush's four calls).
    pub fn calls(&self, p: u64) -> u64
        requires
            p < self.len(),
    {
        let entry = &self.entries[p as usize];
        proof {
            use_type_invariant(entry);
        }
        atomic_with_ghost!(&entry.calls => load(); ghost g => {})
    }

    /// Sets partition `p`'s hypercall policy to the fast paths of `bits`.
    pub fn set_calls(&self, p: u64, bits: u64)
        requires
            p < self.len(),
    {
        let entry = &self.entries[p as usize];
        proof {
            use_type_invariant(entry);
        }
        atomic_with_ghost!(&entry.calls => store(bits); ghost g => {});
    }

    /// Partition `p`'s guest OS ID (TLFS: `HV_X64_MSR_GUEST_OS_ID`), one of its hypercall page's
    /// MSRs, which DispatchVp reads without the lock (`word`).
    pub fn guest_os_id(&self, p: u64) -> u64
        requires
            p < self.len(),
    {
        self.word(p, Word::GuestOsId)
    }

    /// Partition `p`'s hypercall MSR (TLFS: `HV_X64_MSR_HYPERCALL`), the other MSR of its
    /// hypercall page, which DispatchVp reads without the lock, as the guest OS ID.
    pub fn hypercall_msr(&self, p: u64) -> u64
        requires
            p < self.len(),
    {
        self.word(p, Word::HypercallMsr)
    }

    /// Partition `p`'s reference TSC MSR (TLFS: `HV_X64_MSR_REFERENCE_TSC`), which DispatchVp
    /// reads without the lock, as the hypercall page's MSRs.
    pub fn reference_tsc(&self, p: u64) -> u64
        requires
            p < self.len(),
    {
        self.word(p, Word::ReferenceTsc)
    }

    /// One of partition `p`'s words that DispatchVp reads without the lock: its TSC offset or one
    /// of its synthetic MSRs. Only the lock's holders write them (`set_words`), with the entry's
    /// count odd while they store them, so the read retries until it finds the same even count
    /// before and after its load of the word. It then gets the word as a write left all of them,
    /// never partway through a write.
    #[verifier::exec_allows_no_decreases_clause]
    fn word(&self, p: u64, which: Word) -> u64
        requires
            p < self.len(),
    {
        let entry = &self.entries[p as usize];
        loop {
            proof {
                use_type_invariant(entry);
            }
            let before = atomic_with_ghost!(&entry.count => load(); ghost g => {});
            let value = match which {
                Word::TscOffset => atomic_with_ghost!(&entry.tsc_offset => load(); ghost g => {}),
                Word::GuestOsId => atomic_with_ghost!(&entry.guest_os_id => load(); ghost g => {}),
                Word::HypercallMsr => {
                    atomic_with_ghost!(&entry.hypercall_msr => load(); ghost g => {})
                },
                Word::ReferenceTsc => {
                    atomic_with_ghost!(&entry.reference_tsc => load(); ghost g => {})
                },
            };
            let after = atomic_with_ghost!(&entry.count => load(); ghost g => {});
            if before & 1 == 0 && before == after {
                return value;
            }
            pause();
        }
    }

    /// Sets those of partition `p`'s words that are given: its TSC offset to `offset`, its
    /// hypercall page's MSRs to `page`, the guest OS ID and the hypercall MSR, and its reference
    /// TSC MSR to `reference_tsc`. The table stores them under its lock, last of a write's steps,
    /// after any page that the write places, so the words equal the table's whenever the lock is
    /// free. The lock's holders write one at a time, and each makes the entry's count odd before
    /// its stores and even again after them, so a reader without the lock, which retries while the
    /// count is odd or changes (`word`), sees every word as one write left them all. The words are
    /// then those given, and the rest as they were, as the writer's token says (`written`). A write is
    /// linearized at its count's last store, and a read at its load of the word: a VP that reads
    /// one word and then another can't see one's new value with the other's old one, as it could
    /// while SetVpRegisters sets the TSC and the hypercall page's MSRs. The lock's holder holds the
    /// right to write, `writer`, and the entry's count protocol checks that order: only a write
    /// that its odd count opened stores a word, and its even count closes it (`count`).
    pub fn set_words(
        &self,
        p: u64,
        offset: Option<u64>,
        page: Option<(u64, u64)>,
        reference_tsc: Option<u64>,
        Tracked(writer): Tracked<&mut CountProtocol::writing>,
    )
        requires
            p < self.len(),
            self.writes(p as nat, *old(writer)),
        ensures
            self.writes(p as nat, *final(writer)),
            final(writer).value() == written(old(writer).value(), offset, page, reference_tsc),
    {
        let entry = &self.entries[p as usize];
        proof {
            use_type_invariant(entry);
        }
        let before = atomic_with_ghost!(&entry.count => load(); ghost g => {});
        let count = before | 1;
        proof {
            assert(count % 2 == 1) by (bit_vector)
                requires
                    count == before | 1,
            ;
        }
        atomic_with_ghost!(&entry.count => store(count); ghost g => {
            entry.instance.borrow().open(count, &mut g, writer);
        });
        if let Some(offset) = offset {
            atomic_with_ghost!(&entry.tsc_offset => store(offset); ghost g => {
                entry.instance.borrow().store_tsc_offset(offset, writer, &mut g);
            });
        }
        if let Some((guest_os_id, hypercall_msr)) = page {
            atomic_with_ghost!(&entry.guest_os_id => store(guest_os_id); ghost g => {
                entry.instance.borrow().store_guest_os_id(guest_os_id, writer, &mut g);
            });
            atomic_with_ghost!(&entry.hypercall_msr => store(hypercall_msr); ghost g => {
                entry.instance.borrow().store_hypercall_msr(hypercall_msr, writer, &mut g);
            });
        }
        if let Some(msr) = reference_tsc {
            atomic_with_ghost!(&entry.reference_tsc => store(msr); ghost g => {
                entry.instance.borrow().store_reference_tsc(msr, writer, &mut g);
            });
        }
        let even = if count == u64::MAX {
            0
        } else {
            count + 1
        };
        atomic_with_ghost!(&entry.count => store(even); ghost g => {
            entry.instance.borrow().close(even, &mut g, writer);
        });
    }

    /// Hands out the right to write partition `p`'s words (`set_words`), which the holder of the
    /// partition table's lock, its VP port, takes once (`Children::new`): `None` if it's out
    /// already.
    pub fn writer(&self, p: u64) -> (w: Option<Tracked<CountProtocol::writing>>)
        requires
            p < self.len(),
        ensures
            w matches Some(w) ==> self.writes(p as nat, w@) && w@.value() == unwritten(),
    {
        let entry = &self.entries[p as usize];
        proof {
            use_type_invariant(entry);
        }
        let tracked mut token: Option<CountProtocol::writing> = None;
        let out =
            atomic_with_ghost!(
            &entry.writer => swap(true);
            returning out;
            ghost g => {
                token = g;
                g = None;
            }
        );
        if out {
            None
        } else {
            Some(Tracked(token.tracked_unwrap()))
        }
    }

    /// Sets partition `p`'s count to `count`: odd as a write of its words leaves it partway, or
    /// even once the write is done, for the tests of `word`.
    #[cfg(test)]
    fn set_count(&self, p: u64, count: u64)
        requires
            p < self.len(),
    {
        let entry = &self.entries[p as usize];
        proof {
            use_type_invariant(entry);
        }
        atomic_with_ghost!(&entry.count => store(count); ghost g => {});
    }
}

} // verus!
