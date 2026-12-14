// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The directory of the child partitions' VPs, which DispatchVp reads without the lock that the
//! partition calls hold (docs/architecture/partitions-and-world-switch.md, "VP run ownership").
//!
//! hv allocates it once at boot and never frees it: an entry per partition identifier, with the
//! partition's phase, its TSC offset, its MSR policy, its hypercall page's MSRs, and its reference
//! TSC MSR, a slot per VP index (`slot`), and the rules by which its CPUs take the values of the
//! MSRs that hv switches (`exits::MsrRules`), which DispatchVp checks every VP's values by. A
//! slot's word holds the physical address of the VP's record, a frame from hv's pool, and the VP's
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
use vstd::atomic_ghost::AtomicU64;
use vstd::atomic_with_ghost;
use vstd::prelude::*;
use vstd::raw_ptr::PointsTo;

pub mod events;
pub mod interrupt;
pub mod ipi;
pub mod protocol;
pub mod rearm;
pub mod slot;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::exits::MsrRules;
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

    /// `record` can be an idle VP's: any CPU may load its control block (VMX: its VMCS is clear).
    spec fn parked(record: R) -> bool;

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
    /// The entry of a partition identifier.
    pub struct Entry {
        phase: AtomicU64<_, (), _>,
        tsc_offset: AtomicU64<_, (), _>,
        msrs: AtomicU64<_, (), _>,
        guest_os_id: AtomicU64<_, (), _>,
        hypercall_msr: AtomicU64<_, (), _>,
        page_count: AtomicU64<_, (), _>,
        reference_tsc: AtomicU64<_, (), _>,
        empty_destinations: Counter,
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        invariant on phase is (v: u64, g: ()) {
            true
        }

        invariant on tsc_offset is (v: u64, g: ()) {
            true
        }

        invariant on msrs is (v: u64, g: ()) {
            true
        }

        invariant on guest_os_id is (v: u64, g: ()) {
            true
        }

        invariant on hypercall_msr is (v: u64, g: ()) {
            true
        }

        invariant on page_count is (v: u64, g: ()) {
            true
        }

        invariant on reference_tsc is (v: u64, g: ()) {
            true
        }
    }
}

/// The directory, of records of type `R` that `M` locates.
pub struct Directory<R, M: Records<R>> {
    entries: Vec<Entry>,
    /// VP `i` of partition `p` has slot `p * MAX_VPS + i`.
    slots: Vec<Slot<R, M>>,
    cpus: u64,
    rules: MsrRules,
}

impl<R, M: Records<R>> Directory<R, M> {
    /// Each partition identifier has a slot per VP index, for VPs that run on the directory's CPUs.
    pub closed spec fn wf(&self) -> bool {
        &&& self.slots.len() == self.entries.len() * MAX_VPS
        &&& forall|k: int| 0 <= k < self.slots.len() ==> #[trigger] self.slots[k].key() == k
        &&& forall|k: int|
            0 <= k < self.slots.len() ==> #[trigger] self.slots[k].cpus() == self.cpus as nat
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

    /// A directory for the partition identifiers below `n`, without partitions or VPs, whose VPs
    /// run on the CPUs below `cpus`, which take the values of the MSRs that hv switches by `rules`.
    pub fn new(n: u64, cpus: u64, rules: MsrRules) -> (d: Self)
        requires
            n <= MAX_PARTITIONS,
            cpus <= slot::MAX_CPUS,
        ensures
            d.wf(),
            d.len() == n,
            d.cpus() == cpus,
            d.rules() == rules,
    {
        let slots = slot::slots(n * MAX_VPS, Ghost(cpus as nat));
        // hv's allocator never frees, so the vector takes its final size at once rather than grow.
        let mut entries: Vec<Entry> = Vec::with_capacity(n as usize);
        let mut p: u64 = 0;
        while p < n
            invariant
                p <= n,
                entries.len() == p,
            decreases n - p,
        {
            let phase = AtomicU64::new(Ghost(()), PHASE_NONE, Tracked(()));
            let tsc_offset = AtomicU64::new(Ghost(()), 0, Tracked(()));
            let msrs = AtomicU64::new(Ghost(()), 0, Tracked(()));
            let guest_os_id = AtomicU64::new(Ghost(()), 0, Tracked(()));
            let hypercall_msr = AtomicU64::new(Ghost(()), 0, Tracked(()));
            let page_count = AtomicU64::new(Ghost(()), 0, Tracked(()));
            let reference_tsc = AtomicU64::new(Ghost(()), 0, Tracked(()));
            entries.push(
                Entry {
                    phase,
                    tsc_offset,
                    msrs,
                    guest_os_id,
                    hypercall_msr,
                    page_count,
                    reference_tsc,
                    empty_destinations: Counter::new(),
                },
            );
            p += 1;
        }
        Directory { entries, slots, cpus, rules }
    }

    /// The slot of VP `i` of partition `p`.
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
    {
        proof {
            assert(p * MAX_VPS + i < self.entries.len() * MAX_VPS) by (nonlinear_arith)
                requires
                    p < self.entries.len(),
                    i < MAX_VPS,
            ;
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

    /// Sets partition `p`'s phase. Setup starts a new child's counters even when it reuses an ID.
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

    /// Partition `p`'s TSC offset, which every entry of its VPs writes to their control blocks.
    pub fn tsc_offset(&self, p: u64) -> u64
        requires
            p < self.len(),
    {
        let entry = &self.entries[p as usize];
        proof {
            use_type_invariant(entry);
        }
        atomic_with_ghost!(&entry.tsc_offset => load(); ghost g => {})
    }

    /// Sets partition `p`'s TSC offset.
    pub fn set_tsc_offset(&self, p: u64, offset: u64)
        requires
            p < self.len(),
    {
        let entry = &self.entries[p as usize];
        proof {
            use_type_invariant(entry);
        }
        atomic_with_ghost!(&entry.tsc_offset => store(offset); ghost g => {});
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

    /// Partition `p`'s guest OS ID (TLFS: `HV_X64_MSR_GUEST_OS_ID`), one of its hypercall page's
    /// MSRs, which DispatchVp reads without the lock (`page_msr`).
    pub fn guest_os_id(&self, p: u64) -> u64
        requires
            p < self.len(),
    {
        self.page_msr(p, false)
    }

    /// Partition `p`'s hypercall MSR (TLFS: `HV_X64_MSR_HYPERCALL`), the other MSR of its
    /// hypercall page, which DispatchVp reads without the lock, as the guest OS ID.
    pub fn hypercall_msr(&self, p: u64) -> u64
        requires
            p < self.len(),
    {
        self.page_msr(p, true)
    }

    /// One of partition `p`'s hypercall page's MSRs, the hypercall MSR if `hypercall` and the
    /// guest OS ID otherwise, without the lock. Only the lock's holders write the page's MSRs
    /// (`set_page_msrs`), with the entry's count odd while they store them, so the read retries
    /// until it finds the same even count before and after its load of the MSR. It then gets the
    /// MSR as a write left both of them, never between a write's two stores.
    #[verifier::exec_allows_no_decreases_clause]
    fn page_msr(&self, p: u64, hypercall: bool) -> u64
        requires
            p < self.len(),
    {
        let entry = &self.entries[p as usize];
        loop {
            proof {
                use_type_invariant(entry);
            }
            let before = atomic_with_ghost!(&entry.page_count => load(); ghost g => {});
            let value = if hypercall {
                atomic_with_ghost!(&entry.hypercall_msr => load(); ghost g => {})
            } else {
                atomic_with_ghost!(&entry.guest_os_id => load(); ghost g => {})
            };
            let after = atomic_with_ghost!(&entry.page_count => load(); ghost g => {});
            if before & 1 == 0 && before == after {
                return value;
            }
            pause();
        }
    }

    /// Sets partition `p`'s hypercall page's MSRs: the guest OS ID to `guest_os_id`, and the
    /// hypercall MSR to `hypercall_msr`. The table stores them under its lock, last of a write's
    /// steps, after the page's code, so the mirror equals the table's MSRs whenever the lock is
    /// free. The lock's holders write one at a time, and each makes the entry's count odd before
    /// its two stores and even again after them, so a reader without the lock, which retries
    /// while the count is odd or changes (`page_msr`), sees both MSRs as one write left them. A
    /// write is linearized at its count's last store, and a read at its load of the MSR: a VP
    /// that reads one MSR and then the other can't see one MSR's new value with the other's old
    /// one, as it could while SetVpRegisters sets both.
    pub fn set_page_msrs(&self, p: u64, guest_os_id: u64, hypercall_msr: u64)
        requires
            p < self.len(),
    {
        let entry = &self.entries[p as usize];
        proof {
            use_type_invariant(entry);
        }
        let count = atomic_with_ghost!(&entry.page_count => load(); ghost g => {}) | 1;
        atomic_with_ghost!(&entry.page_count => store(count); ghost g => {});
        atomic_with_ghost!(&entry.guest_os_id => store(guest_os_id); ghost g => {});
        atomic_with_ghost!(&entry.hypercall_msr => store(hypercall_msr); ghost g => {});
        let even = if count == u64::MAX {
            0
        } else {
            count + 1
        };
        atomic_with_ghost!(&entry.page_count => store(even); ghost g => {});
    }

    /// Partition `p`'s reference TSC MSR (TLFS: `HV_X64_MSR_REFERENCE_TSC`), which DispatchVp
    /// reads without the lock. It's one word, so a read sees it as one write left it, and is
    /// linearized at its load.
    pub fn reference_tsc(&self, p: u64) -> u64
        requires
            p < self.len(),
    {
        let entry = &self.entries[p as usize];
        proof {
            use_type_invariant(entry);
        }
        atomic_with_ghost!(&entry.reference_tsc => load(); ghost g => {})
    }

    /// Sets partition `p`'s reference TSC MSR to `msr`. The table stores it under its lock, last
    /// of a write's steps, after the page, so the mirror equals the table's MSR whenever the lock
    /// is free. A write is linearized at this store.
    pub fn set_reference_tsc(&self, p: u64, msr: u64)
        requires
            p < self.len(),
    {
        let entry = &self.entries[p as usize];
        proof {
            use_type_invariant(entry);
        }
        atomic_with_ghost!(&entry.reference_tsc => store(msr); ghost g => {});
    }

    /// Sets partition `p`'s count to `count`: odd as a write of the page's MSRs leaves it partway,
    /// or even once the write is done, for the tests of `page_msr`.
    #[cfg(test)]
    fn set_page_count(&self, p: u64, count: u64)
        requires
            p < self.len(),
    {
        let entry = &self.entries[p as usize];
        proof {
            use_type_invariant(entry);
        }
        atomic_with_ghost!(&entry.page_count => store(count); ghost g => {});
    }
}

} // verus!
