// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The children's VPs (§4.4): the directory through which hv finds a child and its VPs without the
//! lock that serializes the partition, memory, and VP calls, since DispatchVp doesn't take it.
//!
//! The directory has an entry per slot of the partition table, which hv allocates at boot and
//! never frees: the phase of the child in the slot, and a run-owner word per VP, which points at
//! the VP's record, pool frames that hold its control block, registers, and CPUID table. A
//! dispatch reads them, and a VP of a child in setup never runs. The partition calls keep the
//! phases in step with the table, under the lock (see "VP run ownership" in
//! docs/architecture/partitions-and-world-switch.md).
//!
//! The VPs' view is the lock holder's: its VPs are idle, since a dispatch, which runs a VP outside
//! the lock, is invisible from inside it, and their registers, activity, and pending events are as
//! the lock holder last read them. Those are exact while nothing can run the VP: when its child is
//! in setup, and while the lock holder holds it.

use hv_abi_verus::diag::VpStats;
#[cfg(verus_only)]
use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_hypercall::page::Page;
use hv_mm::frames::Frames;
#[cfg(verus_only)]
use hv_mm::table::PARTITIONS;
#[cfg(verus_only)]
use hv_spec::abi;
#[cfg(verus_only)]
use hv_spec::abi::apic::state::{
    state_of as apic_state_of, state_regs as apic_state_regs, state_valid as apic_state_valid,
};
#[cfg(verus_only)]
use hv_spec::abi::apic::vlapic_names;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::{known_register, xsave_regs, xsave_size};
#[cfg(verus_only)]
use hv_spec::abi::encode::xsave_state;
#[cfg(verus_only)]
use hv_spec::abi::held;
#[cfg(verus_only)]
use hv_spec::abi::pages;
#[cfg(verus_only)]
use hv_spec::exit::is_sipi;
#[cfg(verus_only)]
use hv_spec::hypercall::partition::handleable_msrs;
#[cfg(verus_only)]
use hv_spec::hypercall::supported_cpuid;
#[cfg(verus_only)]
use hv_spec::hypercall::translate;
#[cfg(verus_only)]
use hv_spec::hypercall::vp::{cpuid_allowed, cpuid_reset_regs, page_registers, pkru_saved};
#[cfg(verus_only)]
use hv_spec::prim::{Frame, RegId, Regs, VpRef};
use hv_spec::prim::{Gfn, Mapping};
#[cfg(verus_only)]
use hv_spec::state::{
    Activity, Backend, CpuidKey, Event, HypercallPage, IrqSource, Phase, RunState,
};
use hv_spec::state::{Receipt, Vp};
use vstd::prelude::*;

#[cfg(verus_only)]
use super::spec::{
    apic_fold, apic_held, apic_read, apic_written, held_regs, marked, page_reads, set_regs, stage_b,
};
#[cfg(verus_only)]
use super::spec::{
    cpuid_of, hypercall_frame, keeps_page_of, keeps_tsc_page_of, msr_set, pool_of, retabled,
    root_page, tsc_frame, tsc_stored,
};
use super::{AddressSpace, CurrentRoot, NestedRoot, NoMemory, Stores};
#[cfg(verus_only)]
use crate::guest::read_through;
#[cfg(verus_only)]
use crate::partition::vp::page::shows;
#[cfg(verus_only)]
use crate::partition::vp::spec::regs_of;
use hv_abi_verus::register::register_name as name;

verus! {

/// The most VPs that a child can have (hv-abi's `discovery::MAX_VPS`): VP indices are below it.
pub const MAX_VPS: u32 = 256;

/// The TSC's register name (hv-abi's `RegisterName::TSC`). A VP's TSC is the host's plus its
/// child's TSC offset, which writing it sets, for all the child's VPs.
pub const TSC: u32 = 0x0008_0000;

/// RIP's register name (hv-abi's `RegisterName::RIP`).
pub const RIP: u32 = 0x0002_0010;

/// The interrupt state's register name (hv-abi's `RegisterName::INTERRUPT_STATE`). Its bit 0 is the
/// STI or MOV SS interrupt shadow.
pub const INTERRUPT_STATE: u32 = 0x0001_0003;

/// The internal activity state's register name (hv-abi's
/// `RegisterName::INTERNAL_ACTIVITY_STATE`). Writing it, which takes only zero, makes a VP active.
pub const INTERNAL_ACTIVITY_STATE: u32 = 0x0000_0004;

/// The hypercall MSR's register name (hv-abi's `RegisterName::HYPERCALL`), one of the hypercall
/// page's registers, which a child's VPs share.
pub const HYPERCALL: u32 = 0x0009_0001;

/// The guest OS ID's register name (hv-abi's `RegisterName::GUEST_OS_ID`), the hypercall page's
/// other register.
pub const GUEST_OS_ID: u32 = 0x0009_0002;

/// The reference TSC MSR's register name (hv-abi's `RegisterName::REFERENCE_TSC`), the reference
/// TSC page's register, which a child's VPs share too.
pub const REFERENCE_TSC: u32 = 0x0009_0017;

/// The pending interruption's PIC origin's register name (hv-abi's
/// `RegisterName::PENDING_INTERRUPTION_ORIGIN`), hv's own, which only a stage B VP has.
pub const PENDING_INTERRUPTION_ORIGIN: u32 = 0x8001_0002;

/// The name of the first of the two registers of the events that hv holds for a stage A VP
/// (hv-abi's `RegisterName::HELD_EVENTS0`, hv-spec's `abi::held`): those with vectors 0 to 127.
pub const HELD_EVENTS0: u32 = 0x8001_0004;

/// The second one's (hv-abi's `RegisterName::HELD_EVENTS1`): vectors 128 to 255.
pub const HELD_EVENTS1: u32 = 0x8001_0005;

/// The dwords of a stage B VP's `APIC` state (hv-abi's `InterruptControllerState`, hv-spec's
/// `abi::apic::state::DWORDS`), which `Vps::get_apic_state` and `Vps::set_apic_state` take.
pub const APIC_STATE_DWORDS: usize = 44;

/// A call found the VP that it needs idle running, on CPU `cpu`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Running {
    pub cpu: u32,
}

/// An entry of a VP's CPUID table (hv-abi's `CpuidEntry`): the results of leaf `leaf`, for
/// subleaf `subleaf` if `significant`, else for every subleaf.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CpuidEntry {
    pub leaf: u32,
    pub subleaf: u32,
    pub significant: bool,
    pub result: [u32; 4],
}

/// The registers that a stage B VP's APIC side holds (`spec::apic_held`), as GetVpRegisters reads
/// them (`Vps::get_apic`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ApicRegs {
    pub apic_base: u64,
    pub initial_apic_id: u64,
    pub tsc_deadline: u64,
    pub cr8: u64,
    pub latched: u64,
    pub activity: u64,
}

impl ApicRegs {
    /// Register `n`'s value, for one that the APIC side holds.
    pub open spec fn value(&self, n: nat) -> int {
        if n == name::APIC_BASE.0 {
            self.apic_base as int
        } else if n == name::INITIAL_APIC_ID.0 {
            self.initial_apic_id as int
        } else if n == name::TSC_DEADLINE.0 {
            self.tsc_deadline as int
        } else if n == name::CR8.0 {
            self.cr8 as int
        } else if n == name::LATCHED_INIT_SIPI.0 {
            self.latched as int
        } else {
            self.activity as int
        }
    }

    /// Register `n`, one that the APIC side holds.
    pub fn get(&self, n: u32) -> (r: u64)
        requires
            apic_held(n as nat),
        ensures
            r as int == self.value(n as nat),
    {
        if n == name::APIC_BASE.0 {
            self.apic_base
        } else if n == name::INITIAL_APIC_ID.0 {
            self.initial_apic_id
        } else if n == name::TSC_DEADLINE.0 {
            self.tsc_deadline
        } else if n == name::CR8.0 {
            self.cr8
        } else if n == name::LATCHED_INIT_SIPI.0 {
            self.latched
        } else {
            self.activity
        }
    }

    /// Whether register `n` is one that the APIC side holds (`spec::apic_held`).
    pub fn holds(n: u32) -> (r: bool)
        ensures
            r == apic_held(n as nat),
    {
        n == name::APIC_BASE.0 || n == name::INITIAL_APIC_ID.0 || n == name::TSC_DEADLINE.0 || n
            == name::CR8.0 || n == name::LATCHED_INIT_SIPI.0 || n == name::INTERNAL_ACTIVITY_STATE.0
    }
}

/// Event `e`, pending at a VP of child `p`, comes from a source that hv-spec permits there
/// (`State::permitted_source`) and that the VP's view holds: the VMM, or one of `p`'s VPs. It's
/// opaque, so that the calls that only pass it on don't unfold it.
#[verifier::opaque]
pub open spec fn from_child(e: Event, p: nat) -> bool {
    e.source is Vmm || (e.source matches IrqSource::Vp { from } && from.partition == p)
}

/// The VP directory.
pub trait Vps: Sized {
    /// The phase of the child in slot `p`, as a dispatch reads it, or `None` if the slot holds no
    /// child.
    spec fn phase(&self, p: nat) -> Option<Phase>;

    /// The VPs of the child in slot `p`, by index, as the lock holder sees them.
    spec fn vps(&self, p: nat) -> Map<nat, Vp>;

    /// The pool frames that hold the records of the VPs of the child in slot `p`.
    spec fn metadata(&self, p: nat) -> Set<Frame>;

    /// The VP that the lock holder holds, if any: no dispatch runs it until `release`.
    spec fn held(&self) -> Option<VpRef>;

    /// hv's CPUs, fixed at boot: their indices are below it. A dispatch runs a VP on one of them.
    spec fn cpus(&self) -> nat;

    /// The VP states that hv can enter a child's VP in, fixed at boot: hv-spec's
    /// `Platform::enterable`, which DispatchVp's refusals read (`hypercall::vp::state_valid`), as
    /// the backend's checks give it (hv-vp's `record::spec::enterable`).
    spec fn enterable(&self) -> ISet<(Regs, Activity)>;

    /// The TSC offset of the child in slot `p`, which its VPs' dispatches load without the lock:
    /// what the VPs read as their TSC, less the host's.
    spec fn tsc_offset(&self, p: nat) -> u64;

    /// The synthetic MSRs of the child in slot `p` that place its pages: the hypercall page's
    /// (TLFS: `HV_X64_MSR_GUEST_OS_ID` and `HV_X64_MSR_HYPERCALL`), and the reference TSC page's
    /// (`HV_X64_MSR_REFERENCE_TSC`), which the TLFS defines for the partition as a whole: hv-spec's
    /// `Partition::hypercall_page`, which hv keeps for a child whose MSR policy holds them (the
    /// enlightenments' fast paths 0 and 4). Only the lock holder writes them, and the child's VPs'
    /// dispatches read them without the lock. Zero when the child is created.
    spec fn hypercall_page(&self, p: nat) -> HypercallPage;

    /// The MSR policy of the child in slot `p`, if its VMM set one: the MSRs that hv handles for
    /// the child, by passing them through or switching them, while its VPs' accesses to every
    /// other MSR exit to the VMM. A child whose VMM set none has hv-abi's default policy.
    spec fn msrs(&self, p: nat) -> Option<Set<nat>>;

    /// The MSRs that hv can handle for a child (hv-abi's `handleable_msrs`).
    spec fn handleable() -> Set<nat>;

    /// The bound below which the root of a child's nested tables must lie for hv's CPUs to load
    /// it (`create`): 2 to the physical-address width that they share.
    spec fn nested_bound() -> u64;

    /// The backend of hv's processors, whose hypercall instruction the hypercall page holds
    /// (`write_hypercall_page`).
    spec fn backend() -> Backend;

    /// Whether a load of the word at host-physical address `addr` gave `value`: `HostRam::gave`
    /// of the host RAM through which `translate` reads a child's memory, which only its loads make
    /// true.
    spec fn gave(addr: u64, value: u64) -> bool;

    /// Whether hv accepts `result` for `key` in a child VP's CPUID table (hv-abi's
    /// `cpuid_allowed`), whatever the child's stage: any results in the hypervisor leaves,
    /// 4000_0000h to 4FFF_FFFFh (hv-spec's `exit::hypervisor_leaf`), which the VMM emulates, and
    /// elsewhere only features that hv can virtualize, those of its own local APIC among them,
    /// which SetVpCpuid refuses in a stage A child (hv-spec's `cpuid_allowed_in`).
    spec fn cpuid_allowed(key: CpuidKey, result: (nat, nat, nat, nat)) -> bool;

    /// What hv can virtualize for CPUID leaf and subleaf `query` (hv-abi's `supported_cpuid`): the
    /// CPU's results, but for the features whose state hv doesn't switch or that a child must not
    /// see, and nothing in the hypervisor leaves, 4000_0000h to 4FFF_FFFFh, which are the VMM's.
    spec fn supported(query: (nat, nat)) -> (nat, nat, nat, nat);

    /// Register `name` is one of v0's (hv-abi's `known_register`).
    spec fn known(name: nat) -> bool;

    /// v0's registers aren't the hypercall page's (hv-spec's `vp::page_registers`), which a VMM
    /// names only for a child whose page hv keeps, and which the child holds for all its VPs
    /// (`page_msrs`) rather than each VP.
    proof fn lemma_known_pages()
        ensures
            forall|n: nat| #[trigger] Self::known(n) ==> !page_registers().contains(n),
    ;

    /// What register `name` reads as while a VP's state doesn't hold it: its value in the
    /// power-up state, in the TLFS format (hv-abi's `reset_value`).
    spec fn reset_value(name: nat) -> int;

    /// Whether register `name` of a VP with CPUID table `cpuid` may hold `value` (hv-abi's
    /// `value_valid`): it sets no reserved bit, and only features that the table reports. A
    /// register's validity doesn't depend on the others, which DispatchVp checks together.
    spec fn value_valid(cpuid: Map<CpuidKey, (nat, nat, nat, nat)>, name: nat, value: int) -> bool;

    spec fn wf(&self) -> bool;

    /// What hv-vp's dispatch keeps of a VP that a triple fault shut down, in its run or before it
    /// (a dispatch that finds the VP shut down returns it without entering it): its claim on the
    /// VP's record, by which the VP stays the dispatching CPU's until `park_shut`.
    type Shut;

    /// `c` is what a dispatch kept of VP `i` of the child in slot `p` (`Shut`).
    spec fn shut_claim(&self, p: nat, i: nat, c: Self::Shut) -> bool;

    /// VP `i` of the child in slot `p` is parked shut (`park_shut`): no dispatch runs it, so a
    /// hold or a deletion finds it still, even while its view doesn't show it shut down. Only a
    /// hold, release, deletion, or `park_shut` of the VP changes it.
    spec fn parked_shut(&self, p: nat, i: nat) -> bool;

    /// FinalizePartition moved the APIC side of stage B VP `i` of the child in slot `p` from the
    /// VP's record into its slot as VP view `vp` has it (`finalize`): its write of the side is in
    /// the slot's history (hv-vp's `apic::history`), and holds `vp`'s registers, as hv-spec's model
    /// reads them, its pending events, the NMI and the latched INIT and SIPI among them, and its
    /// activity, so the slot's side right after that write is `vp`'s. hv-vp's port keeps that
    /// write's entry of the history (by its code; only `finalize` ensures `handed`).
    spec fn handed(&self, p: nat, i: nat, vp: Vp) -> bool;

    /// The port's specs are the ABI's, as hv-spec states them: the port knows v0's register names,
    /// and its reset values, its value checks, the MSRs that hv can handle, and the CPUID results
    /// that hv accepts and can virtualize are hv-abi's.
    proof fn lemma_abi()
        ensures
            forall|n: nat| known_register(n) ==> #[trigger] Self::known(n),
            forall|n: nat| #[trigger] Self::reset_value(n) == abi::reset_value(n),
            forall|v: Vp, n: nat, value: int| #[trigger]
                Self::value_valid(v.cpuid, n, value) == abi::value_valid(v, n, value),
            Self::handleable() == handleable_msrs(),
            forall|key: CpuidKey, result: (nat, nat, nat, nat)| #[trigger]
                Self::cpuid_allowed(key, result) == cpuid_allowed(key, result),
            forall|q: (nat, nat)| #[trigger] Self::supported(q) == supported_cpuid(q),
    ;

    /// The port knows only v0's register names (hv-abi's `known_register`), none of which marks a
    /// stage B VP (`spec::stage_b`): `lemma_abi`'s converse for them, apart so that only the calls
    /// that need it pay for it.
    proof fn lemma_known_only()
        ensures
            forall|n: nat| #[trigger] Self::known(n) ==> known_register(n),
    ;

    /// Slot `p`, which holds no child, holds a new child in setup.
    fn open(&mut self, p: u16)
        requires
            old(self).wf(),
            0 < p < PARTITIONS,
            old(self).phase(p as nat) is None,
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            final(self).phase(p as nat) == Some(Phase::Setup),
            forall|q: nat| q != p ==> #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            final(self).held() == old(self).held(),
            final(self).tsc_offset(p as nat) == 0,
            forall|q: nat|
                q != p ==> #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            final(self).hypercall_page(p as nat) == (HypercallPage {
                guest_os_id: 0,
                msr: 0,
                reference_tsc: 0,
            }),
            forall|q: nat|
                q != p ==> #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            final(self).msrs(p as nat) is None,
            forall|q: nat| q != p ==> #[trigger] final(self).msrs(q) == old(self).msrs(q),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
    ;

    /// The setup of child `p` ends: its VPs can run. Each stage B VP's APIC side moves from its
    /// record into its slot as the VP's view has it (`handed`).
    fn finalize(&mut self, p: u16)
        requires
            old(self).wf(),
            old(self).phase(p as nat) == Some(Phase::Setup),
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            final(self).phase(p as nat) == Some(Phase::Finalized),
            forall|q: nat| q != p ==> #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            final(self).held() == old(self).held(),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
            forall|i: nat| #[trigger]
                final(self).vps(p as nat).contains_key(i) && stage_b(final(self).vps(p as nat)[i])
                    ==> final(self).handed(p as nat, i, final(self).vps(p as nat)[i]),
    ;

    /// Child `p`, which has no VPs, is gone, and its slot holds no child.
    fn close(&mut self, p: u16)
        requires
            old(self).wf(),
            old(self).phase(p as nat) is Some,
            old(self).vps(p as nat).is_empty(),
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            final(self).phase(p as nat) is None,
            forall|q: nat| q != p ==> #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            final(self).held() == old(self).held(),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
    ;

    /// Whether child `p` has no VPs.
    fn is_empty(&self, p: u16) -> (empty: bool)
        requires
            self.wf(),
        ensures
            empty == self.vps(p as nat).is_empty(),
    ;

    /// Whether child `p` has VP `i`.
    fn exists(&self, p: u16, i: u32) -> (exists: bool)
        requires
            self.wf(),
        ensures
            exists == self.vps(p as nat).contains_key(i as nat),
    ;

    /// The number of child `p`'s VPs, for GetStats.
    fn vp_count(&self, p: u16) -> (n: u32)
        requires
            self.wf(),
        ensures
            n == self.vps(p as nat).len(),
    ;

    /// The destination-based VMM interrupts that named no VP of child `p`, for GetStats.
    fn empty_destinations(&self, p: u16) -> u64
        requires
            self.wf(),
            self.phase(p as nat) is Some,
    ;

    /// The number of pool frames that child `p`'s VPs' records hold, its metadata in the VP
    /// directory, which GetStats counts among the child's (hv-abi's `PartitionStats`).
    fn vp_frames(&self, p: u16) -> (n: u64)
        requires
            self.wf(),
        ensures
            n as nat == self.metadata(p as nat).len(),
    ;

    /// VP `i` of child `p`'s counters, for GetStats, which doesn't specify them. A dispatch may
    /// change them meanwhile, so reading them needs no hold.
    fn stats(&self, p: u16, i: u32) -> VpStats
        requires
            self.wf(),
            self.vps(p as nat).contains_key(i as nat),
    ;

    /// Whether frame `frame` is in the run page of a VP.
    fn in_run_page(&self, frame: u64) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == exists|p: nat, i: nat|
                #![trigger self.vps(p)[i].run_page.contains(frame as nat)]
                self.vps(p).contains_key(i) && self.vps(p)[i].run_page.contains(frame as nat),
    ;

    /// VP `i` of child `p`, which is in setup and has no VP `i`: idle and active, in its reset
    /// state, with nothing pending and an empty CPUID table, with the run page of root frames
    /// `run_page`, and with `nested_root`, the physical address of the root of `p`'s nested tables
    /// (VMX: its EPT; SVM: its NPT), 4-KByte aligned and below `nested_bound`, which its
    /// dispatches load without the lock, and the token that says that it's `p`'s now, which the VP
    /// keeps for its entries. In a stage B child (`apic`), its APIC holds its power-up
    /// state too, with the base, the ID, and the timer's clock that hv-spec's CreateVp gives it
    /// (`abi::apic::defaults`), whose rate is `apic`'s. Its records come from the pool: its control
    /// block, its registers, and its XSAVE area. When it fails, nothing changes, the frames are as
    /// they were, and the token comes back, so that no dispatch can enter a VP `i` of `p`.
    fn create(
        &mut self,
        frames: &mut Frames,
        p: u16,
        i: u32,
        nested_root: (u64, Tracked<CurrentRoot<'_>>),
        run_page: [u64; 2],
        apic: Option<u64>,
    ) -> (r: Result<(), (NoMemory, Tracked<NestedRoot>)>)
        requires
            old(self).wf(),
            old(frames).wf(),
            0 < p < PARTITIONS,
            i < MAX_VPS,
            old(self).phase(p as nat) == Some(Phase::Setup),
            !old(self).vps(p as nat).contains_key(i as nat),
            run_page[0] != run_page[1],
            nested_root.0 % 4096 == 0,
            nested_root.0 < Self::nested_bound(),
            nested_root.1@.vp() == (VpRef { partition: p as nat, index: i as nat }),
            nested_root.1@.root() == nested_root.0,
            old(self).metadata(p as nat) <= pool_of(old(frames)@, p as nat),
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            final(frames).wf(),
            final(frames).capacity() == old(frames).capacity(),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| q != p ==> #[trigger] final(self).metadata(q) == old(self).metadata(q),
            final(self).held() == old(self).held(),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
            match r {
                Ok(()) => {
                    &&& final(self).vps(p as nat) == old(self).vps(p as nat).insert(
                        i as nat,
                        Vp {
                            run: RunState::Idle,
                            activity: Activity::Active,
                            regs: match apic {
                                Some(rate) => abi::apic::defaults(i as nat, rate as nat),
                                None => Map::empty(),
                            },
                            events: Set::empty(),
                            cpuid: Map::empty(),
                            run_page: set![run_page[0] as nat, run_page[1] as nat],
                            window: false,
                        },
                    )
                    &&& old(self).metadata(p as nat) <= final(self).metadata(p as nat)
                    &&& retabled(
                        old(frames)@,
                        final(frames)@,
                        p as nat,
                        old(self).metadata(p as nat),
                        final(self).metadata(p as nat),
                    )
                },
                Err((_, root)) => {
                    &&& root@.vp() == (VpRef { partition: p as nat, index: i as nat })
                    &&& final(self).vps(p as nat) == old(self).vps(p as nat)
                    &&& final(self).metadata(p as nat) == old(self).metadata(p as nat)
                    &&& final(frames)@ == old(frames)@
                },
            },
    ;

    /// Deletes VP `i` of child `p` unless a dispatch runs it, returns its records to the pool, and
    /// gives back the token that the VP got from `create`, which each of its entries needs: so no
    /// dispatch enters the VP any more.
    /// A VP of a child in setup never runs; a dispatch that only checks a finalized child's VP
    /// holds it briefly, and the deletion waits for it. If the VP runs, nothing changes, and the
    /// CPU that runs it isn't `me`, the caller's, since a dispatch parks its VP before it returns.
    /// A VP whose view is shut down doesn't run. One that a triple fault shut down while the view
    /// still shows it otherwise may still be kept by its dispatch until hv's glue parks it
    /// (`park_shut`), so the deletion may still find it running, but not once it's parked shut.
    fn delete(&mut self, frames: &mut Frames, p: u16, i: u32, me: u32) -> (r: Result<
        Tracked<NestedRoot>,
        Running,
    >)
        requires
            old(self).wf(),
            old(frames).wf(),
            old(self).held() is None,
            0 < p < PARTITIONS,
            old(self).vps(p as nat).contains_key(i as nat),
            old(self).metadata(p as nat) <= pool_of(old(frames)@, p as nat),
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            final(frames).wf(),
            final(frames).capacity() == old(frames).capacity(),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| q != p ==> #[trigger] final(self).metadata(q) == old(self).metadata(q),
            final(self).held() == old(self).held(),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            forall|q: nat, j: nat|
                (q != p || j != i) ==> #[trigger] final(self).parked_shut(q, j) == old(
                    self,
                ).parked_shut(q, j),
            old(self).parked_shut(p as nat, i as nat) ==> r is Ok,
            match r {
                Ok(root) => {
                    &&& root@.vp() == (VpRef { partition: p as nat, index: i as nat })
                    &&& final(self).vps(p as nat) == old(self).vps(p as nat).remove(i as nat)
                    &&& final(self).metadata(p as nat) <= old(self).metadata(p as nat)
                    &&& final(self).vps(p as nat).is_empty() ==> final(self).metadata(
                        p as nat,
                    ).is_empty()
                    &&& retabled(
                        old(frames)@,
                        final(frames)@,
                        p as nat,
                        old(self).metadata(p as nat),
                        final(self).metadata(p as nat),
                    )
                },
                Err(Running { cpu }) => {
                    &&& old(self).phase(p as nat) == Some(Phase::Finalized)
                    &&& cpu < old(self).cpus() && cpu != me
                    &&& final(self).vps(p as nat) == old(self).vps(p as nat)
                    &&& final(self).metadata(p as nat) == old(self).metadata(p as nat)
                    &&& final(frames)@ == old(frames)@
                    &&& !(old(self).vps(p as nat)[i as nat].activity is Shutdown)
                },
            },
    ;

    /// Holds VP `i` of child `p`, which is finalized, for the lock holder, unless a dispatch runs
    /// it: no dispatch runs the VP until `release`. A dispatch that only checks the VP holds it
    /// briefly, and the hold waits for it. The VP's view is then exact, but for a shut-down VP's
    /// pending events (below). A stage A VP's registers and activity are refreshed from its record,
    /// and its pending events from its slot's event words; a stage B VP's from its record and its
    /// APIC side. The pending events come from the sources that hv-spec permits at a child's VP
    /// (`from_child`). The refresh keeps the VP's stage (`spec::stage_b`). If the VP runs, nothing
    /// changes, and the CPU that runs it isn't `me`, the caller's, since a dispatch parks its VP
    /// before it returns. A VP of a child in setup needs no hold. A VP whose view is shut down
    /// doesn't run: no dispatch takes it until a call revives it under the lock, so its hold keeps
    /// its view and can only add pending events. It needn't add those that IPIs pended at a stage B
    /// VP's APIC side meanwhile: the call that revives the VP takes them, with the side that it
    /// writes. One that a triple fault shut down while the view still shows it otherwise may still
    /// be kept by its dispatch until hv's glue parks it (`park_shut`), so the hold may still find
    /// it running, but not once it's parked shut.
    fn hold(&mut self, p: u16, i: u32, me: u32) -> (r: Result<(), Running>)
        requires
            old(self).wf(),
            old(self).held() is None,
            old(self).phase(p as nat) == Some(Phase::Finalized),
            old(self).vps(p as nat).contains_key(i as nat),
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            forall|q: nat, j: nat|
                (q != p || j != i) ==> #[trigger] final(self).parked_shut(q, j) == old(
                    self,
                ).parked_shut(q, j),
            old(self).parked_shut(p as nat, i as nat) ==> r is Ok,
            match r {
                Ok(()) => {
                    let (before, after) = (old(self).vps(p as nat), final(self).vps(p as nat));
                    let vp = after[i as nat];
                    &&& final(self).held() == Some(VpRef { partition: p as nat, index: i as nat })
                    &&& after == before.insert(i as nat, vp)
                    &&& vp == (Vp {
                        regs: vp.regs,
                        activity: vp.activity,
                        events: vp.events,
                        ..before[i as nat]
                    })
                    &&& stage_b(vp) == stage_b(before[i as nat])
                    &&& forall|e: Event| #[trigger]
                        vp.events.contains(e) ==> from_child(e, p as nat)
                    &&& before[i as nat].activity is Shutdown ==> {
                        &&& vp == (Vp { events: vp.events, ..before[i as nat] })
                        &&& before[i as nat].events.subset_of(vp.events)
                    }
                },
                Err(Running { cpu }) => {
                    &&& final(self).held() is None
                    &&& cpu < old(self).cpus() && cpu != me
                    &&& final(self).vps(p as nat) == old(self).vps(p as nat)
                    &&& !(old(self).vps(p as nat)[i as nat].activity is Shutdown)
                },
            },
    ;

    /// Lets the VP that the lock holder holds go: a dispatch may run it again.
    fn release(&mut self)
        requires
            old(self).wf(),
            old(self).held() is Some,
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            final(self).held() is None,
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            forall|q: nat, j: nat|
                old(self).held() != Some(VpRef { partition: q, index: j })
                    ==> #[trigger] final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
    ;

    /// Parks VP `i` of child `p`, which a triple fault shut down, in a dispatch's run or before it,
    /// with what the dispatch kept of it, `c`: no dispatch takes the VP until a call revives it
    /// under the lock. hv's DispatchVp glue calls it under the lock after the dispatch, so until
    /// then a hold finds the VP running on the dispatching CPU, and from then on, the VP is parked
    /// shut. The lock holder's view doesn't change, since the model's DispatchVp already took
    /// effect.
    fn park_shut(&mut self, p: u16, i: u32, c: Self::Shut)
        requires
            old(self).wf(),
            old(self).held() is None,
            old(self).phase(p as nat) == Some(Phase::Finalized),
            old(self).vps(p as nat).contains_key(i as nat),
            old(self).shut_claim(p as nat, i as nat, c),
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            final(self).held() is None,
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            final(self).parked_shut(p as nat, i as nat),
            forall|q: nat, j: nat|
                (q != p || j != i) ==> #[trigger] final(self).parked_shut(q, j) == old(
                    self,
                ).parked_shut(q, j),
    ;

    /// Copies the register page of VP `i` of child `p`, which is still, into `page`: its child is in
    /// setup, or the lock holder holds it. The page is the root's, which the VMM may write at any
    /// time, so the copy may hold any bytes, and the call that made it acts on the copy alone.
    fn copy_registers(&self, p: u16, i: u32, page: &mut Page)
        requires
            self.wf(),
            self.vps(p as nat).contains_key(i as nat),
            self.phase(p as nat) == Some(Phase::Setup) || self.held() == Some(
                VpRef { partition: p as nat, index: i as nat },
            ),
    ;

    /// Rewrites the register page of VP `i` of child `p`, which is still, from the VP's state, with
    /// no field dirty (docs/abi.md, "Page 1, registers"), and returns the bytes that it wrote
    /// there: each register as GetVpRegisters reads it (`spec::page_reads`), so a stage B VP's CR8
    /// as its TPR's class. A call that changes the VP's state does it when it succeeds, so that the
    /// VMM's copy of the registers is current and the dirty bits that the call took are clear. The
    /// page is the root's, which the view doesn't hold.
    fn rewrite_page(&self, p: u16, i: u32) -> (r: Ghost<Seq<u8>>)
        requires
            self.wf(),
            self.vps(p as nat).contains_key(i as nat),
            self.phase(p as nat) == Some(Phase::Setup) || self.held() == Some(
                VpRef { partition: p as nat, index: i as nat },
            ),
        ensures
            shows(r@, page_reads(self.vps(p as nat)[i as nat])),
    ;

    /// The value of register `name`, which isn't the TSC, of VP `i` of child `p`, which is still:
    /// its child is in setup, or the lock holder holds it. A register that the VP's state doesn't
    /// hold reads as its reset value. A stage B VP's PIC origin (`PENDING_INTERRUPTION_ORIGIN`)
    /// reads as its view holds it, too.
    fn get(&self, p: u16, i: u32, name: u32) -> (value: u128)
        requires
            self.wf(),
            self.vps(p as nat).contains_key(i as nat),
            self.phase(p as nat) == Some(Phase::Setup) || self.held() == Some(
                VpRef { partition: p as nat, index: i as nat },
            ),
            Self::known(name as nat) || name == PENDING_INTERRUPTION_ORIGIN && stage_b(
                self.vps(p as nat)[i as nat],
            ),
            name != TSC,
        ensures
            value as int == if self.vps(p as nat)[i as nat].regs.contains_key(name as nat) {
                self.vps(p as nat)[i as nat].regs[name as nat]
            } else {
                Self::reset_value(name as nat)
            },
    ;

    /// The registers that stage B VP `i` of child `p`, which is still, keeps in its APIC side
    /// (`spec::apic_held`), as GetVpRegisters reads them (`spec::apic_read`). In setup, the VP's
    /// record holds the side, which only these calls reach, so the read takes effect at the call
    /// and the view stays. Once the child is finalized, the read takes effect in one hold of the
    /// side's lock: the view takes its APIC's registers, its activity, and its pending events from
    /// the side as the hold found it, since IPIs may have pended events, or set the APIC's error
    /// register, since the view last read the side. The record's registers keep their values, and
    /// a shut-down VP stays shut down and keeps every register but its vLAPIC's (hv-spec's
    /// `abi::apic::vlapic_names`): nothing changes its record until a call revives it. Its pending
    /// events only grow, but for a latched SIPI that an INIT drops: only deliveries, other CPUs'
    /// IPIs and the VMM's interrupts, reach its side meanwhile.
    fn get_apic(&mut self, p: u16, i: u32) -> (r: ApicRegs)
        requires
            old(self).wf(),
            old(self).vps(p as nat).contains_key(i as nat),
            old(self).phase(p as nat) == Some(Phase::Setup) || old(self).held() == Some(
                VpRef { partition: p as nat, index: i as nat },
            ),
            stage_b(old(self).vps(p as nat)[i as nat]),
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            old(self).phase(p as nat) == Some(Phase::Setup) ==> final(self).vps(p as nat) == old(
                self,
            ).vps(p as nat),
            ({
                let (before, after) = (old(self).vps(p as nat), final(self).vps(p as nat));
                let vp = after[i as nat];
                &&& after == before.insert(i as nat, vp)
                &&& vp == (Vp {
                    regs: vp.regs,
                    activity: vp.activity,
                    events: vp.events,
                    ..before[i as nat]
                })
                &&& stage_b(vp)
                &&& (vp.activity is Shutdown) == (before[i as nat].activity is Shutdown)
                &&& before[i as nat].activity is Shutdown ==> vp.regs.remove_keys(vlapic_names())
                    == before[i as nat].regs.remove_keys(vlapic_names())
                &&& before[i as nat].activity is Shutdown ==> forall|e: Event| #[trigger]
                    before[i as nat].events.contains(e) && !is_sipi(e) ==> vp.events.contains(e)
                &&& forall|e: Event| #[trigger] vp.events.contains(e) ==> from_child(e, p as nat)
                &&& forall|n: nat|
                    #![trigger Self::known(n)]
                    Self::known(n) && n != TSC && !apic_held(n) ==> (if vp.regs.contains_key(n) {
                        vp.regs[n]
                    } else {
                        Self::reset_value(n)
                    }) == (if before[i as nat].regs.contains_key(n) {
                        before[i as nat].regs[n]
                    } else {
                        Self::reset_value(n)
                    })
                &&& forall|n: nat| #[trigger] apic_held(n) ==> r.value(n) == apic_read(vp, n)
            }),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            final(self).held() == old(self).held(),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
    ;

    /// SetVpRegisters' `entries`, by name and value, on stage B VP `i` of child `p`, which is
    /// still: those that name a register that the VP's APIC side holds (`spec::apic_held`), in
    /// their order, each against the VP as the earlier ones left it, all or none, as hv-spec's
    /// stage B fold takes them (`spec::apic_fold`); the others are the record's, which `set`
    /// writes. It returns whether the side took them, and the VP's view as the write found it. In
    /// setup, the VP's record holds the side, which only these calls reach, so the write takes
    /// effect at the call, on the view as it is. Once the child is finalized, it takes effect in
    /// one hold of the side's lock, on the view as `get_apic` would refresh it from the side that
    /// the hold found, which keeps a shut-down VP's registers but its vLAPIC's, and its pending
    /// events but a latched SIPI that an INIT drops. If the side took them, the VP is then as
    /// hv-spec's SetVpState of the fold's writes leaves it (`spec::apic_written`): a write of the
    /// internal activity state also revives a shut-down VP, and drops its latched INIT and SIPI.
    fn set_apic(&mut self, p: u16, i: u32, entries: &[(u32, u128)]) -> (r: (bool, Ghost<Vp>))
        requires
            old(self).wf(),
            old(self).vps(p as nat).contains_key(i as nat),
            old(self).phase(p as nat) == Some(Phase::Setup) || old(self).held() == Some(
                VpRef { partition: p as nat, index: i as nat },
            ),
            stage_b(old(self).vps(p as nat)[i as nat]),
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            ({
                let (before, after) = (old(self).vps(p as nat), final(self).vps(p as nat));
                let (v, found, n) = (before[i as nat], r.1@, entries@.len());
                &&& old(self).phase(p as nat) == Some(Phase::Setup) ==> found == v
                &&& found == (Vp {
                    regs: found.regs,
                    activity: found.activity,
                    events: found.events,
                    ..v
                })
                &&& stage_b(found)
                &&& (found.activity is Shutdown) == (v.activity is Shutdown)
                &&& v.activity is Shutdown ==> found.regs.remove_keys(vlapic_names())
                    == v.regs.remove_keys(vlapic_names())
                &&& v.activity is Shutdown ==> forall|e: Event| #[trigger]
                    v.events.contains(e) && !is_sipi(e) ==> found.events.contains(e)
                &&& forall|e: Event| #[trigger] found.events.contains(e) ==> from_child(e, p as nat)
                &&& forall|n: nat|
                    #![trigger Self::known(n)]
                    Self::known(n) && n != TSC && !apic_held(n) ==> (if found.regs.contains_key(n) {
                        found.regs[n]
                    } else {
                        Self::reset_value(n)
                    }) == (if v.regs.contains_key(n) {
                        v.regs[n]
                    } else {
                        Self::reset_value(n)
                    })
                &&& r.0 == (apic_fold(found, entries@, n) is Some)
                &&& after == before.insert(
                    i as nat,
                    if r.0 {
                        let (w, act) = apic_fold(found, entries@, n)->Some_0;
                        apic_written(found, w, act)
                    } else {
                        found
                    },
                )
            }),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            final(self).held() == old(self).held(),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
    ;

    /// GetVpState's `APIC` state of stage B VP `i` of child `p` (hv-spec's
    /// `abi::apic::state::state_of`), at the value of the host's TSC that the port reads for it. In
    /// setup the port reads the side in the claimed record; the view already holds its registers
    /// and pending events and stays unchanged. For a held VP the read refreshes the view from the
    /// slot's side in one lock hold, as `get_apic` does. A shut-down VP stays shut down and keeps
    /// every register but its vLAPIC's, and its pending events but a latched SIPI that an INIT
    /// drops.
    fn get_apic_state(&mut self, p: u16, i: u32) -> (r: [u32; APIC_STATE_DWORDS])
        requires
            old(self).wf(),
            old(self).vps(p as nat).contains_key(i as nat),
            old(self).phase(p as nat) == Some(Phase::Setup) || old(self).held() == Some(
                VpRef { partition: p as nat, index: i as nat },
            ),
            stage_b(old(self).vps(p as nat)[i as nat]),
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            old(self).phase(p as nat) == Some(Phase::Setup) ==> final(self).vps(p as nat) == old(
                self,
            ).vps(p as nat),
            ({
                let (before, after) = (old(self).vps(p as nat), final(self).vps(p as nat));
                let vp = after[i as nat];
                &&& after == before.insert(i as nat, vp)
                &&& vp == (Vp {
                    regs: vp.regs,
                    activity: vp.activity,
                    events: vp.events,
                    ..before[i as nat]
                })
                &&& stage_b(vp)
                &&& (vp.activity is Shutdown) == (before[i as nat].activity is Shutdown)
                &&& before[i as nat].activity is Shutdown ==> vp.regs.remove_keys(vlapic_names())
                    == before[i as nat].regs.remove_keys(vlapic_names())
                &&& before[i as nat].activity is Shutdown ==> forall|e: Event| #[trigger]
                    before[i as nat].events.contains(e) && !is_sipi(e) ==> vp.events.contains(e)
                &&& forall|e: Event| #[trigger] vp.events.contains(e) ==> from_child(e, p as nat)
                &&& forall|n: nat|
                    #![trigger Self::known(n)]
                    Self::known(n) && n != TSC && !apic_held(n) ==> (if vp.regs.contains_key(n) {
                        vp.regs[n]
                    } else {
                        Self::reset_value(n)
                    }) == (if before[i as nat].regs.contains_key(n) {
                        before[i as nat].regs[n]
                    } else {
                        Self::reset_value(n)
                    })
                &&& exists|tsc: u64| r@ == #[trigger] apic_state_of(vp, tsc)
            }),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            final(self).held() == old(self).held(),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
    ;

    /// SetVpState's `APIC` state `s` on stage B VP `i` of child `p`. In setup the port uses the
    /// claimed record's side and returns the original VP view. For a held VP the call acts in one
    /// hold of the side's lock and returns the view as `get_apic` would refresh it from that hold.
    /// In either case it reports whether the VP takes the state (hv-spec's
    /// `abi::apic::state::state_valid`). That view of a shut-down VP keeps every register but its
    /// vLAPIC's, and its pending events but a latched SIPI that an INIT drops, as in `set_apic`.
    /// If the VP takes the state and `take` is set, the VP is as
    /// hv-spec's SetVpState of the state's registers leaves it (`abi::apic::state::state_regs`,
    /// `spec::apic_written`): the IRR's vectors pend as the VMM's, IRR bit 2 is the pending NMI,
    /// and the latched INIT and SIPI are dropped. If `take` is clear, the call only checks the
    /// state, and the VP stays as the hold found it: SetVpState checks the state before the
    /// register page's fields, but it writes nothing until both pass. The last result is the value
    /// of the host's TSC that the port read, by which the timer's count goes on.
    fn set_apic_state(&mut self, p: u16, i: u32, s: &[u32; APIC_STATE_DWORDS], take: bool) -> (r: (
        bool,
        Ghost<Vp>,
        Ghost<u64>,
    ))
        requires
            old(self).wf(),
            old(self).vps(p as nat).contains_key(i as nat),
            old(self).phase(p as nat) == Some(Phase::Setup) || old(self).held() == Some(
                VpRef { partition: p as nat, index: i as nat },
            ),
            stage_b(old(self).vps(p as nat)[i as nat]),
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            old(self).phase(p as nat) == Some(Phase::Setup) ==> r.1@ == old(self).vps(
                p as nat,
            )[i as nat],
            ({
                let (before, after) = (old(self).vps(p as nat), final(self).vps(p as nat));
                let (v, found) = (before[i as nat], r.1@);
                &&& found == (Vp {
                    regs: found.regs,
                    activity: found.activity,
                    events: found.events,
                    ..v
                })
                &&& stage_b(found)
                &&& (found.activity is Shutdown) == (v.activity is Shutdown)
                &&& v.activity is Shutdown ==> found.regs.remove_keys(vlapic_names())
                    == v.regs.remove_keys(vlapic_names())
                &&& v.activity is Shutdown ==> forall|e: Event| #[trigger]
                    v.events.contains(e) && !is_sipi(e) ==> found.events.contains(e)
                &&& forall|e: Event| #[trigger] found.events.contains(e) ==> from_child(e, p as nat)
                &&& forall|n: nat|
                    #![trigger Self::known(n)]
                    Self::known(n) && n != TSC && !apic_held(n) ==> (if found.regs.contains_key(n) {
                        found.regs[n]
                    } else {
                        Self::reset_value(n)
                    }) == (if v.regs.contains_key(n) {
                        v.regs[n]
                    } else {
                        Self::reset_value(n)
                    })
                &&& r.0 == apic_state_valid(found, s@, r.2@)
                &&& after == before.insert(
                    i as nat,
                    if r.0 && take {
                        apic_written(found, apic_state_regs(found, s@, r.2@), found.activity)
                    } else {
                        found
                    },
                )
            }),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            final(self).held() == old(self).held(),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
    ;

    /// The size, in bytes, of VP `i` of child `p`'s XSAVE state (hv-spec's `xsave_size`), which
    /// its CPUID table fixes. It fits a page, as the VP's XSAVE area does.
    fn state_size(&self, p: u16, i: u32) -> (n: u64)
        requires
            self.wf(),
            self.vps(p as nat).contains_key(i as nat),
        ensures
            n as nat == xsave_size(self.vps(p as nat)[i as nat]),
            n <= PAGE_SIZE,
    ;

    /// Copies root page `page`, by page number, which is the root's RAM, into `out`. The root may
    /// write the page at any time, so the copy may hold any bytes, and the call that made it acts
    /// on the copy alone.
    fn read_root(&self, frames: &Frames, page: u64, out: &mut Page)
        requires
            root_page(frames@, page as nat),
    ;

    /// Writes the hypercall page over root page `page`, by page number, which is the root's RAM and
    /// the frame that the child whose address space is `aspace` maps with write access at the guest
    /// page that hypercall MSR value `msr` names (`spec::hypercall_frame`): the code that a child's
    /// guest finds in the page that it enables (hv-abi's `tlfs::hypercall_code`, with the
    /// processor's hypercall instruction, then INT3s). It returns the evidence of the 8-byte stores
    /// that it made there, in order (hv-spec's `pages::hypercall_stores`), which leave the page
    /// holding those bytes, whatever it held before (`pages::proofs::lemma_hypercall_stores`). The
    /// guest may overwrite them later, so the model's state doesn't hold them.
    fn write_hypercall_page(
        &self,
        frames: &Frames,
        page: u64,
        aspace: Ghost<Map<Gfn, Mapping>>,
        msr: Ghost<nat>,
    ) -> (r: Stores)
        requires
            root_page(frames@, page as nat),
            hypercall_frame(aspace@, msr@, page as nat),
        ensures
            r.page() == page,
            r.log() == pages::hypercall_stores(pages::hypercall_instruction(Self::backend())),
    ;

    /// Writes the XSAVE state of VP `i` of child `p`, which is still, with the registers `dirty`,
    /// by name and value, in place of its own, to the start of root page `page`, by page number,
    /// which is the root's RAM: hv-spec's `xsave_state`, which the page holds. It returns the
    /// bytes that it wrote.
    fn write_state(&self, frames: &Frames, p: u16, i: u32, dirty: &[(u32, u128)], page: u64) -> (r:
        Ghost<Seq<u8>>)
        requires
            self.wf(),
            self.vps(p as nat).contains_key(i as nat),
            self.phase(p as nat) == Some(Phase::Setup) || self.held() == Some(
                VpRef { partition: p as nat, index: i as nat },
            ),
            root_page(frames@, page as nat),
        ensures
            ({
                let vp = self.vps(p as nat)[i as nat];
                r@ == xsave_state(vp, vp.regs.union_prefer_right(regs_of(dirty@)))
            }),
    ;

    /// Copies `bytes`, at most a page of them, to the start of root page `page`, by page number,
    /// which is the root's RAM: GetVpState's `APIC` state, which the caller encodes. It returns
    /// the bytes that it wrote.
    fn write_root(&self, frames: &Frames, page: u64, bytes: &[u8]) -> (r: Ghost<Seq<u8>>)
        requires
            root_page(frames@, page as nat),
            bytes@.len() <= PAGE_SIZE,
        ensures
            r@ == bytes@,
    ;

    /// Whether VP `i` of child `p`, which is still, can take XSAVE state `state` as its own: XRSTORS
    /// would take it as an area of the components that the VP's CPUID table enables (hv-spec's
    /// `xsave_regs`).
    fn takes_state(&self, p: u16, i: u32, state: &Page) -> (ok: bool)
        requires
            self.wf(),
            self.vps(p as nat).contains_key(i as nat),
            self.phase(p as nat) == Some(Phase::Setup) || self.held() == Some(
                VpRef { partition: p as nat, index: i as nat },
            ),
        ensures
            ok == xsave_regs(self.vps(p as nat)[i as nat], state@) is Some,
    ;

    /// Whether VP `i` of child `p`, which is still and can take XSAVE state `state`, may hold each
    /// register that the state gives.
    fn state_valid(&self, p: u16, i: u32, state: &Page) -> (ok: bool)
        requires
            self.wf(),
            self.vps(p as nat).contains_key(i as nat),
            self.phase(p as nat) == Some(Phase::Setup) || self.held() == Some(
                VpRef { partition: p as nat, index: i as nat },
            ),
            xsave_regs(self.vps(p as nat)[i as nat], state@) is Some,
        ensures
            ({
                let vp = self.vps(p as nat)[i as nat];
                let regs = xsave_regs(vp, state@)->Some_0;
                ok == forall|n: RegId| #[trigger]
                    regs.contains_key(n) ==> Self::value_valid(vp.cpuid, n, regs[n])
            }),
    ;

    /// The host's TSC, now.
    fn tsc(&self) -> u64;

    /// Translates guest-virtual page `gva_page` as an access with the checks `flags` (TLFS's
    /// validate read, write, and execute, and privilege exempt) by VP `i` of child `p`, which is
    /// still, would in the VP's state, with the register page's dirty fields `dirty` in place of
    /// the VP's own: the walk's result code (hv-abi's `TranslateResult`) and, if it succeeds, the
    /// guest-physical page. The walk reads the VP's guest page tables through `space`, the child's
    /// address space, and changes nothing, not even their accessed and dirty bits. The result is
    /// hv-spec's `translate::vp_gva` through the words that the walk read, each a value that a load
    /// (`gave`) gave at the host address that `space` maps it to (`read_through`), and among them
    /// each word that the walk needed and the child can read (`translate::vp_read_all`).
    fn translate<A: AddressSpace>(
        &self,
        space: &A,
        p: u16,
        i: u32,
        dirty: &[(u32, u128)],
        gva_page: u64,
        flags: u64,
    ) -> (r: (u32, u64))
        requires
            self.wf(),
            space.wf(),
            self.vps(p as nat).contains_key(i as nat),
            self.phase(p as nat) == Some(Phase::Setup) || self.held() == Some(
                VpRef { partition: p as nat, index: i as nat },
            ),
            flags < 16,
        ensures
            exists|memory: Map<nat, nat>| #[trigger]
                translate::vp_gva(
                    space.view(),
                    self.vps(p as nat)[i as nat],
                    gva_page as nat,
                    flags as nat,
                    regs_of(dirty@),
                    memory,
                ) == (r.0 as nat, r.1 as nat) && read_through(
                    space.view(),
                    memory,
                    |a: u64, v: u64| Self::gave(a, v),
                ) && translate::vp_read_all(
                    space.view(),
                    self.vps(p as nat)[i as nat],
                    gva_page as nat,
                    regs_of(dirty@),
                    memory,
                ),
    ;

    /// Sets the TSC offset of child `p`, which its VPs' dispatches load from then on.
    fn set_tsc_offset(&mut self, p: u16, offset: u64)
        requires
            old(self).wf(),
            old(self).phase(p as nat) is Some,
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            final(self).tsc_offset(p as nat) == offset,
            forall|q: nat|
                q != p ==> #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            final(self).held() == old(self).held(),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
    ;

    /// The hypercall page's MSRs of child `p`: its guest OS ID and its hypercall MSR.
    fn page_msrs(&self, p: u16) -> (r: (u64, u64))
        requires
            self.wf(),
            self.phase(p as nat) is Some,
        ensures
            r.0 as nat == self.hypercall_page(p as nat).guest_os_id,
            r.1 as nat == self.hypercall_page(p as nat).msr,
    ;

    /// Sets child `p`'s synthetic MSRs, which its VPs' dispatches read from then on: the hypercall
    /// page's, `page`, the guest OS ID and the hypercall MSR, and the reference TSC MSR,
    /// `reference_tsc`; and its TSC offset to `offset`, if given. It first writes the reference TSC
    /// page over root page `tsc_page`, by page number, if any, which is the root's RAM and the frame
    /// that the child whose address space is `aspace` maps with write access at the guest page that
    /// `reference_tsc` names (`spec::tsc_frame`): the partition's next sequence number, the scale
    /// for a TSC of `tsc_hz` Hz (hv-spec's `time::scale`), the platform's, which the caller passes,
    /// and an offset of 0 (hv-abi's `tlfs::ReferenceTscPage`). It returns the evidence of the
    /// 8-byte stores that it made there, in order (hv-spec's `pages::tsc_stores`): the invalid
    /// sequence number first and the new one, which is valid, last, which leave the page holding
    /// them, whatever it held before (`pages::proofs::lemma_tsc_stores`). Then one write, which the
    /// dispatches see whole, stores the MSRs and the offset. The guest may overwrite the page
    /// later, so the model's state doesn't hold it.
    #[allow(
        clippy::too_many_arguments,
        reason = "the MSRs, the TSC page, its frequency and offset, and the address space that maps the page"
    )]
    fn set_page_msrs(
        &mut self,
        frames: &Frames,
        p: u16,
        page: (u64, u64),
        reference_tsc: u64,
        tsc_page: Option<u64>,
        offset: Option<u64>,
        tsc_hz: u64,
        aspace: Ghost<Map<Gfn, Mapping>>,
    ) -> (r: Option<Stores>)
        requires
            old(self).wf(),
            old(self).phase(p as nat) is Some,
            tsc_page matches Some(f) ==> root_page(frames@, f as nat),
            tsc_frame(aspace@, reference_tsc as nat, tsc_page),
        ensures
            tsc_page is None <==> r is None,
            r matches Some(s) ==> tsc_page == Some(s.page()) && tsc_stored(s, tsc_hz as nat),
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            final(self).hypercall_page(p as nat) == (HypercallPage {
                guest_os_id: page.0 as nat,
                msr: page.1 as nat,
                reference_tsc: reference_tsc as nat,
            }),
            forall|q: nat|
                q != p ==> #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            offset is None ==> forall|q: nat| #[trigger]
                final(self).tsc_offset(q) == old(self).tsc_offset(q),
            offset matches Some(o) ==> final(self).tsc_offset(p as nat) == o,
            forall|q: nat|
                q != p ==> #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            final(self).held() == old(self).held(),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
    ;

    /// The reference TSC MSR of child `p` (TLFS: `HV_X64_MSR_REFERENCE_TSC`).
    fn tsc_page_msr(&self, p: u16) -> (r: u64)
        requires
            self.wf(),
            self.phase(p as nat) is Some,
        ensures
            r as nat == self.hypercall_page(p as nat).reference_tsc,
    ;

    /// Whether hv keeps the hypercall page of child `p` (hv-spec's `exit::keeps_page`): its MSR
    /// policy holds the page's MSRs.
    fn keeps_page(&self, p: u16) -> (r: bool)
        requires
            self.wf(),
            self.phase(p as nat) is Some,
        ensures
            r == keeps_page_of(self.msrs(p as nat)),
    ;

    /// Whether hv keeps the reference TSC page of child `p` (hv-spec's
    /// `exit::time::keeps_tsc_page`): its MSR policy holds reference time's MSRs.
    fn keeps_tsc_page(&self, p: u16) -> (r: bool)
        requires
            self.wf(),
            self.phase(p as nat) is Some,
        ensures
            r == keeps_tsc_page_of(self.msrs(p as nat)),
    ;

    /// Whether register `name` of VP `i` of child `p`, one of v0's, of the hypercall page's, or of
    /// the held events', or the PIC origin, may hold `value`.
    fn check(&self, p: u16, i: u32, name: u32, value: u128) -> (ok: bool)
        requires
            self.wf(),
            self.vps(p as nat).contains_key(i as nat),
            Self::known(name as nat) || page_registers().contains(name as nat) || name
                == PENDING_INTERRUPTION_ORIGIN || held::names().contains(name as nat),
        ensures
            ok == Self::value_valid(self.vps(p as nat)[i as nat].cpuid, name as nat, value as int),
    ;

    /// Sets register `name`, which isn't the TSC, of VP `i` of child `p`, which is still, to
    /// `value`, which it may hold. A write of a stage B VP's pending interruption clears its PIC
    /// origin (`spec::set_regs`). A write of a stage B VP's PIC origin, which isn't one of v0's
    /// registers, marks the pending interruption the PIC's only if it's an external interrupt from
    /// vector 16 (`spec::marked`).
    fn set(&mut self, p: u16, i: u32, name: u32, value: u128)
        requires
            old(self).wf(),
            old(self).vps(p as nat).contains_key(i as nat),
            old(self).phase(p as nat) == Some(Phase::Setup) || old(self).held() == Some(
                VpRef { partition: p as nat, index: i as nat },
            ),
            Self::known(name as nat) || name == PENDING_INTERRUPTION_ORIGIN && stage_b(
                old(self).vps(p as nat)[i as nat],
            ),
            name != TSC,
            Self::value_valid(old(self).vps(p as nat)[i as nat].cpuid, name as nat, value as int),
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            ({
                let vp = old(self).vps(p as nat)[i as nat];
                final(self).vps(p as nat) == old(self).vps(p as nat).insert(
                    i as nat,
                    Vp {
                        regs: if Self::known(name as nat) {
                            set_regs(vp, name as nat, value as int)
                        } else {
                            vp.regs.insert(name as nat, marked(vp.regs, value as int))
                        },
                        ..vp
                    },
                )
            }),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            final(self).held() == old(self).held(),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
    ;

    /// The held events' registers of stage A VP `i` of child `p`, which is still, as for `get`
    /// (hv-spec's `abi::held`): the VP's pending events with vectors 0 to 127, and those with
    /// vectors 128 to 255.
    fn held_events(&self, p: u16, i: u32) -> (r: (u128, u128))
        requires
            self.wf(),
            self.vps(p as nat).contains_key(i as nat),
            self.phase(p as nat) == Some(Phase::Setup) || self.held() == Some(
                VpRef { partition: p as nat, index: i as nat },
            ),
            !stage_b(self.vps(p as nat)[i as nat]),
        ensures
            r.0 == held::bits(self.vps(p as nat)[i as nat].events, 0, 128),
            r.1 == held::bits(self.vps(p as nat)[i as nat].events, 128, 128),
    ;

    /// Writes the held events' registers of stage A VP `i` of child `p`, which is still: each of
    /// `low` and `high`, if it has a value, replaces the VP's pending events with its vectors
    /// (hv-spec's `abi::held::write`).
    fn set_held_events(&mut self, p: u16, i: u32, low: Option<u128>, high: Option<u128>)
        requires
            old(self).wf(),
            old(self).vps(p as nat).contains_key(i as nat),
            old(self).phase(p as nat) == Some(Phase::Setup) || old(self).held() == Some(
                VpRef { partition: p as nat, index: i as nat },
            ),
            !stage_b(old(self).vps(p as nat)[i as nat]),
            forall|n: nat| #[trigger]
                held_regs(low, high).contains_key(n) ==> held::valid(n, held_regs(low, high)[n]),
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            ({
                let vp = old(self).vps(p as nat)[i as nat];
                final(self).vps(p as nat) == old(self).vps(p as nat).insert(
                    i as nat,
                    Vp { events: held::write(vp.events, held_regs(low, high)), ..vp },
                )
            }),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            final(self).held() == old(self).held(),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
    ;

    /// Makes a still stage A VP active. Stage B writes the internal activity state through
    /// `set_apic`, which also drops any latched INIT or SIPI.
    fn activate(&mut self, p: u16, i: u32)
        requires
            old(self).wf(),
            old(self).vps(p as nat).contains_key(i as nat),
            !stage_b(old(self).vps(p as nat)[i as nat]),
            old(self).phase(p as nat) == Some(Phase::Setup) || old(self).held() == Some(
                VpRef { partition: p as nat, index: i as nat },
            ),
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            ({
                let vp = old(self).vps(p as nat)[i as nat];
                final(self).vps(p as nat) == old(self).vps(p as nat).insert(
                    i as nat,
                    Vp { activity: Activity::Active, ..vp },
                )
            }),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            final(self).held() == old(self).held(),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
    ;

    /// Sets the XSAVE state of VP `i` of child `p`, which is still, to `state`, which it can take,
    /// with registers that it may hold: those that hv-spec's `xsave_regs` gives.
    fn set_state(&mut self, p: u16, i: u32, state: &Page)
        requires
            old(self).wf(),
            old(self).vps(p as nat).contains_key(i as nat),
            old(self).phase(p as nat) == Some(Phase::Setup) || old(self).held() == Some(
                VpRef { partition: p as nat, index: i as nat },
            ),
            xsave_regs(old(self).vps(p as nat)[i as nat], state@) is Some,
            ({
                let vp = old(self).vps(p as nat)[i as nat];
                let regs = xsave_regs(vp, state@)->Some_0;
                forall|n: RegId| #[trigger]
                    regs.contains_key(n) ==> Self::value_valid(vp.cpuid, n, regs[n])
            }),
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            ({
                let vp = old(self).vps(p as nat)[i as nat];
                let regs = xsave_regs(vp, state@)->Some_0;
                final(self).vps(p as nat) == old(self).vps(p as nat).insert(
                    i as nat,
                    Vp { regs: vp.regs.union_prefer_right(regs), ..vp },
                )
            }),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            final(self).held() == old(self).held(),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
    ;

    /// Asserts `vector` for one VP. Setup and stage A use the incoming view. For finalized
    /// stage B the receiver and receipt come from the same APIC hold, even for a fixed drop, and
    /// the receiver differs from the record only in its vLAPIC registers and pending events. `me`
    /// is the calling CPU's directory index, as for `hold`: a runner observed on another CPU is
    /// kicked, but not one observed on `me`.
    fn assert(&mut self, p: u16, i: u32, vector: u32, me: u32) -> (r: Ghost<(Vp, Receipt)>)
        requires
            old(self).wf(),
            old(self).vps(p as nat).contains_key(i as nat),
            vector == 2 || 16 <= vector <= 255,
            stage_b(old(self).vps(p as nat)[i as nat]) && old(self).phase(p as nat) == Some(
                Phase::Finalized,
            ) ==> old(self).held() is None,
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            ({
                let prior = old(self).vps(p as nat)[i as nat];
                let (vp, receipt) = r@;
                let v = VpRef { partition: p as nat, index: i as nat };
                let e = Event { source: IrqSource::Vmm, vector: vector as nat };
                let after = hv_spec::env::received(vp, v, e, receipt);
                &&& if stage_b(prior) && old(self).phase(p as nat) == Some(Phase::Finalized) {
                    &&& vp == Vp { regs: vp.regs, events: vp.events, ..prior }
                    &&& vp.regs.remove_keys(vlapic_names()) == prior.regs.remove_keys(
                        vlapic_names(),
                    )
                    &&& forall|f: Event| #[trigger]
                        vp.events.contains(f) ==> from_child(f, p as nat)
                    &&& prior.activity is Shutdown ==> hv_spec::env::shut_run(true, prior, vp)
                } else {
                    vp == prior
                }
                &&& stage_b(vp) == stage_b(prior)
                &&& if stage_b(vp) && vector != 2 {
                    hv_spec::env::fixed_receipt(vp, vector as u8, false, receipt)
                } else {
                    receipt is Pend
                }
                &&& final(self).vps(p as nat) == old(self).vps(p as nat).insert(i as nat, after)
                &&& stage_b(after) == stage_b(vp)
            }),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            final(self).held() == old(self).held(),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
    ;

    /// Whether hv can handle every MSR from `first` to `last`.
    fn handles(&self, first: u32, last: u32) -> (r: bool)
        requires
            first <= last,
        ensures
            r == forall|m: nat| first <= m <= last ==> #[trigger] Self::handleable().contains(m),
    ;

    /// Sets the MSR policy of child `p`, which is in setup, to the MSRs of `ranges`, each from its
    /// first MSR to its last, which hv can handle. Its VPs don't run before it's finalized.
    fn set_msr_policy(&mut self, p: u16, ranges: &[(u32, u32)])
        requires
            old(self).wf(),
            old(self).phase(p as nat) == Some(Phase::Setup),
            forall|k: int| 0 <= k < ranges@.len() ==> #[trigger] ranges@[k].0 <= ranges@[k].1,
            msr_set(ranges@) <= Self::handleable(),
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            final(self).msrs(p as nat) == Some(msr_set(ranges@)),
            forall|q: nat| q != p ==> #[trigger] final(self).msrs(q) == old(self).msrs(q),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            final(self).held() == old(self).held(),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
    ;

    /// Publishes the hypercall policy of child `p`, which is in setup, to its VPs' dispatches: the
    /// fast paths whose calls hv serves, by bit, as discovery reports them. The table keeps the
    /// policy, which the view doesn't hold, and a new child's starts empty (`open`). Its VPs don't
    /// run before it's finalized.
    fn set_hypercall_policy(&self, p: u16, calls: u64)
        requires
            self.wf(),
            self.phase(p as nat) == Some(Phase::Setup),
    ;

    /// Whether hv accepts CPUID entry `entry` in a child VP's CPUID table, whatever the child's
    /// stage (`cpuid_allowed`).
    fn allowed(&self, entry: CpuidEntry) -> (r: bool)
        ensures
            r == Self::cpuid_allowed(entry@.0, entry@.1),
    ;

    /// What hv can virtualize for CPUID leaf `leaf` and subleaf `subleaf`: EAX, EBX, ECX, and EDX.
    fn supported_cpuid(&self, leaf: u32, subleaf: u32) -> (r: [u32; 4])
        ensures
            Self::supported((leaf as nat, subleaf as nat)) == (
                r[0] as nat,
                r[1] as nat,
                r[2] as nat,
                r[3] as nat,
            ),
    ;

    /// Whether VP `i` of child `p`, which is in setup, keeps its PKRU once `entries` are merged into
    /// its CPUID table (hv-spec's `pkru_saved`): the table then reports protection keys only with
    /// XSAVE's PKRU component, which hv's world switch saves.
    fn keeps_pkru(&self, p: u16, i: u32, entries: &[CpuidEntry]) -> (r: bool)
        requires
            self.wf(),
            self.phase(p as nat) == Some(Phase::Setup),
            self.vps(p as nat).contains_key(i as nat),
        ensures
            r == pkru_saved(
                self.vps(p as nat)[i as nat].cpuid.union_prefer_right(cpuid_of(entries@)),
            ),
    ;

    /// Merges `entries`, whose keys are distinct and which hv allows (`cpuid_allowed`), into the
    /// CPUID table of VP `i` of child `p`, which is in setup, and resets the registers whose layout
    /// the change sets (hv-spec's `cpuid_reset_regs`), such as the XSAVE components that the table
    /// enables. The merged table keeps the VP's PKRU (`keeps_pkru`). The table is in pool frames,
    /// which a growing table takes from the free pool; when it finds none, nothing changes, and
    /// the frames are as they were.
    fn set_cpuid(&mut self, frames: &mut Frames, p: u16, i: u32, entries: &[CpuidEntry]) -> (r:
        Result<(), NoMemory>)
        requires
            old(self).wf(),
            old(frames).wf(),
            0 < p < PARTITIONS,
            old(self).phase(p as nat) == Some(Phase::Setup),
            old(self).vps(p as nat).contains_key(i as nat),
            old(self).metadata(p as nat) <= pool_of(old(frames)@, p as nat),
            forall|k: CpuidKey| #[trigger]
                cpuid_of(entries@).contains_key(k) ==> cpuid_allowed(k, cpuid_of(entries@)[k]),
            pkru_saved(
                old(self).vps(p as nat)[i as nat].cpuid.union_prefer_right(cpuid_of(entries@)),
            ),
        ensures
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).wf(),
            final(frames).wf(),
            final(frames).capacity() == old(frames).capacity(),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| q != p ==> #[trigger] final(self).metadata(q) == old(self).metadata(q),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            final(self).held() == old(self).held(),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
            match r {
                Ok(()) => {
                    let vp = old(self).vps(p as nat)[i as nat];
                    let cpuid = vp.cpuid.union_prefer_right(cpuid_of(entries@));
                    let regs = vp.regs.remove_keys(cpuid_reset_regs(vp.cpuid, cpuid));
                    &&& final(self).vps(p as nat) == old(self).vps(p as nat).insert(
                        i as nat,
                        Vp { cpuid, regs, ..vp },
                    )
                    &&& old(self).metadata(p as nat) <= final(self).metadata(p as nat)
                    &&& retabled(
                        old(frames)@,
                        final(frames)@,
                        p as nat,
                        old(self).metadata(p as nat),
                        final(self).metadata(p as nat),
                    )
                },
                Err(_) => {
                    &&& final(self).vps(p as nat) == old(self).vps(p as nat)
                    &&& final(self).metadata(p as nat) == old(self).metadata(p as nat)
                    &&& final(frames)@ == old(frames)@
                },
            },
    ;
}

} // verus!
