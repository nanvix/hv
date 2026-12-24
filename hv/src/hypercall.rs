// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's hypercalls (docs/architecture/hypercall-interface.md). The root's run loop hands each
//! of the root's VMCALLs to hv-hypercall's verified dispatcher, with the components that carry the
//! calls out:
//! - the partition table, which carries out the partition, memory, and VP calls behind v0's one
//!   lock. A call holds the lock for its whole execution, its shootdowns and drains included. The
//!   dispatcher takes it when it first reaches the table, so the VMCALLs that it answers from the
//!   registers alone take none: the ones that its checks refuse, and DispatchVp, which the world
//!   switch runs;
//! - the root's memory, which hv reaches through its direct map: hv copies the input page in, and
//!   the output out, only while the table says that the root reaches the frame;
//! - hv's log ring, for LogRead, and for Stats the counters of the table, of the log, and of the
//!   exits, and the frame table's census. After either, hv logs the DMA faults that the IOMMUs
//!   recorded, up to [`FAULTS_PER_CALL`] a call, so the root's log readers see them.
//!
//! The bootstrap processor starts the table once the APs are online and before the root runs
//! (`start`): it starts the EPT invalidation protocol for the table's partition identifiers, and
//! the VP directory that DispatchVp reads without the table's lock. Each backend has a table for
//! each IOMMU vendor's root domain (`Tables`), and boot starts the one over the platform's IOMMUs.

use core::cell::OnceCell;
use core::ptr;
use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};

use hv_abi::boot::PARTITION_BYTES;
use hv_abi::diag::{ExitStats, FrameStats, HvStats, PartitionStats, VpStats};
use hv_abi::hypercall::{CallCode, Control, PAGE_SIZE, Status};
use hv_abi::memory::Access;
use hv_console::ring::LogRing;
use hv_hypercall::handler::{
    DiagCalls, MemoryCalls, Model, PartitionCalls, RootPages, VpCallResult, VpCalls,
};
use hv_hypercall::page::Page;
use hv_hypercall::rep::Clock;
use hv_hypercall::vmcall::{self, Return, VmcallRegs};
use hv_intrinsics::cpu::{self, read_tsc};
use hv_mm::frames::{Census, Frames};
use hv_partition::partition::Partitions;
use hv_shootdown::partition::Kick;
use hv_smp::lock::{Guard, TicketLock, Unconstrained};
use hv_spec::state::State;
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::flush::CheckSlot;
use hv_virt::guest::{Reg, Segment};
use hv_vp::root as exits;
use hv_vp::vps::Children;
use vstd::prelude::{Ghost, Tracked};

use crate::backend::{Backend, RootBackend, Svm, Vmx};
use crate::log::{error, info};
use crate::percpu::{MAX_CPUS, PerCpu};
use crate::ports::iommu::{AmdViDomain, VendorDomain, VtdDomain};
use crate::ports::space::Space;
use crate::root::{Hiding, RootSpace};
use crate::shootdown::{self, Generations};
use crate::{log, memory, percpu, smp, stats, stop, tsc, world};

/// How long one execution of a rep call may run before it continues, in microseconds: about
/// 50 µs after the exit (docs/PLAN.md §4.8).
const REP_BOUND: u64 = 50;

/// The same bound under another hypervisor, in microseconds. Each VM exit costs there many times
/// what it costs on bare metal, and so may each rep that writes the root's EPT or hv's IOMMU
/// tables, so 50 µs would leave little more than one rep to each execution: the continuations'
/// exits would cost more than the reps, and a deposit's root invalidation round, which each
/// execution ends with, would come for each frame instead of for each call.
const NESTED_REP_BOUND: u64 = 1000;

/// CPUID.01H:ECX\[31\]: another hypervisor runs hv.
const HYPERVISOR: u32 = 1 << 31;

/// The TSC ticks that one execution of a rep call may run for, which `start` sets once, before the
/// root runs. A deadline of 0 ticks would still let each execution complete a rep.
static REP_TICKS: AtomicU64 = AtomicU64::new(0);

/// Whether another hypervisor runs hv, which `start` reads once, before the root runs: CPUID may
/// exit to that hypervisor.
static NESTED: AtomicBool = AtomicBool::new(false);

/// Directory CPUs to kick at the end of the current table hold. Only the table lock holder adds
/// bits and takes the mask, so one call cannot take another's kicks.
static TSC_REARMS: AtomicU64 = AtomicU64::new(0);
const _: () = assert!(MAX_CPUS <= u64::BITS as usize);

/// Records the VP port's target mask under the table lock. All of hv's CPUs fit in one word.
pub(crate) fn defer_tsc_rearms(words: &[u64]) {
    let &[mask] = words else {
        stop::fatal(|| error!("world: a timer rearm mask does not fit hv's CPUs"));
    };
    if mask == 0 {
        return;
    }
    if (u64::BITS - mask.leading_zeros()) as usize > percpu::cpus().len() {
        stop::fatal(|| error!("world: a timer rearm names an unlisted CPU"));
    }
    TSC_REARMS.fetch_or(mask, Ordering::Relaxed);
}

/// The most DMA faults that hv logs after one LogRead or Stats call: a device that keeps faulting
/// refills the IOMMUs' fault records as hv clears them, so the call's work stays bounded, and the
/// rest wait for the next call.
const FAULTS_PER_CALL: usize = 64;

/// Whether the platform runs stage B partitions, whose VPs' local APICs hv keeps (docs/abi.md,
/// "Stage B: hv's APIC for children"), as it does under both backends. `start` passes it to the
/// partition table, which takes CreatePartition's stage B flag only then, and discovery's features
/// leaf reports it (`root::policy`), so that the two agree, as hv-spec's `Platform::apic` has them.
pub(crate) const STAGE_B: bool = true;

/// The partition table under backend `K` over hv's ports: the children's spaces and the root's
/// identity tables, both in `K`'s format (`RootBackend::Nested`: EPTs under VMX, NPTs under SVM),
/// the invalidation protocol's generations, the root's identity domain `D`, over VT-d's units or
/// AMD-Vi's IOMMUs, and the VP directory, with `K`'s control blocks.
pub type PartitionTable<K, D> = Partitions<
    Space<<K as RootBackend>::Nested>,
    Generations,
    RootSpace<<K as RootBackend>::Nested>,
    D,
    Children<<K as Backend>::Block, world::Frames<K>>,
>;

/// Backend `K`'s partition tables, each behind v0's one lock for the partition, memory, and VP
/// calls: one over each IOMMU vendor's root domain, of which boot starts the one over the
/// platform's IOMMUs (`start`). The other stays `None` for good.
pub(crate) struct Tables<K: RootBackend> {
    pub(crate) vtd: TicketLock<Option<PartitionTable<K, VtdDomain>>, Unconstrained>,
    pub(crate) amdvi: TicketLock<Option<PartitionTable<K, AmdViDomain>>, Unconstrained>,
}

impl<K: RootBackend> Tables<K> {
    const fn new() -> Self {
        Tables {
            vtd: TicketLock::new(None),
            amdvi: TicketLock::new(None),
        }
    }
}

/// VMX's partition tables (`Vmx::partitions`), once the bootstrap processor has started one.
pub(crate) static VMX_PARTITIONS: Tables<Vmx> = Tables::new();

/// SVM's partition tables (`Svm::partitions`), as VMX's are.
pub(crate) static SVM_PARTITIONS: Tables<Svm> = Tables::new();

/// The address of the partition table that `start` started, or 0 before: the other tables stay
/// `None` for good, which `table` checks in debug builds.
static STARTED: AtomicUsize = AtomicUsize::new(0);

/// Whether the table that `start` started is over AMD-Vi's root domain, rather than VT-d's: every
/// use of the table after boot picks it by this.
static AMDVI: AtomicBool = AtomicBool::new(false);

/// Whether the partition table that `start` started is over AMD-Vi's IOMMUs (`AMDVI`).
pub(crate) fn amdvi() -> bool {
    AMDVI.load(Ordering::Acquire)
}

/// Backend `K`'s partition table over root domain `D` (`RootBackend::partitions`,
/// `VendorDomain::table`), which every use of a table reaches it through. Debug builds check that
/// it's the one that `start` started, if any, so that a use of another, which stays `None`, stops
/// hv rather than finding no table.
pub(crate) fn table<K: RootBackend, D: VendorDomain>()
-> &'static TicketLock<Option<PartitionTable<K, D>>, Unconstrained> {
    let table = D::table(K::partitions());
    let started = STARTED.load(Ordering::Acquire);
    debug_assert!(
        started == 0 || started == ptr::from_ref(table).addr(),
        "a use of {}'s partition table on a boot that started another",
        K::NAME
    );
    table
}

/// What the dispatcher needs of the partition table besides its calls.
pub trait Table: PartitionCalls + MemoryCalls + VpCalls {
    /// Whether frame `frame` is RAM that the root reaches: its own, or shared with a child.
    fn root_ram(&self, frame: u64) -> bool;

    /// The children, the frames in hv's pool, and those of them that hold no metadata.
    fn counts(&self) -> (u64, u64, u64);

    /// The frame table's census: how many of its frames each owner holds.
    fn census(&self) -> Census;

    /// The counters of child `partition`.
    fn partition_stats(&self, pre: Ghost<State>, partition: u64) -> Result<PartitionStats, Status>;

    /// The counters of VP `vp` of child `partition`.
    fn vp_stats(&self, pre: Ghost<State>, partition: u64, vp: u32) -> Result<VpStats, Status>;

    /// Takes one DMA fault that the IOMMUs recorded, if any, clears its record, and logs it
    /// (`VendorDomain::log`). Returns whether there was one. The table refines every state after
    /// it that it refined before, so it may run anywhere in the hold.
    fn log_fault(&mut self) -> bool;
}

impl<K: RootBackend, D: VendorDomain> Table for PartitionTable<K, D> {
    fn root_ram(&self, frame: u64) -> bool {
        Partitions::root_ram(self, frame)
    }

    fn counts(&self) -> (u64, u64, u64) {
        let counts = Partitions::counts(self);
        (counts.partitions, counts.pool_frames, counts.pool_free)
    }

    fn census(&self) -> Census {
        Partitions::census(self)
    }

    fn partition_stats(&self, pre: Ghost<State>, partition: u64) -> Result<PartitionStats, Status> {
        Partitions::partition_stats(self, pre, partition)
    }

    fn vp_stats(&self, pre: Ghost<State>, partition: u64, vp: u32) -> Result<VpStats, Status> {
        Partitions::vp_stats(self, pre, partition, vp)
    }

    fn log_fault(&mut self) -> bool {
        match Partitions::next_fault(self) {
            Some(fault) => {
                D::log(fault);
                true
            }
            None => false,
        }
    }
}

/// hv's copies of a CPU's input and output pages.
struct Pages {
    input: Page,
    output: Page,
}

/// The pages of each CPU, by CPU index.
static mut PAGES: [Pages; MAX_CPUS] = [const {
    Pages {
        input: [0; PAGE_SIZE],
        output: [0; PAGE_SIZE],
    }
}; MAX_CPUS];

/// Starts backend `K`'s partition table with run time's `frames`, the root's identity tables
/// `tables`, in `K`'s format, and identity domain `iommu`, for `cap` partition identifiers, the
/// root's included, or for the root's alone where children can't run on the platform
/// (`world::start`): the EPT invalidation protocol for them, with only the root's generation live,
/// the VP directory, without partitions, and the table, without children; and sets the root's rep
/// calls' time bound. Returns the identifiers that the table has, which discovery reports as the
/// partition cap. The bootstrap processor calls it once the APs are online and before the root
/// runs, so before any VMCALL. Stops hv if what is left of the boot pool can't hold BootInfo's
/// `cap` of them, or if the table refuses the root's identity tables or identity domain, whose
/// tables must come from hv's own memory, or the PCI functions that hv hides (`hiding`): its frame
/// of all ones must be reserved, and their ECAM pages hv's.
#[cfg_attr(
    feature = "test-shootdown",
    allow(
        dead_code,
        reason = "the shootdown test takes the EPT invalidation protocol, so hv starts no table"
    )
)]
pub fn start<K: RootBackend, D: VendorDomain>(
    frames: Frames,
    tables: RootSpace<K::Nested>,
    iommu: D,
    cap: u32,
    hiding: Hiding,
) -> u32 {
    let needed = u64::from(cap) * PARTITION_BYTES;
    let available = memory::available();
    if needed > available {
        stop::fatal(|| {
            error!(
                "hv refuses to start: a partition table of {cap} partitions needs {} KiB of the \
                 boot pool, which has {} KiB left: lower hv.partitions, or raise hv.reserve_mib",
                needed / 1024,
                available / 1024
            )
        });
    }
    // BootInfo's cap is at most hv-abi's MAX_PARTITIONS, and the directory keeps it or takes 1,
    // which fits.
    let (directory, n) = world::start::<K>(u64::from(cap));
    // A backend that runs no children has no spaces for them in its table: its directory offers
    // none, and hv stops where it would rather than build a child's space in another format.
    if n > 1 && !K::RUNS_CHILDREN {
        stop::fatal(|| {
            error!(
                "hv refuses to start: {}'s VP directory offers children, which {} doesn't run yet",
                K::NAME,
                K::NAME
            )
        });
    }
    let alone = n < u64::from(cap);
    let (cap, ids) = (n as u32, n as u16);
    let Some(generations) = shootdown::start(ids) else {
        stop::fatal(|| error!("the EPT invalidation protocol started before the partition table"));
    };
    // The VP states that children enter in are the ones that the children's CPUs, whose shared
    // entry capabilities `world::start` checked, accept, with the directory's rules for the
    // switched MSRs, by which DispatchVp checks the VPs: the platform's enterable set, which ghost
    // code alone reads.
    let vps = Children::new::<K::Cpu>(directory, ids, Ghost::assume_new());
    let Some(table) = Partitions::new(
        frames,
        cap as usize,
        generations,
        tables,
        iommu,
        vps,
        hiding.ones,
        hiding.ecam,
        hiding.hidden,
        crate::tsc::hz(),
        // The platform's stage, which discovery's features leaf reports from the same constant.
        STAGE_B,
    ) else {
        stop::fatal(|| {
            error!(
                "hv refuses to start: the root's identity tables or identity domain take tables \
                 from frames outside hv's own memory, or a hidden PCI function's ECAM page or the \
                 frame of all ones isn't what the frame table says"
            )
        });
    };
    bound_reps();
    let table_lock = D::table(K::partitions());
    if STARTED
        .compare_exchange(
            0,
            ptr::from_ref(table_lock).addr(),
            Ordering::AcqRel,
            Ordering::Acquire,
        )
        .is_err()
    {
        stop::fatal(|| error!("the partition table starts twice"));
    }
    AMDVI.store(D::AMDVI, Ordering::Release);
    let mut guard = table_lock.lock();
    *guard.get_mut() = Some(table);
    guard.unlock();
    if alone {
        info!("partition table: the root's identifier alone, since children can't run here");
    } else {
        info!("partition table: {cap} partition identifiers, the root's included");
    }
    cap
}

/// Whether another hypervisor runs hv ([`NESTED`]).
pub fn nested() -> bool {
    NESTED.load(Ordering::Relaxed)
}

/// Sets the time bound of one execution of a rep call: [`NESTED_REP_BOUND`] under another
/// hypervisor, else [`REP_BOUND`]. It keeps whether there's one in [`NESTED`].
#[cfg_attr(
    feature = "test-shootdown",
    allow(
        dead_code,
        reason = "only `start` sets the bound, and the shootdown test starts no table"
    )
)]
fn bound_reps() {
    let nested = cpu::cpuid(1, 0).ecx & HYPERVISOR != 0;
    NESTED.store(nested, Ordering::Relaxed);
    let microseconds = if nested { NESTED_REP_BOUND } else { REP_BOUND };
    REP_TICKS.store(tsc::hz() / 1_000_000 * microseconds, Ordering::Relaxed);
}

/// Runs the VMCALL that the root vCPU of `cpu`, whose control block is `block` and whose processor
/// is `processor` under backend `K`, just exited with, of `len` bytes, with the partition table
/// that `start` started, over the platform's IOMMUs (`amdvi`). Returns the exception to raise in
/// the root instead, if any: #UD, for a VMCALL from the root's user mode. A DispatchVp's entries
/// take `checks`, the CPU's slot for its checks.
pub fn vmcall<K: RootBackend>(
    cpu: &'static PerCpu,
    processor: &mut K::Cpu,
    block: &mut K::Block,
    len: u8,
    checks: &mut Tracked<CheckSlot>,
) -> Option<Injection> {
    if amdvi() {
        call::<K, _>(
            table::<K, AmdViDomain>(),
            cpu,
            processor,
            block,
            len,
            checks,
        )
    } else {
        call::<K, _>(table::<K, VtdDomain>(), cpu, processor, block, len, checks)
    }
}

/// `vmcall`, with the partition table behind `table`.
fn call<K: RootBackend, T: Table>(
    table: &'static TicketLock<Option<T>, Unconstrained>,
    cpu: &'static PerCpu,
    processor: &mut K::Cpu,
    block: &mut K::Block,
    len: u8,
    checks: &mut Tracked<CheckSlot>,
) -> Option<Injection> {
    let mut deadline = Deadline(read_tsc().saturating_add(REP_TICKS.load(Ordering::Relaxed)));
    let regs = VmcallRegs {
        rcx: block.reg(Reg::Gpr(1)),
        rdx: block.reg(Reg::Gpr(2)),
        r8: block.reg(Reg::Gpr(8)),
        ss_attributes: block.reg(Reg::Attributes(Segment::Ss)) as u16,
    };
    let pages = &raw mut PAGES;
    // SAFETY: only this CPU's run loop uses its pages, one VMCALL at a time.
    let pages = unsafe { &mut (*pages)[cpu.index as usize] };
    let mut components = Components {
        table,
        guard: OnceCell::new(),
    };
    let diagnostics = reads_diagnostics(Control(regs.rcx).code());
    let (ret, _, _) = vmcall::handle(
        &mut components,
        &mut deadline,
        Ghost::assume_new(),
        cpu.index,
        regs,
        &mut pages.input,
        &mut pages.output,
    );
    if diagnostics && matches!(ret, Return::Complete { .. }) {
        components.log_faults();
    }
    components.release();
    match ret {
        Return::Ud => return Some(exits::raise_ud(block)),
        Return::Complete { rax, fast_out } => complete(block, len, rax, fast_out),
        Return::Continue { rcx } => block.set_reg(Reg::Gpr(1), rcx),
        Return::DispatchVp { partition, vp } => {
            let (rax, fast_out) =
                world::dispatch_vp::<K>(cpu, processor, block, partition, vp, checks);
            complete(block, len, rax, fast_out);
        }
    }
    None
}

/// Completes the root's VMCALL of `len` bytes in `block`: RAX gets `rax`, RDX and R8 a fast call's
/// outputs, and RIP moves past the VMCALL.
fn complete<B: ControlBlock>(block: &mut B, len: u8, rax: u64, fast_out: Option<(u64, u64)>) {
    block.set_reg(Reg::Gpr(0), rax);
    if let Some((rdx, r8)) = fast_out {
        block.set_reg(Reg::Gpr(2), rdx);
        block.set_reg(Reg::Gpr(8), r8);
    }
    exits::complete(block, len);
}

/// Whether the VMCALL of call code `code` reads hv's log or counters (LogRead, Stats), after which
/// hv logs the DMA faults that the IOMMUs recorded.
fn reads_diagnostics(code: CallCode) -> bool {
    code == CallCode::LOG_READ || code == CallCode::STATS
}

/// The time bound of one execution of a rep call: a TSC deadline.
struct Deadline(u64);

impl Clock for Deadline {
    fn expired(&mut self) -> bool {
        read_tsc() >= self.0
    }
}

/// The components of one VMCALL: the partition table, which they lock when the dispatcher first
/// reaches it and hold until the VMCALL ends, the root's memory, and hv's log.
struct Components<T: 'static> {
    table: &'static TicketLock<Option<T>, Unconstrained>,
    guard: OnceCell<Guard<'static, Option<T>, Unconstrained>>,
}

impl<T: Table> Components<T> {
    fn table(&self) -> &T {
        match self.guard.get_or_init(|| self.table.lock()).get() {
            Some(table) => table,
            None => unstarted(),
        }
    }

    fn table_mut(&mut self) -> &mut T {
        self.guard.get_or_init(|| self.table.lock());
        match self
            .guard
            .get_mut()
            .and_then(|guard| guard.get_mut().as_mut())
        {
            Some(table) => table,
            None => unstarted(),
        }
    }

    /// Ends the VMCALL: drains the rearm mask under the table lock and kicks after unlocking.
    fn release(self) {
        if let Some(guard) = self.guard.into_inner() {
            let mut rearm = TSC_REARMS.load(Ordering::Relaxed);
            if rearm != 0 {
                TSC_REARMS.store(0, Ordering::Relaxed);
            }
            guard.unlock();
            while rearm != 0 {
                let cpu = rearm.trailing_zeros() as usize;
                rearm &= rearm - 1;
                smp::VpKicks.kick(cpu);
            }
        }
    }

    /// Logs up to [`FAULTS_PER_CALL`] of the DMA faults that the IOMMUs recorded, under the table's
    /// hold, which it takes if the call didn't.
    fn log_faults(&mut self) {
        let table = self.table_mut();
        for _ in 0..FAULTS_PER_CALL {
            if !table.log_fault() {
                break;
            }
        }
    }
}

/// Stops hv after a VMCALL that came before the partition table started, which the root can't
/// make: it starts after the table.
fn unstarted() -> ! {
    stop::fatal(|| error!("a VMCALL before the partition table started"))
}

impl<T: Table> Model for Components<T> {}

impl<T: Table> PartitionCalls for Components<T> {
    fn create_partition(
        &mut self,
        pre: Ghost<State>,
        apic: bool,
    ) -> (Result<u64, Status>, Ghost<State>) {
        self.table_mut().create_partition(pre, apic)
    }

    fn delete_partition(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
    ) -> (Result<(), Status>, Ghost<State>) {
        self.table_mut().delete_partition(pre, partition)
    }

    fn get_property(
        &self,
        pre: Ghost<State>,
        partition: u64,
        property: u32,
    ) -> Result<u64, Status> {
        self.table().get_property(pre, partition, property)
    }

    fn set_property(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
        property: u32,
        value: u64,
    ) -> (Result<(), Status>, Ghost<State>) {
        self.table_mut()
            .set_property(pre, partition, property, value)
    }

    fn finalize_partition(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
    ) -> (Result<(), Status>, Ghost<State>) {
        self.table_mut().finalize_partition(pre, partition)
    }
}

impl<T: Table> MemoryCalls for Components<T> {
    fn begin_reps(&mut self, s: Ghost<State>) {
        self.table_mut().begin_reps(s);
    }

    fn end_reps(&mut self, s: Ghost<State>) {
        self.table_mut().end_reps(s);
    }

    fn deposit(&mut self, pre: Ghost<State>, frame: u64) -> (Result<(), Status>, Ghost<State>) {
        self.table_mut().deposit(pre, frame)
    }

    fn withdraw(&mut self, pre: Ghost<State>) -> (Result<u64, Status>, Ghost<State>) {
        self.table_mut().withdraw(pre)
    }

    fn map_gpa(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
        gfn: u64,
        frame: u64,
        access: Access,
        large: bool,
    ) -> (Result<(), Status>, Ghost<State>) {
        self.table_mut()
            .map_gpa(pre, partition, gfn, frame, access, large)
    }

    fn unmap_gpa(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
        gfn: u64,
        large: bool,
    ) -> (Result<(), Status>, Ghost<State>) {
        self.table_mut().unmap_gpa(pre, partition, gfn, large)
    }

    fn protect_gpa(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
        gfn: u64,
        access: Access,
        large: bool,
    ) -> (Result<(), Status>, Ghost<State>) {
        self.table_mut()
            .protect_gpa(pre, partition, gfn, access, large)
    }

    fn query_gpa(
        &self,
        pre: Ghost<State>,
        partition: u64,
        gfn: u64,
    ) -> Result<Option<(u64, Access)>, Status> {
        self.table().query_gpa(pre, partition, gfn)
    }
}

impl<T: Table> VpCalls for Components<T> {
    fn vp_call(
        &mut self,
        pre: Ghost<State>,
        cpu: u32,
        regs: VmcallRegs,
        input: &Page,
        output: &mut Page,
    ) -> VpCallResult {
        self.table_mut().vp_call(pre, cpu, regs, input, output)
    }
}

impl<T: Table> DiagCalls for Components<T> {
    fn log_read(&self, position: u64, out: &mut Page, at: usize) -> (u64, u64, usize) {
        log::with_ring(|ring| ring.read(position, out, at))
    }

    fn hv_stats(&self, _pre: Ghost<State>) -> HvStats {
        let (partitions, pool_frames, pool_free) = self.table().counts();
        HvStats {
            partitions,
            pool_frames,
            pool_free,
            log_bytes: log::with_ring(LogRing::written),
        }
    }

    fn exit_stats(&self) -> ExitStats {
        stats::exits()
    }

    fn frame_stats(&self, _pre: Ghost<State>) -> FrameStats {
        let census = self.table().census();
        FrameStats {
            frames: census.frames,
            hv: census.hv,
            root: census.root,
            shared: census.shared,
            pool_free: census.pool_free,
            pool_used: census.pool_used,
            reserved: census.reserved,
        }
    }

    fn partition_stats(&self, pre: Ghost<State>, partition: u64) -> Result<PartitionStats, Status> {
        self.table().partition_stats(pre, partition)
    }

    fn vp_stats(&self, pre: Ghost<State>, partition: u64, vp: u32) -> Result<VpStats, Status> {
        self.table().vp_stats(pre, partition, vp)
    }
}

impl<T: Table> RootPages for Components<T> {
    fn root_ram(&self, _pre: Ghost<State>, frame: u64) -> bool {
        self.table().root_ram(frame)
    }

    // The copy is what `RootPages::read` says hv read of `frame`, each word once (docs/TRUSTED.md,
    // "hv's hypercall glue").
    fn copy_in(&self, _pre: Ghost<State>, frame: u64, page: &mut Page) -> bool {
        if !self.table().root_ram(frame) {
            return false;
        }
        let source = memory::virt(frame << 12).cast::<u64>();
        let (words, _) = page.as_chunks_mut::<8>();
        for (i, word) in words.iter_mut().enumerate() {
            // SAFETY: the frame is RAM that the root reaches, which hv's direct map maps, and the
            // table's lock keeps it so until the VMCALL ends. The root may write it meanwhile, so
            // the copy reads each word once, and hv acts only on the copy.
            let value = unsafe { source.add(i).read_volatile() };
            *word = value.to_le_bytes();
        }
        true
    }

    // The bytes that this writes are the copy that the contract adds to `Model::copies`: the same
    // frame, offset and bytes (docs/TRUSTED.md, "hv's hypercall glue").
    fn copy_out(
        &mut self,
        _pre: Ghost<State>,
        frame: u64,
        page: &Page,
        at: usize,
        len: usize,
    ) -> bool {
        if !self.table().root_ram(frame) {
            return false;
        }
        let target = memory::virt(frame << 12);
        for (i, byte) in page[at..at + len].iter().enumerate() {
            // SAFETY: as in `copy_in`; the root may read the bytes meanwhile.
            unsafe { target.add(at + i).write_volatile(*byte) };
        }
        true
    }
}
