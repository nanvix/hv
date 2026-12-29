// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root partition (docs/architecture/root-partition.md; PLAN §4.3, §9.4 `root-vmx`). At boot,
//! the bootstrap processor builds the root's identity EPT, typed by the root's MTRRs (`ept`), which
//! the partition table then holds; under SVM, the root's identity NPT is its twin (`npt`), through
//! which hv-svm's instruction fetch reads the root's RAM (`fetch`). Once the APs are online, it
//! publishes what the root's vCPUs
//! share (`share`): the EPT, the root's intercept filter, and the platform's part of the root's
//! policies (`policy`). Then every CPU with the root role runs its root vCPU for good (`run`): a
//! VMCS of its own with the root's policies, entered until it exits, and each exit handled by
//! hv-vp's verified dispatcher with the CPU's own operations (`platform`), by the root's INIT/SIPI
//! emulation (`sipi`), by hv's NMI policy, or, for a VMCALL or an MTRR access, by the partition
//! table (`hypercall`). A machine check that fails an entry goes to the root's own handler as #MC
//! (`machine_check`), hv counts each exit (`stats`), and the watchdog times each stay in hv between
//! an exit and the next entry, except while a vCPU waits for its SIPI (`watchdog`).
//! Root APs start as INIT leaves them, parked until the root's SIPI starts them. hv owns CR0.PE
//! and CR0.PG, so the root's mode switches exit and the dispatcher applies them; the read shadow
//! of those bits follows the vCPU's own, and a change of PG flushes the vCPU's translations, as
//! INIT does, as the processor would. hv owns CR0.NW too, which the root's CPU never has: the
//! root reads its own NW from the read shadow. The NMIs that reach a vCPU while it waits for its
//! SIPI are dropped (`Parked`). A delivery that the event plan holds back waits across entries
//! until the vCPU can take it, and an NMI or external interrupt that a delivery going first
//! displaces is owed again (`keep`, `first`).
//!
//! Each CPU has a gate, which keeps its entries from running a guest, the root vCPU or a child's
//! VP, while hv has work for the vCPU: an INIT or SIPI latched for it, or an NMI that the root is
//! owed. Whoever brings the work closes the gate after it, and the run loop opens the gate, with a
//! full fence, before it takes the work. The entry checks the gate last, in a window that hv's NMI
//! handler restarts, so no work that arrives before the entry waits for the vCPU's next exit
//! (`hv_vp::signal::window`). The kicks for a child's VP close the gate too (`smp::VpKicks`), so
//! the VP's run opens it itself, and leaves any work that it then finds to the loop (`reopen`).

mod ept;
pub mod fetch;
pub mod npt;
mod platform;
mod policy;
#[cfg(feature = "test-root")]
pub mod smoke;
pub(crate) mod svm;

use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicBool, AtomicU32, Ordering};

use hv_boot::regions::Region as MapRegion;
use hv_intrinsics::cr;
use hv_mm::table::FrameTable;
use hv_paging::ept::Ept;
use hv_paging::npt::Npt;
use hv_partition::root::cr::{CR0_NW, cr0_owned, cr0_shadow, cr4_owned};
use hv_partition::root::mtrr::Write;
use hv_partition::root::{io, msr};
use hv_smp::lock::{TicketLock, Unconstrained};
use hv_smp::startup::AllInHv;
use hv_virt::block::ControlBlock;
use hv_virt::caps::{Caps, Intercepts};
use hv_virt::event::{self, Injection};
use hv_virt::exit::{Exit, ExitInfo};
use hv_virt::filter::FilterPolicy;
use hv_virt::flush::Flush;
use hv_virt::guest::{Activity, Reg, Segment};
use hv_virt::processor::Processor;
use hv_virt::reflect::{self, Recorded, Reflection};
use hv_vmx::block::Block;
use hv_vmx::cpu::{Cpu, Region};
use hv_vmx::filter::{Bitmaps, Filter};
use hv_vmx::vmcs::VmcsRegion;
use hv_vp::icr;
use hv_vp::root::{self as exits, Next};
use hv_vp::signal::{self, Pending, latch};
use vstd::prelude::{Ghost, Tracked};

pub use ept::{Hiding, RootSpace, ept_width};
pub use ept::{frame_kind, tables_load, tables_root};
pub use npt::npt_width;
pub use policy::{Facts, io as io_policy};

use crate::backend::{RootBackend, Vmx};
#[cfg(not(feature = "test-root"))]
use crate::hvctl;
use crate::hypercall::PartitionTable;
use crate::log::{error, info};
use crate::percpu::{self, MAX_CPUS, PerCpu};
use crate::ports::iommu::{AmdViDomain, VendorDomain, VtdDomain};
use crate::ports::space::ChildFormat;
use crate::{apic, hypercall, mitigation, shootdown, sipi, stats, stop, vmx, watchdog};

/// The root vCPUs' tag for their translations, which `Flush::Vp` names: VMX's VPID, and under SVM
/// the VP tag of the ASIDs that the root's block takes, which the SVM instance's `root_block` gives
/// it. It's the same on every CPU, whose TLB is its own, and never a child's.
const VPID: u64 = 1;

/// CPUID.01H:ECX's hypervisor bit: another hypervisor runs hv.
const HYPERVISOR: u32 = 1 << 31;

/// CPUID 4000_0000H's EBX, ECX, and EDX under KVM: "KVMKVMKVM\0\0\0".
const KVM_SIGNATURE: [u32; 3] = [0x4b4d_564b, 0x564b_4d56, 0x0000_004d];

/// The CPUs' gates, and the NMIs that the root is owed on them, by CPU index.
static GATES: [AtomicU32; MAX_CPUS] = [const { AtomicU32::new(0) }; MAX_CPUS];
static NMIS: [AtomicBool; MAX_CPUS] = [const { AtomicBool::new(false) }; MAX_CPUS];

/// The root vCPUs' VMCS regions, by CPU index.
static mut VMCSS: [Region; MAX_CPUS] = [const { Region([0; 1024]) }; MAX_CPUS];

/// The bitmaps of the root's intercept filter under VMX, which the bootstrap processor fills once
/// (`vmx_filter`).
static mut BITMAPS: Bitmaps = Bitmaps {
    io: [0; 1024],
    msr: [0; 512],
};

/// What the root's vCPUs share under a backend whose root filter is an `F`: written once
/// (`claimed`), then `published`, as `None` if hv runs no root. Each backend has its own
/// (`RootBackend::root_shared`).
pub(crate) struct Shared<F> {
    claimed: AtomicBool,
    published: AtomicBool,
    record: UnsafeCell<Option<Record<F>>>,
}

impl<F> Shared<F> {
    /// Nothing claimed or published yet.
    pub(crate) const fn new() -> Self {
        Self {
            claimed: AtomicBool::new(false),
            published: AtomicBool::new(false),
            record: UnsafeCell::new(None),
        }
    }
}

/// The root table of the root's identity tables (`RootSpace`), the capabilities that the CPUs
/// share, the root's intercept filter, an `F`, the platform's part of its policies, the MSR
/// policy's configuration, from which the filter was built and with which each CPU's dispatcher
/// answers the root's MSR accesses (`policy::new`), whether the root's spins on PAUSE exit to
/// hv (`pause_exits`, for `vmx_block` and `svm::block`), and that every processor runs hv (`all`),
/// without which there's no record, and so no root.
#[derive(Clone, Copy)]
pub(crate) struct Record<F> {
    tables: u64,
    caps: Caps,
    filter: F,
    facts: Facts,
    msr: msr::Config,
    pause_exits: bool,
    #[allow(dead_code, reason = "it only has to exist for hv to run the root")]
    all: AllInHv,
}

// SAFETY: only the call to `share` that claims the record writes it, before it publishes it, and
// `shared` reads it only once it's published, after which it never changes; the filter is `Sync`.
unsafe impl<F: Sync> Sync for Shared<F> {}

/// What the root's vCPUs share under VMX (`Vmx::root_shared`).
pub(crate) static VMX_SHARED: Shared<Filter> = Shared::new();

/// The MSR and port accesses of the root that exit: those that its MSR and port policies handle,
/// with the MSR policy's configuration.
struct Intercepted(io::Config, msr::Config);

impl FilterPolicy for Intercepted {
    fn msr_exits(&self, msr: u32, write: bool) -> bool {
        msr::exits(msr, write, &self.1)
    }

    fn port_exits(&self, port: u16) -> bool {
        io::exits(port, &self.0)
    }
}

/// Builds the root's identity EPT, typed by the root's MTRRs, from hv's frame `table` and the
/// memory map's `regions`, with the aliases of the PCI functions that hv hides (`hiding`), at
/// boot, before the table moves into run time's frames. Returns the EPT, which keeps the MTRRs,
/// for the partition table to hold, or `None` if the processor lacks what hv needs from VMX,
/// which leaves hv no root to run.
pub fn build(table: &FrameTable, regions: &[MapRegion], hiding: Hiding) -> Option<RootSpace<Ept>> {
    ept::build(table, regions, hiding)
}

/// Builds the root's identity NPT, the EPT's SVM twin (`npt`), from hv's frame `table` and the
/// memory map's `regions`, on a platform whose PCI functions hv hides as `hiding` says, at boot, as
/// `build` builds the EPT: with 1-GByte pages where CPUID enumerates them, and the physical-address
/// width that SVM discovery reports on this processor, whose SVM capabilities the CPUs that run
/// guests share (`svm::share`). Returns `None` if the processor lacks what hv needs from SVM, which
/// leaves hv no root to run.
pub fn build_npt(
    table: &FrameTable,
    regions: &[MapRegion],
    hiding: Hiding,
) -> Option<RootSpace<Npt>> {
    // SAFETY: the bootstrap processor loaded hv's IDT before anything else.
    let raw = unsafe { hv_svm::cpu::read_raw() };
    let svm = match hv_svm::caps::discover(&raw) {
        Ok(svm) => svm,
        Err(missing) => {
            info!("root NPT: none, SVM lacks {missing:?}");
            return None;
        }
    };
    let caps = hv_ept::root::Caps {
        page_2m: true,
        page_1g: svm.page_1g(),
        maxphyaddr: svm.svm().phys_width,
    };
    Some(npt::build(table, regions, caps, hiding))
}

/// Publishes what the root's vCPUs share under backend `K` once the APs are online, after the
/// backend's `share`: the root's identity tables, whose root table is `tables`, the capabilities
/// that the CPUs share, the intercept filter of the root's policies with the MSR policy's `Config`
/// that built it, the platform's `facts`, whether another hypervisor runs hv, and `all`. Without
/// the tables, the capabilities, or `all`, it publishes that hv runs no root, and so it does where the
/// processor forces external-interrupt exiting: the root takes its interrupts natively, and the
/// loop has no way to hand it one that exits, which would exit again at each entry. Only the first
/// call publishes.
pub fn share<K: RootBackend>(tables: Option<u64>, facts: Facts, all: Option<AllInHv>) {
    let shared = K::root_shared();
    if shared.claimed.swap(true, Ordering::AcqRel) {
        return;
    }
    let record = match (tables, K::caps(), all) {
        (Some(_), Some(caps), _) if caps.forced.external_interrupt => {
            error!(
                "no root to run: the processor forces external-interrupt exiting, and the root \
                 takes its interrupts natively"
            );
            None
        }
        (Some(tables), Some(caps), Some(all)) => {
            let nested = nested_workarounds();
            let msr = msr::Config {
                spec_ctrl: mitigation::switches_spec_ctrl(),
                forward_tpr: nested,
                vendor: K::VENDOR,
                debugctl: K::debugctl(),
            };
            // SAFETY: this call claimed the record, and it publishes the filter only afterwards.
            // The root's MSR policy makes its writes of the x2APIC ICR exit, which hv emulates
            // (`hv_partition::root::msr::proofs::lemma_x2apic`).
            let filter = unsafe { K::root_filter(&Intercepted(facts.io, msr)) };
            Some(Record {
                tables,
                caps,
                filter,
                facts,
                msr,
                pause_exits: nested,
                all,
            })
        }
        // Without the tables, the backend's discovery, or its pick, has logged why.
        (None, ..) => {
            info!("no root to run");
            None
        }
        (Some(_), ..) => {
            info!("no root to run without {}", K::NAME);
            None
        }
    };
    // SAFETY: only the call that claimed the record writes it, before it publishes it.
    unsafe { *shared.record.get() = record };
    shared.published.store(true, Ordering::Release);
}

/// VMX's `RootBackend::root_filter`: fills the bitmaps of the root's filter with `policy`'s
/// accesses that exit, and returns the filter over them.
///
/// # Safety
///
/// Only the call to `share` that claimed what the root's vCPUs share calls this, once, before it
/// publishes the filter. `policy` makes the guest's writes of the x2APIC ICR exit.
pub(crate) unsafe fn vmx_filter<P: FilterPolicy>(policy: &P) -> Filter {
    let bitmaps = &raw mut BITMAPS;
    // SAFETY: as the caller guarantees, no CPU reads the bitmaps before the filter is published,
    // and they never change afterwards, and `fill` sets the bit that makes the guest's writes of
    // the x2APIC ICR exit, as `Filter::new` requires.
    unsafe {
        (*bitmaps).fill(policy);
        Filter::new(&*bitmaps, vmx::physical(bitmaps as u64))
    }
}

/// What the root's vCPUs share under backend `K`, once the bootstrap processor has published it:
/// `None` if hv runs no root.
fn shared<K: RootBackend>() -> Option<Record<K::Filter>> {
    let shared = K::root_shared();
    while !shared.published.load(Ordering::Acquire) {
        hv_intrinsics::cpu::pause();
    }
    // SAFETY: the record never changes once published.
    unsafe { *shared.record.get() }
}

/// Closes `cpu`'s guest-entry gate, once what the CPU must not miss is in place. The root loop
/// opens it before it takes its pending work, and a child's run before it plans an entry
/// (`reopen`).
pub fn recall(cpu: &PerCpu) {
    GATES[cpu.index as usize].store(1, Ordering::Release);
}

/// Opens the gate of `cpu`, which runs this in a child's dispatch, if it's closed, and returns
/// whether the child's VP may then enter: hv owes the root's vCPU there neither an NMI nor an INIT
/// or a SIPI. It takes none, so the run ends if there's one, and the root loop takes it. The swap
/// opens the gate before this looks, so work that comes later closes the gate again. An open gate
/// needs no look: whoever brings work closes the gate after it, and only this and the root loop
/// open it, and look for work each time.
pub fn reopen(cpu: &PerCpu) -> bool {
    let index = cpu.index as usize;
    if GATES[index].load(Ordering::SeqCst) == 0 {
        return true;
    }
    GATES[index].swap(0, Ordering::SeqCst);
    sipi::latch(cpu).is_empty() && !NMIS[index].load(Ordering::SeqCst)
}

/// Owes the root vCPU of `cpu`, which runs this, an NMI: one that hv took on the CPU and that no
/// request explains, so it's the platform's or the root's own.
pub fn nmi(cpu: &PerCpu) {
    NMIS[cpu.index as usize].store(true, Ordering::Relaxed);
    recall(cpu);
}

/// Handles an NMI that made the CPU's guest exit as hv's NMI handler handles the NMIs that it
/// takes, by raising vector 2 in software. The VM exit left NMIs blocked (SDM Vol. 3C §27.1), and
/// only the handler's `iretq` unblocks them, so a CPU that stays in hv afterwards, parked or
/// waiting, still takes its kicks.
///
/// # Safety
///
/// The CPU's last VM exit was an NMI's, and nothing has unblocked NMIs since, so no NMI can
/// interrupt the handler on its stack.
pub unsafe fn reflect_nmi() {
    // SAFETY: vector 2's gate leads to hv's NMI entry, which saves every register that it changes
    // and returns with `iretq`; as the caller guarantees, NMIs stay blocked until then.
    unsafe { core::arch::asm!("int 2") };
}

/// What INIT resets of a root vCPU besides its control block: the CPU's local APIC, and the NMI
/// that hv owes the vCPU.
struct Local {
    index: usize,
    nmi: bool,
}

impl signal::Local for Local {
    fn init(&mut self) {
        apic::reset();
        self.nmi = false;
        NMIS[self.index].store(false, Ordering::Relaxed);
    }
}

/// How the root vCPU of the CPU with index `index` waits for its SIPI: spinning on its latch, as
/// `sipi::Spin` does, until the latch holds signals, then dropping the NMIs that came meanwhile,
/// as a processor that waits for a SIPI drops them. hv takes the latch's signals only after such a
/// wait (`run`), which returns at once if they're already there, so the drop comes before the SIPI
/// starts the vCPU, never after: an NMI that comes once the drop is done stays owed.
struct Parked {
    index: usize,
}

impl latch::Wait for Parked {
    fn wait(&self, signals: &latch::Latch) {
        latch::Wait::wait(&sipi::Spin, signals);
        NMIS[self.index].store(false, Ordering::Relaxed);
    }
}

/// The delivery to redo after an entry that returned `returned`, the delivery that its exit cut
/// short, or the planned injection of an entry that ran nothing. Without one, the delivery that
/// the plan held back, `deferred`, still waits for the vCPU to take it; a returned delivery goes
/// first, and a deferred NMI or external interrupt that it displaces is owed again, as
/// `hv_vp::child` keeps a child's.
fn keep(
    returned: Option<Injection>,
    deferred: Option<Injection>,
    local: &mut Local,
    held: &mut Option<u8>,
) -> Option<Injection> {
    match returned {
        Some(e) => {
            reassert(deferred, local, held);
            Some(e)
        }
        None => deferred,
    }
}

/// Raises `fault`, which hv's handling of an exit gives the vCPU, ahead of `interrupted`, the
/// delivery to redo, which it displaces (`reassert`).
fn first(
    interrupted: &mut Option<Injection>,
    fault: Injection,
    local: &mut Local,
    held: &mut Option<u8>,
) {
    reassert(*interrupted, local, held);
    *interrupted = Some(fault);
}

/// Owes the vCPU `e` again if it's an NMI or an external interrupt, an event that a delivery that
/// goes first displaced; hv drops an exception or a software event, since its instruction runs
/// again. The vCPU is owed at most one external interrupt: while it can't take one, the processor
/// delivers it no other.
fn reassert(e: Option<Injection>, local: &mut Local, held: &mut Option<u8>) {
    match e {
        Some(Injection::Nmi) => local.nmi = true,
        Some(Injection::Interrupt { vector }) => *held = Some(vector),
        _ => {}
    }
}

/// The state that the bootstrap processor's root vCPU starts in, which `start` gives the vCPU's
/// control block, of type `B` (`run`).
pub type Start<'a, B> = Option<&'a dyn Fn(&mut B)>;

/// Runs the root vCPU of `cpu`, a CPU with the root role, for good, once the bootstrap processor
/// has shared what the vCPUs need (`share`). The bootstrap processor's vCPU starts in the state
/// that `start` gives it, and an AP's waits for the root's SIPI, as INIT leaves it. Returns at once
/// if hv runs no root, or if the CPU doesn't run guests (`RootBackend::runs_guests`): it isn't in
/// the backend's operation, or the bootstrap processor left it out of the shared capabilities, so
/// it runs no root vCPU, and no SIPI of the root reaches it (`sipi::root_cpus`). It also returns if
/// the CPU takes no part in the EPT invalidation protocol (`shootdown::admits`). The backend `K`
/// gives the CPU's processor and the vCPU's control block (`RootBackend`).
pub fn run<K: RootBackend>(cpu: &'static PerCpu, start: Start<'_, K::Block>) {
    let Some(record) = shared::<K>() else {
        return;
    };
    let index = cpu.index as usize;
    if !K::runs_guests(cpu.index) {
        error!("root vCPU {index}: none, the CPU doesn't run guests");
        return;
    }
    if !shootdown::admits(cpu) {
        error!("root vCPU {index}: none, the CPU takes no part in the EPT invalidation protocol");
        return;
    }
    // SAFETY: this is the CPU's own data, the bootstrap processor published the capabilities that
    // the CPUs share before it published the record, and only this loop holds the CPU's processor
    // from now on, with its own gate. The loop enters no guest before `prepare`, below, has
    // returned true.
    let Some(processor) = (unsafe { K::processor(cpu, &GATES[index]) }) else {
        error!(
            "root vCPU {index}: none, the CPU isn't in {} operation",
            K::NAME
        );
        return;
    };
    let caps = record.caps;
    // SAFETY: this is the CPU's own processor, before the CPU first enters a guest, and the
    // bootstrap processor shared the mitigations before it published the record.
    if !unsafe { K::prepare(cpu, processor, caps) } {
        error!("root vCPU {index}: none, the CPU can't take hv's speculation controls");
        return;
    }
    let policy = policy::new::<K>(cpu, &record.facts, &caps, record.msr);
    let mut native = platform::Native {
        io: record.facts.io,
    };
    let mut block = K::root_block(index, processor, &record);
    let mut ids = [None; MAX_CPUS];
    let root = sipi::root_cpus::<K>(&mut ids);
    let mut taker = sipi::latch(cpu)
        .taker()
        .expect("only the CPU's own run loop takes its latch's signals");
    let signature = hv_intrinsics::cpu::cpuid(1, 0).eax;
    let bsp = start.is_some();
    let mut local = Local { index, nmi: false };
    // The CPU's slot for its checks before each entry (hv-virt's `CheckSlot`), the only one that hv
    // makes for this CPU: only this loop runs guests on it, and it lends the slot to each check of
    // its own, and to DispatchVp's.
    let mut checks = hv_virt::flush::check_slot(Ghost::assume_new());
    let init = Pending {
        init: true,
        sipi: None,
    };
    signal::apply(
        &mut block,
        &mut local,
        false,
        init,
        signature,
        K::CS_ATTRIBUTES,
    );
    if let Some(start) = start {
        start(&mut block);
        block.set_activity(Activity::Active);
        info!("starting the root");
    }
    processor.load(&mut block);
    let mut interrupted: Option<Injection> = None;
    // An external interrupt that the vCPU is owed: one whose delivery a machine check or another
    // delivery that went first displaced, until the vCPU can take it (`reassert`).
    let mut held: Option<u8> = None;
    loop {
        GATES[index].swap(0, Ordering::SeqCst);
        if block.activity() == Activity::WaitForSipi {
            // A vCPU that waits for its SIPI, as an AP's does at first, is the root's, as a
            // processor in the wait-for-SIPI state is: the watchdog doesn't time hv meanwhile. It
            // waits before the park first takes its latch, even if a SIPI is latched already.
            watchdog::leave();
            let parked = Parked { index };
            latch::Wait::wait(&parked, sipi::latch(cpu));
            if latch::park(
                &mut taker,
                &mut block,
                &mut local,
                bsp,
                signature,
                K::CS_ATTRIBUTES,
                &parked,
            ) == signal::Next::Reset
            {
                reset(index, "INIT at the bootstrap processor's vCPU");
            }
            watchdog::enter();
            started(index, &block);
            continue;
        }
        let pending = taker.take();
        if pending.init {
            info!("root vCPU {index}: INIT");
            #[cfg(feature = "test-root")]
            smoke::cache_mode(index);
            interrupted = None;
            // INIT invalidates the TLBs (SDM Vol. 3A §12.1).
            processor.flush(Flush::Vp(VPID));
            held = None;
        }
        match signal::apply(
            &mut block,
            &mut local,
            bsp,
            pending,
            signature,
            K::CS_ATTRIBUTES,
        ) {
            signal::Next::Enter => {
                if pending.sipi.is_some() && pending.init {
                    started(index, &block);
                }
            }
            // INIT left the vCPU waiting for its SIPI: the loop parks it next.
            signal::Next::Park => continue,
            signal::Next::Reset => reset(index, "INIT at the bootstrap processor's vCPU"),
        }
        local.nmi |= NMIS[index].swap(false, Ordering::SeqCst);
        // A debug exception that the entry delivers first, such as the single-step trap that
        // `exits::complete` left under RFLAGS.TF, goes ahead of the root's NMI and interrupt.
        let debug = event::debug_pending(block.reg(Reg::PendingDebug), block.reg(Reg::Dr7));
        let plan = event::plan(
            interrupted,
            local.nmi,
            held,
            block.interruptibility(),
            debug,
        );
        if interrupted.is_none() {
            match plan.inject {
                Some(Injection::Nmi) => local.nmi = false,
                Some(Injection::Interrupt { .. }) => held = None,
                _ => {}
            }
        }
        // The interrupted delivery that the plan holds back until the vCPU can take it.
        let deferred = if plan.inject.is_none() {
            interrupted
        } else {
            None
        };
        block.set_plan(plan);
        // The read shadow of PE and PG follows the vCPU's own, which INIT, the boot loader, and
        // hv's emulated writes change; its NW is the root's own, which only the dispatcher sets.
        let (cr0, _) = block.cr_ownership();
        let owned = cr0_shadow(block.reg(Reg::Cr0), cr0.shadow);
        if owned != cr0.shadow {
            block.set_cr_ownership(cr0_owned(owned), cr4_owned(policy::hide_cet(K::VENDOR)));
        }
        // The CPU publishes the root before it checks the root's EPT generation, which an unmap
        // bumps before it reads the CPUs' words (`shootdown`), and hands its dispatcher the nested
        // root of this block, the one that the entry below runs.
        let Some(check) =
            shootdown::enter(hv_vp::shootdown::ROOT, block.nested_root(), &mut checks)
        else {
            reset(index, "the root's partition identifier is closed");
        };
        if !processor.check(&block) {
            reset(index, "its state fails the VM-entry checks");
        }
        stop::park_if_stopping();
        watchdog::leave();
        let info = processor.enter(&mut block, check, &mut Tracked::assume_new());
        // Back in hv, even when the gate held the entry back: the watchdog times the work that
        // the gate left to the loop too, and this CPU checks the others.
        watchdog::enter();
        watchdog::check();
        interrupted = keep(info.interrupted, deferred, &mut local, &mut held);
        if info.exit == Exit::Gated {
            continue;
        }
        stats::exit(true, K::stats_reason(&info));
        if matches!(info.exit, Exit::MachineCheck { .. }) {
            let info = ExitInfo {
                interrupted,
                ..info
            };
            interrupted = Some(machine_check(index, &block, info, &mut local, &mut held));
            continue;
        }
        if let Exit::PortIo {
            port,
            size,
            write: true,
            string: false,
            ..
        } = info.exit
        {
            native.log_dropped_sleep(port, size.into(), block.reg(Reg::Gpr(0)) as u32);
        }
        let (next, _) = exits::handle(&mut block, info, &policy, &mut native);
        if K::COPIES_CACHE_DISABLE
            && matches!(info.exit, Exit::CrAccess { cr: 0, .. })
            && next != Next::Reset
        {
            cache_disable(&block);
        }
        match next {
            Next::Enter { raise } => {
                if let Some(fault) = raise {
                    first(&mut interrupted, fault, &mut local, &mut held);
                }
            }
            Next::Flush => processor.flush(Flush::Vp(VPID)),
            Next::Hypercall => {
                if let Some(fault) =
                    hypercall::vmcall::<K>(cpu, processor, &mut block, info.insn_len, &mut checks)
                {
                    first(&mut interrupted, fault, &mut local, &mut held);
                }
            }
            Next::Icr(value) => {
                // VMX runs on Intel's processors alone, so the ICR's reserved bits are the SDM's.
                let sent = !sipi::refuses(value)
                    && icr::write(
                        root.ids(),
                        index,
                        value,
                        false,
                        &mut sipi::Icr { sender: index },
                    )
                    .is_ok();
                if sent {
                    exits::complete(&mut block, info.insn_len);
                } else {
                    let fault = exits::raise_gp(&mut block);
                    first(&mut interrupted, fault, &mut local, &mut held);
                }
            }
            Next::Mtrr { msr, value } => {
                if !mtrr::<K>(&mut block, msr, value) {
                    let fault = exits::raise_gp(&mut block);
                    first(&mut interrupted, fault, &mut local, &mut held);
                } else {
                    exits::complete(&mut block, info.insn_len);
                }
            }
            // Of the root's CR0 accesses that exit, the dispatcher resets only on a write that would
            // leave the root in PAE paging, which hv doesn't run it in. A nested fault is an access
            // to hv's frames, which hv serves if it's one to the hv-ctl device, unless the exit
            // interrupted an event's delivery, whose access isn't the instruction at RIP's.
            Next::Reset => match info.exit {
                Exit::CrAccess { cr: 0, .. } => {
                    reset(index, "its CR0 write would leave it in PAE paging")
                }
                exit => {
                    #[cfg(not(feature = "test-root"))]
                    if info.interrupted.is_none()
                        && let Some(Next::Enter { raise }) =
                            hvctl::serve::<K>(&mut block, &exit, &root)
                    {
                        if let Some(fault) = raise {
                            first(&mut interrupted, fault, &mut local, &mut held);
                        }
                        continue;
                    }
                    // root-smoke ends its hiding checks with such a root failure, once the root
                    // has written a hidden function through the ports.
                    #[cfg(feature = "test-root")]
                    smoke::observe();
                    stop::fatal(|| {
                        error!("root vCPU {index}: exit {exit:?}: resetting");
                        if let Exit::NestedFault {
                            gpa,
                            reserved: true,
                            ..
                        } = exit
                        {
                            log_reserved::<K>(gpa);
                        }
                        if matches!(exit, Exit::Unsupported { .. }) {
                            K::log_unsupported(processor, &block, index);
                        }
                    })
                }
            },
            Next::Other => {
                if info.exit == Exit::Nmi {
                    // SAFETY: the exit was the NMI's, and nothing since unblocked NMIs.
                    unsafe { K::take_nmi() };
                }
            }
        }
    }
}

/// Logs whose fault the root's nested fault at `gpa` is, which the processor reported with a
/// reserved bit: hv's own tables', or the address's, which the processor refuses.
fn log_reserved<K: RootBackend>(gpa: u64) {
    let Some(root) = tables_root() else {
        return;
    };
    // SAFETY: the walk starts at the root table of the root's identity tables, which no CPU frees.
    let load = unsafe { tables_load() };
    if K::Nested::malformed(&load, root, gpa) {
        error!("root: an entry of hv's own tables for {gpa:#x} sets a reserved bit");
    } else {
        error!("root: the processor refuses {gpa:#x}: hv's tables set no reserved bit for it");
    }
}

/// Whether hv works around the nesting of another hypervisor that runs it: under another hypervisor
/// (CPUID.01H:ECX[31]) but KVM (CPUID 4000_0000H's signature). There the root's spins on PAUSE exit
/// to hv, so that interrupts that the hypervisor holds for a vCPU that runs the root arrive on the
/// way back, as WHPX's nested VMX may hold one until the vCPU's next exit (docs/nested-probe.md,
/// fallback 9); and on AMD's processors hv makes the root's x2APIC TPR writes for it
/// (`msr::Config::forward_tpr`), since WHPX's nested SVM never completes the root's own
/// (docs/testing.md). KVM needs neither. A hypervisor that hv doesn't know gets both, the safe side
/// for the root's liveness. On bare metal hv makes neither workaround.
fn nested_workarounds() -> bool {
    if hv_intrinsics::cpu::cpuid(1, 0).ecx & HYPERVISOR == 0 {
        return false;
    }
    let leaf = hv_intrinsics::cpu::cpuid(0x4000_0000, 0);
    let kvm = [leaf.ebx, leaf.ecx, leaf.edx] == KVM_SIGNATURE;
    if kvm {
        info!("root: KVM runs hv, so the root's PAUSE and TPR writes don't exit");
    } else {
        info!(
            "root: another hypervisor runs hv, so the root's PAUSE exits, and on AMD its TPR writes"
        );
    }
    !kvm
}

/// The root vCPU's VMCS on the CPU with index `index`, `vmx` (`RootBackend::root_block` under
/// VMX): in the CPU's VMCS region, which it gives the hardware, with the root's filter, the exits
/// that the root needs (NMIs, which are hv's kicks; PAUSE under another hypervisor; and those that
/// the CPU forces), hv's CR0 and CR4 bits, and the root's EPT. The CPU's run loop calls this once.
pub(crate) fn vmx_block(index: usize, vmx: &mut Cpu, record: &Record<Filter>) -> Block {
    let regions = &raw mut VMCSS;
    // SAFETY: only this CPU uses its VMCS region, and it writes it only here, before it gives it to
    // the hardware.
    let region = unsafe { &mut (*regions)[index] };
    region.0[0] = vmx.caps().revision();
    let pa = vmx::physical(region as *const Region as u64);
    // SAFETY: the region is a frame of hv's image, which starts with the revision identifier, and
    // which nothing else uses from now on. Trusted premise (`Handle::give`, through
    // `VmcsRegion::new`): the permission covers the frame's 4 KiB at `pa`, with the provenance of
    // physical addresses, and the frame is this CPU's own, which nothing else in hv reaches, and
    // which the CPU gives the hardware once, as its run loop builds its block once
    // (docs/TRUSTED.md, "The machine").
    let region = unsafe { VmcsRegion::new(&percpu::handle(), pa, Tracked::assume_new()) };
    let (host, _) = vmx.host();
    let mut block = Block::new(vmx.caps(), host, region, &record.filter, false);
    let caps = vmx.capabilities();
    block.set_intercepts(Intercepts {
        nmi: true,
        pause: caps.forced.pause || (record.pause_exits && caps.available.pause),
        ..caps.forced
    });
    block.set_cr_ownership(cr0_owned(0), cr4_owned(policy::hide_cet(Vmx::VENDOR)));
    block.set_translation(record.tables, VPID);
    block
}

/// CR0's cache-disable bit (CD).
const CR0_CD: u64 = 1 << 30;

/// Gives this CPU's CR0 the cache-disable bit (CD) of the root vCPU's, after a CR0 write that
/// exited, which the dispatcher applied to the vCPU's state only, under backends whose transitions
/// leave CR0.CD as it is (`RootBackend::COPIES_CACHE_DISABLE`), VMX's: VM entry and VM exit leave
/// CR0.CD and CR0.NW as they are (SDM Vol. 3C, 27.3.2.1 and 28.5.1), so the CPU's are the ones
/// that the root runs with, as after its own MOV to CR0. NW stays clear, as hv keeps it
/// (`hv_partition::root::cr`): with CD, it stops the caches' coherency (SDM Vol. 3A, table 12-5),
/// on which hv's state that other CPUs share relies.
fn cache_disable<B: ControlBlock>(block: &B) {
    let cr0 = cr::read_cr0();
    let wanted = (cr0 & !(CR0_CD | CR0_NW)) | (block.reg(Reg::Cr0) & CR0_CD);
    if wanted != cr0 {
        // SAFETY: only CD and NW change, and caching stays coherent with NW clear: hv relies on
        // coherent memory, not on its caches being on, and CD with NW clear is a valid CR0.
        unsafe { cr::write_cr0(wanted) };
    }
}

/// The root's read (`value` is `None`) or write of `value` to MTRR `msr`, for the vCPU of
/// `block`, under the lock of backend `K`'s partition table, since the table holds the root's
/// MTRRs with its identity tables: a read returns the MTRR's value in EDX:EAX. A write retypes the
/// root's memory to the new values (`Partitions::retype_root`), which invalidates the root on
/// every CPU twice, even for a write that changes nothing or that the MTRRs refuse, as hv-spec's
/// step for it does. Returns whether the access completes, rather than raising #GP: the MTRRs
/// refuse the value, or hv's memory can't hold the tables that the new types split.
fn mtrr<K: RootBackend>(block: &mut K::Block, msr: u32, value: Option<u64>) -> bool {
    if hypercall::amdvi() {
        mtrr_in(hypercall::table::<K, AmdViDomain>(), block, msr, value)
    } else {
        mtrr_in(hypercall::table::<K, VtdDomain>(), block, msr, value)
    }
}

/// `mtrr`, with the partition table behind `table`, the one that boot started.
fn mtrr_in<K: RootBackend, D: VendorDomain>(
    table: &TicketLock<Option<PartitionTable<K, D>>, Unconstrained>,
    block: &mut K::Block,
    msr: u32,
    value: Option<u64>,
) -> bool {
    let mut guard = table.lock();
    let done = match (guard.get_mut().as_mut(), value) {
        (Some(table), None) => match table.root_mtrrs().read(msr) {
            Some(v) => {
                block.set_reg(Reg::Gpr(0), v & 0xffff_ffff);
                block.set_reg(Reg::Gpr(2), v >> 32);
                true
            }
            None => false,
        },
        (Some(table), Some(v)) => {
            // A refused write leaves the copy as it was.
            let mut mtrrs = *table.root_mtrrs();
            let valid = mtrrs.write(msr, v) != Write::Gp;
            let (retyped, _) = table.retype_root(&mtrrs, Ghost::assume_new());
            valid && retyped.is_ok()
        }
        (None, _) => false,
    };
    guard.unlock();
    done
}

/// Resets the platform after the root vCPU on the CPU with index `index` failed as `why` says.
fn reset(index: usize, why: &str) -> ! {
    stop::fatal(|| error!("root vCPU {index}: {why}: resetting"))
}

/// Reflects the machine check of `info` to the root vCPU of `block`, on the CPU with index
/// `index`, into the vCPU: one that failed the entry, or, under SVM, whose blocks intercept every
/// machine check, one that the vCPU's run took. The root handles its own machine checks, as on
/// bare metal (docs/architecture/crash-diagnostics.md), so hv returns #MC, without an error code,
/// for the next entry. The event that the entry would have delivered, or whose delivery the
/// machine check cut short, yields to it, as `hv_virt::reflect::reflection` has it: an exception
/// or a software event is discarded, as the processor discards one that a machine check outranks
/// or whose instruction runs again, an NMI is owed again, and an external interrupt is `held`
/// until the vCPU can take it. A machine check while the vCPU took another machine check, or
/// during a double fault's delivery, would shut the processor down, so hv resets the platform.
fn machine_check<B: ControlBlock>(
    index: usize,
    block: &B,
    info: ExitInfo,
    local: &mut Local,
    held: &mut Option<u8>,
) -> Injection {
    // Delivering #MC records nothing of this state, so the reflection's `recorded` is `before`,
    // and the block keeps it.
    let before = Recorded {
        rflags: block.reg(Reg::Rflags),
        dr6: block.reg(Reg::Dr6),
        dr7: block.reg(Reg::Dr7),
        cr2: block.reg(Reg::Cr2),
    };
    match reflect::reflection(info, before, true) {
        Reflection::Inject { now, after, .. } => {
            let what = if matches!(info.exit, Exit::MachineCheck { entry: true }) {
                "failed its entry"
            } else {
                "interrupted its run"
            };
            error!("root vCPU {index}: a machine check {what}: reflecting it as #MC");
            reassert(after, local, held);
            now
        }
        Reflection::Shutdown => reset(index, "a machine check while it took a machine check"),
    }
}

/// Logs where a SIPI started the root vCPU of `block`, on the CPU with index `index`.
fn started<B: ControlBlock>(index: usize, block: &B) {
    info!(
        "root vCPU {index}: SIPI to {:04X}:0000",
        block.reg(Reg::Selector(Segment::Cs))
    );
}
