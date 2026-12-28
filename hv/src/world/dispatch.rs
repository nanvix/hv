// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! DispatchVp (docs/abi.md, "The run page" and "Exit messages"; docs/architecture/
//! partitions-and-world-switch.md): hv-vp's verified `dispatch`, with what only hv's glue knows.
//!
//! The glue reads the VMM's inputs from the VP's run page once, and checks them and the state that
//! hv loads into the CPU itself with hv-vp's checks (`hv_vp::exits`). Around the run it switches
//! the state that hv switches in software, XCR0, the XSAVE components that a child may use, and
//! `switch::SWITCHED_MSRS`, from the root's to the child's and back, with IBPB both ways. The run's
//! host serves the windows from the run page, the EPT invalidation protocol, and hv's NMI handler,
//! and loads into the CPU what hv-vp's handling of the VP's exits sets; hv-vp's run reads and
//! writes the VP's asserted events in its slot itself. When the run ends, the glue rewrites the
//! register page from the VP's record, writes the exit message, and returns the call's result.

use core::cell::UnsafeCell;
use core::ptr::{addr_of, addr_of_mut};

use hv_abi::boot::PAGE_SIZE;
use hv_abi::hypercall::Status;
use hv_abi::message::{
    AccessType, ApicEoi, ExecutionState, HypercallIntercept, InterceptHeader,
    InterruptionDeliverable, InvalidVpRegister, IoPortIntercept, MemoryIntercept, Message,
    MessageHeader, MessageType, MsrIntercept, PAYLOAD_SIZE,
};
use hv_abi::policy::{FAST_PATHS, HANDLEABLE_MSRS, MSR_GUEST_OS_ID, MSR_REFERENCE_TSC};
use hv_abi::register::{InterruptState, PendingInterruption, RegisterName, SegmentRegister};
use hv_abi::run_page::{ControlPage, RegisterPage};
use hv_abi::vp::{DispatchOutcome, VpIndex, WakeSet};
use hv_ept::child as ept;
use hv_ept::mtrr::Kind;
use hv_guest::memo::RawReader;
use hv_guest::regs::Features;
use hv_hwspec::vmx::exit_info::EXIT_INVALID_GUEST_STATE;
use hv_hypercall::result;
use hv_intrinsics::{cpu, msr};
use hv_paging::nested::{MemType, Nested};
use hv_partition::ports::NestedRoot;
use hv_partition::root::msr::Vendor;
use hv_smp::lock::{TicketLock, Unconstrained};
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::exit::{Exit, ExitInfo};
use hv_virt::flush::{CheckSlot, Refreshed};
use hv_virt::guest::{Activity, Reg};
use hv_virt::held::Held;
use hv_virt::nested::Rights;
use hv_virt::processor::Processor;
use hv_vp::child::calls::Calls;
use hv_vp::child::fetch::Port;
use hv_vp::child::{ApicBus, Host, Stop, Windows};
use hv_vp::directory::slot::{Claim, Observed};
use hv_vp::directory::{MAX_VPS, Phase};
use hv_vp::dispatch::{Binding, Refusal, dispatch};
use hv_vp::exits;
use hv_vp::inputs::{Inputs, MAX_FIELDS};
use hv_vp::record::Record;
use hv_vp::switch::held::RootHeld;
use hv_vp::switch::msrs::{self, CSTAR_SLOT, LSTAR_SLOT, Msrs, XSS_SLOT};
use hv_vp::switch::{
    CHILD_XSTATE, ChildFilter, IA32_CSTAR, IA32_FMASK, IA32_KERNEL_GS_BASE, IA32_LSTAR, IA32_STAR,
    IA32_XSS, SWITCHED_MSRS,
};
use hv_vp::vps::policy;
use hv_vp::vps::{Paging, page, regs};
use vstd::prelude::{Ghost, Tracked};

use super::fetch::ChildPort;
use super::{Frames, Vps, Xsave, capacity, children, directory, xsave, xsave_same};
use crate::backend::{Backend, RootBackend};
use crate::hypercall::PartitionTable;
use crate::log::error;
use crate::percpu::{self, MAX_CPUS, PerCpu};
use crate::ports::iommu::{AmdViDomain, VendorDomain, VtdDomain};
use crate::ports::space::{self, ChildFormat};
use crate::root::{self, frame_kind};
use crate::{hypercall, mce, memory, mitigation, shootdown, smp, stats, stop, tsc, watchdog};

/// What each CPU remembers of the children's VPs that it ran (`hv_vp::dispatch::Binding`): one
/// binding per CPU, which only that CPU uses, for all of its dispatches, as `dispatch`'s flush
/// decision requires.
struct Bindings([UnsafeCell<Binding>; MAX_CPUS]);

// SAFETY: only the CPU itself uses its binding, from its root vCPU's run loop, one DispatchVp at a
// time.
unsafe impl Sync for Bindings {}

static BINDINGS: Bindings =
    Bindings([const { UnsafeCell::new(Binding { cpu: 0, last: None }) }; MAX_CPUS]);

/// Runs DispatchVp of VP `vp` of child `partition` from the root vCPU of `cpu`, whose control
/// block `root` is current on `processor`, in backend `K`'s operation, and returns the call's RAX,
/// and, if it succeeds, its RDX, the outcome. `root` is current again when it returns.
/// `checks` is the CPU's slot for its checks, the run loop's.
pub fn dispatch_vp<K: RootBackend>(
    cpu: &'static PerCpu,
    processor: &mut K::Cpu,
    root: &mut K::Block,
    partition: u64,
    vp: u64,
    checks: &mut CheckSlot,
) -> (u64, Option<u64>) {
    match run::<K>(cpu, processor, partition, vp, checks) {
        Ok(outcome) => {
            processor.load(root);
            (result::value(Status::SUCCESS, 0), Some(outcome.0))
        }
        Err(status) => (result::value(status, 0), None),
    }
}

/// Dispatches VP `vp` of child `partition` on `cpu`, and returns the outcome of the stop that the
/// dispatch returns (hv-vp's `Stop::outcome`), or why it refused the VP. Only an outcome leaves no
/// block current on `processor`.
fn run<K: RootBackend>(
    cpu: &PerCpu,
    processor: &mut K::Cpu,
    partition: u64,
    vp: u64,
    checks: &mut CheckSlot,
) -> Result<DispatchOutcome, Status> {
    let Some(vps) = directory::<K>() else {
        return Err(Status::INVALID_PARTITION_ID);
    };
    if partition == 0 || partition >= capacity() {
        return Err(Status::INVALID_PARTITION_ID);
    }
    match vps.phase(partition) {
        Phase::None => return Err(Status::INVALID_PARTITION_ID),
        Phase::Setup => return Err(Status::INVALID_PARTITION_STATE),
        Phase::Finalized => {}
    }
    if vp >= MAX_VPS {
        return Err(Status::INVALID_VP_INDEX);
    }
    // Children run only where hv can switch their state (`xsave`, None without the CPUs' shared
    // capabilities for children, XSAVEC and XSAVES, IA32_TSC_AUX, XSAVE's PKRU where the CPU has
    // protection keys, or a frame that holds a child's components: `xsave_areas`), and, since a
    // child's state and IA32_SPEC_CTRL value move with its VP, only on the CPUs that enumerate
    // that state as the boot CPU does (`xsave_same`), and its controls of the MSR and the facts
    // about speculation that a child's CPUID offers, and that aren't below v0's floor for AMD's
    // CPUs (hv-vp's verified `Enumerated::runs_children`).
    let Some(xsave) = xsave() else {
        return Err(Status::FEATURE_UNAVAILABLE);
    };
    let index = cpu.index as usize;
    if !mitigation::runs_children() || !xsave_same(xsave, index) {
        return Err(Status::FEATURE_UNAVAILABLE);
    }
    // `xsave` is some only where the children's parts are (`world::start`).
    let Some(parts) = children::<K>() else {
        stop::fatal(|| error!("world: a child's dispatch without {}", K::NAME));
    };
    let mut host = Child::<K> {
        vps,
        partition: partition as u16,
        vp: vp as u32,
        cpu: index,
        xsave,
        policy: vps.msrs(partition),
        calls: vps.calls(partition),
        exits: K::exits(parts),
        enabled: 0,
        run_page: [0; 2],
        armed: 0,
        nested_root: 0,
        entered: None,
        mapped: false,
        windows: Windows {
            interrupt: false,
            class: 0,
            nmi: false,
        },
        bad: Status::INVALID_PARAMETER,
        root: Saved {
            xcr0: 0,
            msrs: [0; 7],
        },
        snapshot: Snapshot::ZERO,
    };
    // SAFETY: only this CPU's run loop uses its binding, one dispatch at a time.
    let binding = unsafe { &mut *BINDINGS.0[index].get() };
    binding.cpu = u64::from(cpu.index);
    // The dispatch holds the slot that the bus names, and the VP's APIC side and IPIs go through
    // it. Its CPU is the binding's: this one. `vp` is below `MAX_VPS`, which a `u8` holds.
    const _: () = assert!(MAX_VPS <= 256);
    let bus = ApicBus::new(vps, partition, vp as u8, binding.cpu, &smp::VpKicks);
    // What the processor does by itself during the run, between the run loop's calls, is for the
    // child's partition until the dispatch ends (under SVM, its instruction fetch's memory and its
    // reentries' `shootdown::enter`), and then for the root's again.
    // SAFETY: the child's partition, for this dispatch of one of its VPs on this CPU, until the
    // root's goes back right after `dispatch` returns.
    unsafe { K::wire(processor, host.partition) };
    let (ended, shut, _) = dispatch(
        processor,
        binding,
        &bus,
        &mut host,
        vps.msr_rules(),
        Ghost::assume_new(),
        checks,
        // The run's log, which starts empty.
        &mut Tracked::assume_new(),
        // What the CPU holds now in the registers that hv switches itself.
        &mut Tracked::assume_new(),
        // The host keeps nothing of the root's yet.
        &mut Tracked::assume_new(),
    );
    // SAFETY: the root's partition.
    unsafe { K::wire(processor, hv_vp::shootdown::ROOT) };
    // Back in hv for the root's VMCALL, however the run ended: an entry that the gate held back
    // cleared the watchdog's stamp, and the run loop tells `exited` of no exit for it.
    watchdog::enter();
    if let Some(claim) = shut {
        K::park_shut(partition, vp, claim);
    }
    match ended {
        Ok(stop) => match stop.outcome() {
            Some(outcome) => Ok(outcome),
            // `Child::end` stopped the machine for a stop that has none.
            None => stop::fatal(|| error!("world: a child's run ended for {stop:?}")),
        },
        Err(refusal) => Err(match refusal {
            Refusal::Cpu => Status::FEATURE_UNAVAILABLE,
            Refusal::Slot(Observed::Empty) => Status::INVALID_VP_INDEX,
            Refusal::Slot(Observed::Setup) => Status::INVALID_PARTITION_STATE,
            Refusal::Slot(Observed::Running { .. } | Observed::Shutdown) | Refusal::Shutdown => {
                Status::INVALID_VP_STATE
            }
            Refusal::Inputs => host.bad,
            Refusal::Invalid | Refusal::Events => Status::INVALID_REGISTER_VALUE,
        }),
    }
}

/// Backend `K`'s `Backend::park_shut`: parks VP `vp` of child `partition` shut under `K`'s
/// partition table's lock, with `claim`, what the dispatch that found it shut down, or that it shut
/// down in, kept of it: no dispatch takes it until a call revives it.
pub(crate) fn park_shut<K: RootBackend>(
    partition: u64,
    vp: u64,
    claim: Claim<Record<K::Block>, Frames<K>>,
) {
    if hypercall::amdvi() {
        park_shut_in(hypercall::table::<K, AmdViDomain>(), partition, vp, claim);
    } else {
        park_shut_in(hypercall::table::<K, VtdDomain>(), partition, vp, claim);
    }
}

/// `park_shut`, with the partition table behind `table`, the one that boot started.
fn park_shut_in<K: RootBackend, D: VendorDomain>(
    table: &TicketLock<Option<PartitionTable<K, D>>, Unconstrained>,
    partition: u64,
    vp: u64,
    claim: Claim<Record<K::Block>, Frames<K>>,
) {
    let mut guard = table.lock();
    match guard.get_mut() {
        Some(table) => table.park_shut(partition, vp as u32, claim, Ghost::assume_new()),
        None => stop::fatal(|| error!("world: a VP ran before the partition table existed")),
    }
    guard.unlock();
}

/// Backend `K`'s `Backend::page_msr`: a WRMSR of `value` to the synthetic MSR `msr` that places a
/// page, the hypercall page's or the reference TSC page's, by a VP of child `partition`, which
/// `K`'s partition table decides under its lock. The table stores the page, then the MSRs and
/// their mirror, all before the lock is released, so the mirror equals the table's MSRs whenever
/// the lock is free. The calling CPU spins for the lock with its shootdown domain entered, and its
/// NMI handler, which never takes this lock, acks a holder's shootdown meanwhile.
pub(crate) fn page_msr<K: RootBackend>(partition: u64, msr: u32, value: u64) -> bool {
    if hypercall::amdvi() {
        page_msr_in(hypercall::table::<K, AmdViDomain>(), partition, msr, value)
    } else {
        page_msr_in(hypercall::table::<K, VtdDomain>(), partition, msr, value)
    }
}

/// `page_msr`, with the partition table behind `table`, the one that boot started.
fn page_msr_in<K: RootBackend, D: VendorDomain>(
    table: &TicketLock<Option<PartitionTable<K, D>>, Unconstrained>,
    partition: u64,
    msr: u32,
    value: u64,
) -> bool {
    let mut guard = table.lock();
    let taken = match guard.get_mut() {
        Some(table) => {
            table
                .write_page_msr(partition, msr, value, Ghost::assume_new())
                .0
        }
        None => stop::fatal(|| error!("world: a VP ran before the partition table existed")),
    };
    guard.unlock();
    taken
}

// `Child::enter` and `leave` take `SWITCHED_MSRS`' first five as the SYSCALL MSRs and
// KernelGsBase that a backend keeps in the VP's block (hv-virt's `ControlBlock::syscall_in_block`),
// in the order that `set_syscall_msrs` and `syscall_msrs` use (hv-svm's `syscall_named`).
const _: () = assert!(
    SWITCHED_MSRS[0] == IA32_STAR
        && SWITCHED_MSRS[1] == IA32_LSTAR
        && SWITCHED_MSRS[2] == IA32_CSTAR
        && SWITCHED_MSRS[3] == IA32_FMASK
        && SWITCHED_MSRS[4] == IA32_KERNEL_GS_BASE
);

// hv-vp's `switch::msrs::leave` takes the record's IA32_XSS from place `XSS_SLOT`, which the
// handling of a VP's accesses to it reads and writes (`Child::handle`), and `enter` and `leave`
// always write LSTAR and CSTAR, at `LSTAR_SLOT` and `CSTAR_SLOT` (`switch::msrs::always_written`).
const _: () = assert!(
    SWITCHED_MSRS[XSS_SLOT] == IA32_XSS
        && XSS_SLOT == 6
        && SWITCHED_MSRS[LSTAR_SLOT] == IA32_LSTAR
        && SWITCHED_MSRS[CSTAR_SLOT] == IA32_CSTAR
);

/// The CPU's `SWITCHED_MSRS`, which hv-vp's `switch::msrs` switches between the root's values and
/// a VP's.
struct CpuMsrs;

impl Msrs for CpuMsrs {
    fn read(&mut self, slot: usize) -> u64 {
        // SAFETY: the CPU has these MSRs (`world::xsave` refuses children where it lacks
        // IA32_TSC_AUX or XSAVES, and so IA32_XSS), and reading one changes nothing.
        unsafe { msr::read(SWITCHED_MSRS[slot]) }
    }

    fn write(&mut self, slot: usize, value: u64) {
        // SAFETY: the CPU has these MSRs, as in `read`, and takes the values that hv-vp's switch
        // writes: the VP's, which hv-vp's `Host::enter` requires to be ones that the CPUs take
        // with the rules that the dispatch checked them with (`exits::msr_values_ok`), the
        // directory's (`Directory::msr_rules`), or the root's, the ones that the CPU had. hv uses
        // none of them itself.
        unsafe { msr::write(SWITCHED_MSRS[slot], value) };
    }
}

/// The root's state that hv switches in software, while a child runs.
struct Saved {
    xcr0: u64,
    msrs: [u64; 7],
}

/// A VP's registers as its run ended, in the register page's formats: the ones that its exit
/// messages carry.
#[derive(Clone, Copy)]
struct Snapshot {
    gp: [u64; 16],
    rip: u64,
    rflags: u64,
    xmm: [u128; 6],
    segments: [SegmentRegister; 6],
    cr0: u64,
    cr8: u64,
    efer: u64,
    interrupt_state: u64,
}

const NO_SEGMENT: SegmentRegister = SegmentRegister {
    base: 0,
    limit: 0,
    selector: 0,
    attributes: 0,
};

impl Snapshot {
    const ZERO: Self = Self {
        gp: [0; 16],
        rip: 0,
        rflags: 0,
        xmm: [0; 6],
        segments: [NO_SEGMENT; 6],
        cr0: 0,
        cr8: 0,
        efer: 0,
        interrupt_state: 0,
    };

    /// The registers of the VP of record `rec`, with backend `K`'s block, as GetVpRegisters reads
    /// them.
    fn of<K: Backend>(rec: &Record<K::Block>) -> Self {
        let read =
            |n: RegisterName, k: usize| regs::read::<K::Block, Frames<K>>(rec, n.0 + k as u32);
        let segment = |k: usize| {
            let v = read(RegisterName::ES, k);
            SegmentRegister {
                base: v as u64,
                limit: (v >> 64) as u32,
                selector: (v >> 96) as u16,
                attributes: (v >> 112) as u16,
            }
        };
        Self {
            gp: core::array::from_fn(|k| read(RegisterName::RAX, k) as u64),
            rip: read(RegisterName::RIP, 0) as u64,
            rflags: read(RegisterName::RFLAGS, 0) as u64,
            xmm: core::array::from_fn(|k| read(RegisterName::XMM0, k)),
            segments: core::array::from_fn(segment),
            cr0: read(RegisterName::CR0, 0) as u64,
            cr8: read(RegisterName::CR8, 0) as u64,
            efer: read(RegisterName::EFER, 0) as u64,
            interrupt_state: read(RegisterName::INTERRUPT_STATE, 0) as u64,
        }
    }
}

/// The host of one dispatch of a child's VP, with backend `K`.
struct Child<'a, K: RootBackend> {
    vps: &'a Vps<K>,
    partition: u16,
    vp: u32,
    /// The CPU's index.
    cpu: usize,
    xsave: &'static Xsave,
    /// The partition's MSR policy: bit `k` for hv-abi's `HANDLEABLE_MSRS[k]`.
    policy: u64,
    /// The partition's hypercall policy: bit `f` for fast path `f`'s calls, as discovery reports
    /// them.
    calls: u64,
    /// The children's filter, as their bitmaps were filled from it: which MSRs' accesses exit.
    exits: ChildFilter,
    /// The XSAVE components that the VP's CPUID enables: its area's format.
    enabled: u64,
    run_page: [u64; 2],
    /// Stage B: the run page's `armed`, as `inputs` read it.
    armed: u64,
    /// The root of the partition's EPT, which the VP's control block holds.
    nested_root: u64,
    /// The nested root that `refresh` last published to the shootdown protocol for this CPU's
    /// entry into the partition, at which the run's `RawReader` reads: none before `refresh` first
    /// publishes one, or after it fails to.
    entered: Option<u64>,
    /// The last EPT violation that wasn't spurious hit a page that the partition maps.
    mapped: bool,
    windows: Windows,
    /// Why `inputs` refused the dispatch.
    bad: Status,
    root: Saved,
    snapshot: Snapshot,
}

impl<K: RootBackend> Child<'_, K> {
    fn control(&self) -> *mut ControlPage {
        memory::virt(self.run_page[0] << 12).cast()
    }

    fn registers(&self) -> *mut RegisterPage {
        memory::virt(self.run_page[1] << 12).cast()
    }

    /// The XSAVE components that hv switches for children on this CPU.
    fn switched(&self) -> u64 {
        self.xsave.host & CHILD_XSTATE
    }

    /// Ends the dispatch that stopped for `stop`, while it still holds the VP: writes the exit
    /// message, if the VMM gets one, or stops the machine.
    fn end(&self, stop: Stop) {
        let message = match stop {
            Stop::Interrupted | Stop::Halted => return,
            Stop::Reset => stop::fatal(|| error!("world: a child's nested tables are malformed")),
            Stop::MachineCheck => stop::fatal(|| {
                error!(
                    "world: a machine check while VP {} of partition {} ran",
                    self.vp, self.partition
                );
                mce::report();
            }),
            Stop::Exit(info) => self.exit_message(info),
            Stop::Shutdown => message(
                MessageType::UNRECOVERABLE_EXCEPTION,
                self.header(0, AccessType::READ, false),
            ),
            Stop::Invalid => message(
                MessageType::INVALID_VP_REGISTER_VALUE,
                InvalidVpRegister {
                    vp: VpIndex(self.vp),
                    reserved: 0,
                },
            ),
            Stop::ApicEoi { vector } => message(
                MessageType::X64_APIC_EOI,
                ApicEoi {
                    vp: VpIndex(self.vp),
                    vector: u32::from(vector),
                },
            ),
        };
        // SAFETY: the run page is root RAM, which the VP keeps while it exists, and the dispatch
        // still holds the VP (`Host::ended`).
        unsafe { addr_of_mut!((*self.control()).message).write_volatile(message) };
    }

    /// The message of exit `info`, which needs the VMM.
    fn exit_message(&self, info: ExitInfo) -> Message {
        let s = &self.snapshot;
        let (len, interrupted) = (info.insn_len, info.interrupted.is_some());
        let access = |write: bool| {
            if write {
                AccessType::WRITE
            } else {
                AccessType::READ
            }
        };
        match info.exit {
            Exit::PortIo {
                port,
                size,
                write,
                string,
                rep,
            } => message(
                MessageType::X64_IO_PORT_INTERCEPT,
                IoPortIntercept {
                    header: self.header(len, access(write), interrupted),
                    port,
                    access_info: size | (u8::from(string) << 3) | (u8::from(rep) << 4),
                    instruction_byte_count: 0,
                    reserved: 0,
                    rax: s.gp[0],
                    instruction_bytes: [0; 16],
                    ds: s.segments[3],
                    es: s.segments[0],
                    rcx: s.gp[1],
                    rsi: s.gp[6],
                    rdi: s.gp[7],
                },
            ),
            Exit::Msr { msr, write } => message(
                MessageType::MSR_INTERCEPT,
                MsrIntercept {
                    header: self.header(len, access(write), interrupted),
                    msr,
                    reserved: 0,
                    rdx: s.gp[2],
                    rax: s.gp[0],
                },
            ),
            Exit::Hypercall => message(
                MessageType::HYPERCALL_INTERCEPT,
                HypercallIntercept {
                    header: self.header(len, AccessType::READ, interrupted),
                    rax: s.gp[0],
                    rbx: s.gp[3],
                    rcx: s.gp[1],
                    rdx: s.gp[2],
                    r8: s.gp[8],
                    rsi: s.gp[6],
                    rdi: s.gp[7],
                    xmm: s.xmm,
                    flags: 0,
                    reserved: [0; 3],
                },
            ),
            Exit::NestedFault {
                gpa,
                access: rights,
                linear,
                ..
            } => message(
                // A mapped page whose rights deny the access, or none (docs/abi.md).
                if self.mapped {
                    MessageType::GPA_INTERCEPT
                } else {
                    MessageType::UNMAPPED_GPA
                },
                MemoryIntercept {
                    header: self.header(0, access_of(rights), interrupted),
                    cache_type: 0,
                    instruction_byte_count: 0,
                    // The guest-linear address behind the fault, where the processor reports one:
                    // bit 0 says that `gva` is valid, and bit 1 that `gpa` is its translation
                    // rather than a paging-structure entry that translating it read.
                    access_info: linear.map_or(0, |l| 1 | (u8::from(l.translated) << 1)),
                    tpr_priority: 0,
                    reserved: 0,
                    gva: linear.map_or(0, |l| l.addr),
                    gpa,
                    instruction_bytes: [0; 16],
                },
            ),
            Exit::Hlt => message(
                MessageType::X64_HALT,
                self.header(0, AccessType::READ, interrupted),
            ),
            Exit::InterruptWindow | Exit::NmiWindow => message(
                MessageType::X64_INTERRUPTION_DELIVERABLE,
                InterruptionDeliverable {
                    header: self.header(0, AccessType::READ, interrupted),
                    deliverable_type: if info.exit == Exit::NmiWindow {
                        PendingInterruption::NMI
                    } else {
                        PendingInterruption::EXTERNAL_INTERRUPT
                    },
                    reserved: [0; 3],
                    reserved2: 0,
                },
            ),
            exit => {
                error!(
                    "world: partition {} VP {}: exit {exit:?}, which no message reports",
                    self.partition, self.vp
                );
                message(
                    MessageType::UNRECOVERABLE_EXCEPTION,
                    self.header(0, AccessType::READ, interrupted),
                )
            }
        }
    }

    /// The intercept header of an exit of an instruction of `len` bytes, or of none, with access
    /// type `access`, that interrupted an event's delivery if `interrupted`.
    fn header(&self, len: u8, access: AccessType, interrupted: bool) -> InterceptHeader {
        let s = &self.snapshot;
        let mut state = (s.segments[2].attributes >> 5) & ExecutionState::CPL;
        for (on, bit) in [
            (s.cr0 & 1 != 0, ExecutionState::CR0_PE),
            (s.cr0 & (1 << 18) != 0, ExecutionState::CR0_AM),
            (s.efer & (1 << 10) != 0, ExecutionState::EFER_LMA),
            (interrupted, ExecutionState::INTERRUPTION_PENDING),
            (
                s.interrupt_state & InterruptState::INTERRUPT_SHADOW != 0,
                ExecutionState::INTERRUPT_SHADOW,
            ),
        ] {
            if on {
                state |= bit;
            }
        }
        InterceptHeader {
            vp: VpIndex(self.vp),
            instruction_length_and_cr8: (len & 0xf) | ((s.cr8 as u8 & 0xf) << 4),
            access_type: access,
            execution_state: ExecutionState(state),
            cs: s.segments[1],
            rip: s.rip,
            rflags: s.rflags,
        }
    }

    /// Checks the state of the VP of record `rec` that hv loads into the CPU itself, which the VMM
    /// may have set, but the software-switched MSRs, which hv-vp's dispatch checks
    /// (`exits::msrs_loadable`): its XCR0, and its CR0 and CR4 (`hv_vp::exits::loadable`). Records
    /// the VP's XSAVE components, its area's format. hv-vp keeps every parked record's XCR0 and
    /// XSAVE area ones that the CPUs load for those components, which they support
    /// (`Record::parkable`, which `Host::enter` requires), so the XCR0 check always passes, and
    /// hv-spec's model says that CR0 and CR4 always pass for a checkable record.
    fn loadable(&mut self, rec: &Record<K::Block>) -> bool {
        self.enabled = rec.limits.features;
        exits::loadable(
            rec.xcr0,
            rec.block.reg(Reg::Cr0),
            rec.block.reg(Reg::Cr4),
            self.enabled,
            self.xsave.host,
        )
    }

    /// hv's root XSAVE area on this CPU.
    fn root_area(&self) -> *mut u8 {
        memory::virt(self.xsave.areas + self.cpu as u64 * self.xsave.size)
    }
}

/// The partition's memory, at the nested root that `refresh` last published to the shootdown
/// protocol for this CPU's entry into the partition, as `world::fetch` reads it: nothing before
/// `refresh` first publishes one, whether or not the VP then enters. hv-vp reads it only from its
/// handling of an exit, outside `spurious`' and `read_input`'s walks, so never inside another
/// `shootdown::withheld`.
impl<K: RootBackend> RawReader for Child<'_, K> {
    fn read(&self, gpa: u64) -> Option<u64> {
        let root = self.entered?;
        // SAFETY: `refresh` published `root` to the shootdown protocol for this CPU's entry into
        // the partition: the nested root of the VP's control block, which DispatchVp's glue gives
        // the root of the partition's nested tables, in the backend's format, and the dispatch
        // runs the VP on this CPU.
        unsafe { ChildPort.read_u64::<K::Nested>(root, gpa) }
    }
}

/// The same reads, on the CPU that runs the VP, which has no use for `cpu`: it names each read
/// (`hv_vp::child::fetch::spec::word`).
impl<K: RootBackend> Port for Child<'_, K> {
    fn read_on<P: Processor>(&self, gpa: u64, _cpu: &P) -> Option<u64> {
        self.read(gpa)
    }
}

impl<K: RootBackend> Host<K::Block> for Child<'_, K> {
    type Memory = Frames<K>;
    type Kicks = smp::VpKicks;

    fn inputs(&mut self, rec: &Record<K::Block>) -> Option<Inputs> {
        // `run` checked the partition before the dispatch held the VP, so the partition may have
        // been deleted and its identifier reused meanwhile. Now the held VP keeps the partition, so
        // its phase and policies are read again.
        let partition = u64::from(self.partition);
        match self.vps.phase(partition) {
            Phase::Finalized => {
                self.policy = self.vps.msrs(partition);
                self.calls = self.vps.calls(partition);
            }
            Phase::None => {
                self.bad = Status::INVALID_PARTITION_ID;
                return None;
            }
            Phase::Setup => {
                self.bad = Status::INVALID_PARTITION_STATE;
                return None;
            }
        }
        self.run_page = rec.run_page;
        self.nested_root = rec.block.nested_root();
        let (control, registers) = (self.control(), self.registers());
        // SAFETY: the run page is root RAM, which the VP keeps while it exists and hv's direct
        // map reaches. The VMM may write it at any time, so hv reads each input once.
        let (injection, interrupt, nmi, class, armed, dirty) = unsafe {
            (
                addr_of!((*control).injection).read_volatile().0,
                addr_of!((*control).interrupt_window).read_volatile(),
                addr_of!((*control).nmi_window).read_volatile(),
                addr_of!((*control).interrupt_priority).read_volatile(),
                addr_of!((*control).armed).read_volatile(),
                addr_of!((*registers).dirty).read_volatile(),
            )
        };
        self.armed = armed;
        let event = injection_of(injection);
        // A stage B partition's window waits only for its PIC's interrupt, which the TPR doesn't
        // hold back, so its priority must be 0.
        let classes = if rec.apic { 0 } else { 15 };
        let Some(event) = event.filter(|_| {
            interrupt <= 1
                && nmi <= 1
                && class <= classes
                && dirty & RegisterPage::DIRTY_RESERVED == 0
        }) else {
            self.bad = Status::INVALID_PARAMETER;
            return None;
        };
        if rec.block.activity() == Activity::Shutdown {
            self.bad = Status::INVALID_VP_STATE;
            return None;
        }
        if !self.loadable(rec) {
            self.bad = Status::INVALID_REGISTER_VALUE;
            return None;
        }
        // SAFETY: as above.
        let mut inputs = unsafe { read_dirty(registers, dirty) };
        inputs.event = event;
        // The values must be ones that SetVpRegisters would take, which the port's verified check
        // decides for the limits of the VP's CPUID table, which its record keeps, and for the
        // directory's STAR rule, the backend's, which it keeps (docs/abi.md, the register page).
        let limits = rec.limits;
        let star = self.vps.msr_rules().star_low_reserved;
        if !inputs.fields[..inputs.len]
            .iter()
            .all(|&(name, value)| policy::check(&limits, name, value, star, Ghost::assume_new()))
        {
            self.bad = Status::INVALID_REGISTER_VALUE;
            return None;
        }
        self.windows = Windows {
            interrupt: interrupt == 1,
            class,
            nmi: nmi == 1,
        };
        Some(inputs)
    }

    fn took(&mut self) {
        // SAFETY: as in `inputs`.
        unsafe { addr_of_mut!((*self.registers()).dirty).write_volatile(0) };
    }

    fn enter(
        &mut self,
        rec: &mut Record<K::Block>,
        _: Ghost<exits::MsrRules>,
        _: &mut Tracked<Held>,
        _: &mut Tracked<RootHeld>,
    ) {
        mitigation::ibpb();
        let xcr0 = cpu::xgetbv();
        let all = xcr0 | self.switched();
        self.root.xcr0 = xcr0;
        // SAFETY: XCR0 then enables the root's components and the children's, which the CPU
        // supports and which `all` combines validly; the root area fits them all and only this
        // CPU uses it; the VP's area is one that XRSTOR takes, compacted for its components, which
        // `all` enables, and XRSTOR initializes the others that hv switches; and the VP's XCR0 is
        // one that XSETBV takes for them (hv-vp's `Host::enter` requires both, `xstate_ok` and
        // `features_hosted`, with `world::xsave_areas`' check that the CPUs support x87 and SSE).
        // hv uses no XSAVE state of its own.
        unsafe {
            if all != xcr0 {
                cpu::xsetbv(all);
            }
            cpu::xsavec(self.root_area(), all);
            cpu::xrstor(memory::virt(rec.xsave), self.switched());
            if rec.xcr0 != all {
                cpu::xsetbv(rec.xcr0);
            }
        }
        // Where the world switch loads the SYSCALL MSRs and KernelGsBase from the VP's block (SVM's
        // VMLOAD), the block takes the record's values, which hv-vp's dispatch checked as it
        // checks the others, and the root's stay where the switch keeps them; hv switches the rest,
        // writing LSTAR and CSTAR always, so that a dispatch's duration doesn't depend on the
        // root's kernel addresses, and the others only where their values differ
        // (`switch::msrs::enter`).
        if K::Block::syscall_in_block() {
            let m = &rec.msrs;
            K::set_syscall_msrs(&mut rec.block, [m[0], m[1], m[2], m[3], m[4]]);
        }
        let first = msrs::first::<K::Block>();
        msrs::enter(&mut CpuMsrs, first, &rec.msrs, &mut self.root.msrs);
    }

    fn leave(
        &mut self,
        rec: &mut Record<K::Block>,
        _: &mut Tracked<Held>,
        _: &mut Tracked<RootHeld>,
    ) {
        // As in `enter`: where the world switch saved the SYSCALL MSRs and KernelGsBase in the VP's
        // block, the record takes them from there. hv switches the rest back, writing LSTAR and
        // CSTAR always and the others only where their values differ, and takes the VP's IA32_XSS
        // from the record rather than the CPU, which holds the same value: `enter` loaded it, and
        // the VP's accesses to it exit to hv-vp's `child::own::handle`, which writes the record's
        // and has `clear_xss` write the CPU's (`switch::msrs::leave`).
        if K::Block::syscall_in_block() {
            rec.msrs[..5].copy_from_slice(&K::syscall_msrs(&rec.block));
        }
        let first = msrs::first::<K::Block>();
        msrs::leave(&mut CpuMsrs, first, &self.root.msrs, &mut rec.msrs);
        let all = self.root.xcr0 | self.switched();
        // SAFETY: as in `enter`: XSAVEC keeps the VP's area compacted for its components, which
        // it fits, and the root's area holds what `enter` saved.
        unsafe {
            if cpu::xgetbv() != all {
                cpu::xsetbv(all);
            }
            cpu::xsavec(memory::virt(rec.xsave), self.enabled);
            cpu::xrstor(self.root_area(), all);
            if all != self.root.xcr0 {
                cpu::xsetbv(self.root.xcr0);
            }
        }
        mitigation::ibpb();
        self.publish(rec);
    }

    fn publish(&mut self, rec: &Record<K::Block>) {
        self.snapshot = Snapshot::of::<K>(rec);
        // SAFETY: the VP's run page is the root's RAM: CreateVp checked it, and the partition
        // table keeps it the root's while the VP exists.
        unsafe { page::rewrite::<K::Block, Frames<K>>(rec) };
    }

    fn refused(&mut self) {
        // Nothing to write: a refused dispatch took nothing from the run page.
    }

    fn ended(&mut self, stop: Stop, pic: Option<u8>, deadline: u64, wake: WakeSet) {
        let injection = pic.map_or(PendingInterruption(0), |vector| {
            PendingInterruption::new(PendingInterruption::EXTERNAL_INTERRUPT, vector)
        });
        // SAFETY: as in `inputs`; the dispatch still holds the VP.
        unsafe {
            addr_of_mut!((*self.control()).injection).write_volatile(injection);
            addr_of_mut!((*self.control()).deadline).write_volatile(deadline);
            addr_of_mut!((*self.control()).wake).write_volatile(wake);
        }
        self.end(stop);
    }

    fn windows(&self) -> Windows {
        self.windows
    }

    fn asked(&self, _: &mut Tracked<Calls>) -> Windows {
        self.windows
    }

    fn refresh<'a>(
        &mut self,
        p: u64,
        root: u64,
        _: Ghost<K::Block>,
        _: Tracked<&NestedRoot>,
        checks: &'a mut CheckSlot,
        _: &mut Tracked<Calls>,
    ) -> Option<Tracked<Refreshed<'a>>> {
        // hv-vp's run hands its VP's partition, and the nested root of the VP's block, which it
        // enters next. The partition fits: `run` found it below `capacity()`, which is at most
        // `MAX_PARTITIONS`, 1_0000h. If it didn't, the VP wouldn't enter.
        let check = u16::try_from(p)
            .ok()
            .and_then(|p| shootdown::enter(p, root, checks));
        self.entered = check.is_some().then_some(root);
        check
    }

    fn tsc_offset(&self) -> u64 {
        self.vps.tsc_offset(u64::from(self.partition))
    }

    fn tsc(&self) -> u64 {
        cpu::read_tsc()
    }

    fn tsc_frequency(&self) -> u64 {
        // The frequency that boot calibrated, which never changes afterwards, and which discovery's
        // leaf 4000_0005h reports (`root::Facts::tsc_hz`).
        tsc::hz()
    }

    fn nested(&self) -> bool {
        // CPUID.01H:ECX[31], as boot read it before the root ran.
        hypercall::nested()
    }

    fn armed(&self) -> u64 {
        self.armed
    }

    fn entering(&mut self, _: &mut Tracked<Calls>) {
        // Once another CPU has reported a fatal error, no CPU enters a partition again (`stop`).
        stop::park_if_stopping();
        watchdog::leave();
    }

    fn exited(&mut self, info: &ExitInfo, _: &mut Tracked<Calls>) {
        watchdog::enter();
        watchdog::check();
        let counted = K::stats_reason(info);
        stats::exit(false, counted);
        if let Exit::Unsupported { reason } = info.exit {
            // The run gives the VP up for it. Its VMM sees a triple fault, unless the exit was a
            // machine check's, for which hv stops. An entry that the backend itself refused has no
            // exit reason.
            error!(
                "world: partition {} VP {}: {} ({reason:#x}, exit reason {:#x})",
                self.partition,
                self.vp,
                if info.reason != 0 && counted == Some(usize::from(EXIT_INVALID_GUEST_STATE)) {
                    "the processor refused its entry, which passed hv's checks"
                } else {
                    "hv can't run it on"
                },
                info.reason,
            );
        }
    }

    fn nmi(&mut self, _: &mut Tracked<Calls>) {
        // SAFETY: the run calls it right after the NMI's exit. Where that exit consumed the NMI, as
        // VMX's does, nothing since has run an IRET, so NMIs are still blocked. hv's NMI handler,
        // which takes the NMI, stops the CPU for good right after it takes the kick if another CPU
        // has reported a fatal error (`stop::park_if_stopping`).
        unsafe { K::take_nmi() };
    }

    fn reopen(&mut self, _: &mut Tracked<Calls>) -> bool {
        root::reopen(&percpu::cpus()[self.cpu])
    }

    fn covered(&self, msr: u32) -> bool {
        // The policy decides the accesses that exit, as the filter that the children's bitmaps
        // were filled from says (hv-vp's verified `ChildFilter::any_exits`): of the MSRs that a
        // policy can hold, IA32_XSS's, IA32_PRED_CMD's, IA32_DEBUGCTL's writes, IA32_SPEC_CTRL's
        // where hv doesn't switch it, and the fast paths' MSRs', the synthetic ones and the MTRRs'
        // (`hv_vp::switch::proofs::lemma_policy_exits`). A child reaches the others natively.
        self.exits.any_exits(msr)
            && HANDLEABLE_MSRS
                .iter()
                .position(|&m| m == msr)
                .is_some_and(|bit| self.policy & (1 << bit) != 0)
    }

    fn syscfg(&self) -> bool {
        // The root's backend runs children on its own CPUs: SVM's on AMD's and Hygon's, which have
        // SYSCFG, and VMX's on Intel's, which don't (`backend::pick`).
        matches!(K::VENDOR, Vendor::Amd)
    }

    fn page_read(&self, msr: u32) -> u64 {
        let partition = u64::from(self.partition);
        if msr == MSR_GUEST_OS_ID {
            self.vps.guest_os_id(partition)
        } else if msr == MSR_REFERENCE_TSC {
            self.vps.reference_tsc(partition)
        } else {
            self.vps.hypercall_msr(partition)
        }
    }

    fn page_msr(&mut self, msr: u32, value: u64) -> bool {
        // The run calls this only from a WRMSR exit's handling: outside `shootdown::withheld`,
        // holding no other lock, with NMIs deliverable (VMX's exit leaves them unblocked).
        K::page_msr(u64::from(self.partition), msr, value)
    }

    fn spurious(&mut self, gpa: u64, access: Rights) -> bool {
        let access = ept::Rights {
            read: access.read,
            write: access.write,
            execute: access.execute,
        };
        // The CPU holds its shootdown refresh back while it walks (`shootdown::withheld`): it acks
        // no unmap before the walk ends, so no table that it reaches leaves the pool meanwhile.
        let root = self.nested_root;
        let fault = shootdown::withheld(|| {
            // SAFETY: the walk reads only the child's nested tables, from their root, and ends
            // within `withheld`, before the CPU refreshes its shootdown generation.
            let load = unsafe { space::direct_load() };
            // The tables are in the backend's nested format (EPT under VMX, NPT under SVM), whose
            // rights the walk reads as that format has them: NPT's NX bit and U/S bit aren't EPT's
            // execute bit. One walk decides both whether the fault is spurious and whether the
            // page is mapped, so that the message says what the tables held at one moment.
            ept::fault_in::<K::Nested, _>(&load, root, gpa, access).0
        });
        match fault {
            ept::Fault::Allowed => true,
            ept::Fault::Denied => {
                self.mapped = true;
                false
            }
            ept::Fault::Unmapped => {
                self.mapped = false;
                false
            }
        }
    }

    fn malformed(&mut self, gpa: u64) -> bool {
        // The message says that nothing maps the address, which the processor refuses.
        self.mapped = false;
        let root = self.nested_root;
        shootdown::withheld(|| {
            // SAFETY: the walk reads only the child's nested tables, within `withheld`, as
            // `spurious`' does.
            let load = unsafe { space::direct_load() };
            K::Nested::malformed(&load, root, gpa)
        })
    }

    // The partition's hypercall policy, which SetHypercallPolicy published in the directory and
    // finalization fixed: the calls of its fast paths, which are the remote TLB flush's (fast path
    // 1) or none.
    fn fast_call(&self, code: u16) -> bool {
        FAST_PATHS.iter().any(|path| {
            self.calls & u64::from(path.bit.0) != 0 && path.hypercalls.iter().any(|c| c.0 == code)
        })
    }

    fn xmm(&self) -> [u128; 6] {
        // The CPU holds the VP's XMM registers between `enter` and `leave`, and hv uses no XSAVE
        // state of its own, so XSAVEC of SSE's component (bit 1) saves them: their bytes at 160,
        // or none, which leaves them zeros, SSE's initial configuration, where XSTATE_BV says so.
        #[repr(C, align(64))]
        struct Sse([u8; 576]);
        const SSE: u64 = 1 << 1;
        let mut area = Sse([0; 576]);
        let xcr0 = cpu::xgetbv();
        // SAFETY: XCR0 with SSE's component is one that XSETBV takes for a value that it took,
        // whose x87 bit is set, and that the CPU supports (`world::xsave_areas` checks that the
        // CPUs manage SSE through XSAVE); setting it back to the VP's XCR0 keeps the registers, as
        // `enter`'s does after its XRSTOR. The area is 64-byte aligned, this CPU's own, and
        // fits SSE's component in the compacted format: the legacy region and the header, 576
        // bytes, since the RFBM holds no component from 2 up.
        unsafe {
            if xcr0 & SSE == 0 {
                cpu::xsetbv(xcr0 | SSE);
            }
            cpu::xsavec(area.0.as_mut_ptr(), SSE);
            if xcr0 & SSE == 0 {
                cpu::xsetbv(xcr0);
            }
        }
        core::array::from_fn(|k| {
            u128::from_le_bytes(core::array::from_fn(|b| area.0[160 + 16 * k + b]))
        })
    }

    fn read_input(&mut self, gpa: u64, len: u64, input: &mut [u8; 4096]) -> bool {
        // hv-vp's `call::input_span` keeps the input within one page; a span that isn't reads
        // nothing.
        if len > PAGE_SIZE - gpa % PAGE_SIZE {
            return false;
        }
        let root = self.nested_root;
        // As `spurious`' walk, which this never runs within: the CPU holds its shootdown refresh
        // back (`shootdown::withheld`), so the table and the frame that the walk finds stay the
        // child's until the copy ends (`world::fetch`).
        shootdown::withheld(|| {
            // SAFETY: the walk reads only the child's nested tables, from their root, and it
            // ends, with the copy, within `withheld`, before the CPU refreshes its shootdown
            // generation.
            let load = unsafe { space::direct_load() };
            let Some((pa, attrs)) = ept::lookup_in::<K::Nested, _>(&load, root, gpa).0 else {
                return false;
            };
            let write_back = matches!(K::Nested::memtype_of(attrs), Some(MemType::WriteBack));
            if !K::Nested::rights_of(attrs).read
                || !write_back
                || frame_kind(pa / PAGE_SIZE) != Some(Kind::Ram)
            {
                return false;
            }
            let from = memory::virt(pa).cast_const();
            for (k, byte) in input.iter_mut().take(len as usize).enumerate() {
                // SAFETY: the input is within `gpa`'s page, as checked above, which a page maps at
                // the same offset in `pa`'s frame: the root's RAM, which hv's direct map covers,
                // as `world::fetch` reads it. The child or the root may write it meanwhile, so
                // each byte is loaded once, volatile.
                *byte = unsafe { from.add(k).read_volatile() };
            }
            true
        })
    }

    fn features(&self) -> Features {
        // The features of the CPUID leaves that the directory recorded, which every CPU shares.
        *Paging::new::<K::Block, Frames<K>>().features()
    }

    fn xsetbv(&mut self, xcr0: u64, _: &mut Tracked<Held>) {
        // SAFETY: XSETBV takes the value, which enables x87 and only the components that a child
        // may use and that the CPU supports: CPUID.(0Dh, 0):EAX, which every CPU that runs children
        // shares (`world::xsave_same`) and which `world::xsave_areas` checked enables x87 and SSE.
        // The VP's area holds every component that it enables.
        unsafe { cpu::xsetbv(xcr0) };
    }

    fn clear_xss(&mut self, _: &mut Tracked<Held>) {
        // SAFETY: the CPU takes 0 in IA32_XSS, the VP's while it runs.
        unsafe { msr::write(IA32_XSS, 0) };
    }

    fn has_ibpb(&self) -> bool {
        mitigation::has_ibpb()
    }

    fn ibpb(&mut self, _: &mut Tracked<Calls>) {
        mitigation::ibpb();
    }
}

/// A message of type `kind` with payload `payload`.
fn message<T>(kind: MessageType, payload: T) -> Message {
    const { assert!(size_of::<T>() <= PAYLOAD_SIZE) };
    let mut m = Message {
        header: MessageHeader {
            kind,
            payload_size: size_of::<T>() as u8,
            flags: 0,
            reserved: 0,
            id: 0,
        },
        payload: [0; PAYLOAD_SIZE],
    };
    // SAFETY: the payload has room for a `T`, and the write needs no alignment.
    unsafe { m.payload.as_mut_ptr().cast::<T>().write_unaligned(payload) };
    m
}

/// The access type of an access with rights `access`.
fn access_of(access: Rights) -> AccessType {
    if access.execute {
        AccessType::EXECUTE
    } else if access.write {
        AccessType::WRITE
    } else {
        AccessType::READ
    }
}

/// The event that a run page's injection field `value` asks hv to inject, if it's valid: none for
/// 0, an external interrupt with a vector from 16 to 255, or an NMI.
fn injection_of(value: u64) -> Option<Option<Injection>> {
    let vector = (value >> PendingInterruption::VECTOR_SHIFT) as u16;
    let asks = |kind: u8| {
        value
            == PendingInterruption::PENDING
                | (u64::from(kind) << PendingInterruption::TYPE_SHIFT)
                | (u64::from(vector) << PendingInterruption::VECTOR_SHIFT)
    };
    if value == 0 {
        Some(None)
    } else if asks(PendingInterruption::EXTERNAL_INTERRUPT) && (16..=255).contains(&vector) {
        Some(Some(Injection::Interrupt {
            vector: vector as u8,
        }))
    } else if asks(PendingInterruption::NMI) && vector == 2 {
        Some(Some(Injection::Nmi))
    } else {
        None
    }
}

/// The fields of register page `page` that `dirty` marks, read once each, as the register names and
/// values that SetVpRegisters would take, in the page's order, with no event yet.
///
/// # Safety
///
/// `page` is the VP's register page, which hv's direct map reaches.
unsafe fn read_dirty(page: *const RegisterPage, dirty: u32) -> Inputs {
    let mut fields = [(0, 0); MAX_FIELDS];
    let mut n = 0;
    let mut add = |name: RegisterName, k: usize, value: u128| {
        fields[n] = (name.0 + k as u32, value);
        n += 1;
    };
    // SAFETY: as the caller guarantees; each field is read once.
    unsafe {
        if dirty & RegisterPage::DIRTY_GENERAL_PURPOSE != 0 {
            let gp = addr_of!((*page).gp).read_volatile();
            for (k, value) in gp.into_iter().enumerate() {
                add(RegisterName::RAX, k, u128::from(value));
            }
        }
        if dirty & RegisterPage::DIRTY_INSTRUCTION_POINTER != 0 {
            let rip = addr_of!((*page).rip).read_volatile();
            add(RegisterName::RIP, 0, u128::from(rip));
        }
        if dirty & RegisterPage::DIRTY_FLAGS != 0 {
            let rflags = addr_of!((*page).rflags).read_volatile();
            add(RegisterName::RFLAGS, 0, u128::from(rflags));
        }
        if dirty & RegisterPage::DIRTY_XMM != 0 {
            let xmm = addr_of!((*page).xmm).read_volatile();
            for (k, value) in xmm.into_iter().enumerate() {
                add(RegisterName::XMM0, k, value);
            }
        }
        if dirty & RegisterPage::DIRTY_SEGMENTS != 0 {
            let segments = addr_of!((*page).segments).read_volatile();
            for (k, s) in segments.into_iter().enumerate() {
                let value = u128::from(s.base)
                    | (u128::from(s.limit) << 64)
                    | (u128::from(s.selector) << 96)
                    | (u128::from(s.attributes) << 112);
                add(RegisterName::ES, k, value);
            }
        }
    }
    Inputs {
        fields,
        len: n,
        event: None,
    }
}
