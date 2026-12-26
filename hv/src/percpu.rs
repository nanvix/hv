// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Per-CPU data. Each CPU's GS base holds the address of its [`PerCpu`], which stays in place for
//! good. VM exits load the GS base from the VMCS's host-state area, so hv's VMCSs must hold the
//! same address there.
//!
//! The bootstrap processor lists the CPUs once, before it starts the others: itself first, then
//! the MADT's other enabled processors that run root vCPUs with SMT off, then the SMT siblings,
//! which run root vCPUs too with SMT on, each group in the MADT's order. A CPU's index is its place
//! in the list, so root vCPU *i* runs on CPU *i*.

use core::cell::UnsafeCell;
use core::slice;
use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};

use hv_intrinsics::hardware::machine::{Aps, Core, Handle};
use hv_intrinsics::{cpu, msr};
use hv_smp::mailbox::Mailbox;
use hv_smp::topology::{self, Leaves, Level, UnknownTopology};
use hv_svm::processor::Runner;
use vstd::prelude::Ghost;

use crate::gdt::{self, CpuTables};
use crate::log::error;
use crate::stacks;
use crate::svm::Wiring;

/// IA32_GS_BASE (SDM Vol. 4 Table 2-2).
const GS_BASE_MSR: u32 = 0xc000_0101;

/// The most CPUs that hv runs on: `hv_smp::topology`'s list has room for them. hv refuses to start
/// where the firmware lists more processors.
pub use hv_smp::topology::MAX_CPUS;

/// What a CPU does for the root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// It runs a root vCPU: it's the bootstrap processor, or the first hardware thread of
    /// another core, or, with SMT on, any CPU.
    Root,
    /// It's parked in hv for good: another hardware thread of a core, since SMT is off, or any CPU
    /// but the bootstrap processor where CPUID doesn't give the topology.
    Sibling,
}

/// The data of one CPU.
#[repr(C)]
pub struct PerCpu {
    /// The CPU's index: 0 for the bootstrap processor.
    pub index: u32,
    /// The CPU's x2APIC ID.
    pub apic_id: u32,
    /// What the CPU does for the root.
    pub role: Role,
    /// Whether the CPU runs hv and serves its mailbox.
    pub online: AtomicBool,
    /// Whether a kick, an NMI that another CPU sent, is in flight to the CPU: the sender sets it,
    /// and the CPU consumes it when it takes an NMI (`smp`).
    pub kick: AtomicBool,
    /// Whether hv's NMI handler asks the CPU's SVM processor for a flush of every guest ASID: the
    /// handler sets it, and the processor takes it with GIF clear before its next VMRUN takes an
    /// ASID (`hv_svm::cpu::Cpu::take_flush_request`), which then flushes every ASID.
    pub flush_asids: AtomicBool,
    /// Whether the CPU is between the flag and the NMI of a kick that it sends (`smp::kick`), where
    /// its NMI handler doesn't wait for another CPU (`smi`). Only the CPU itself touches it.
    pub kicking: AtomicBool,
    /// What an access of the root's to the SMI command port asks of the CPU's NMI handler (`smi`).
    pub smi: AtomicU32,
    /// Whether the CPU runs hv's NMI handler, which may have interrupted any of hv's code, a lock's
    /// holder included. Only the CPU itself touches it.
    pub in_nmi: AtomicBool,
    /// Whether the CPU has stopped for good, because another CPU reports a fatal error (`stop`).
    /// Only the CPU itself sets it, right before it halts.
    pub stopped: AtomicBool,
    /// The TSC when the CPU entered hv to handle a partition's exit, or 0 while it runs a
    /// partition or doesn't run one (`watchdog`).
    pub in_hv_since: AtomicU64,
    /// Whether the watchdog asks the CPU to report where it is and stop hv, from the NMI that it
    /// then sends it.
    pub report: AtomicBool,
    /// The TSC when the CPU last checked the others (`watchdog`). Only the CPU itself touches it.
    pub checked: AtomicU64,
    /// For each other CPU, at its index, the stamp that this CPU's watchdog checks last saw in its
    /// `in_hv_since`. Only the CPU itself touches it.
    pub seen: [AtomicU64; MAX_CPUS],
    /// For each other CPU, at its index, this CPU's TSC when its checks first saw that stamp: they
    /// time a stay in hv on this CPU's TSC alone. Only the CPU itself touches it.
    pub seen_at: [AtomicU64; MAX_CPUS],
    /// The mailbox that other CPUs post their requests to.
    pub mailbox: Mailbox,
    /// The CPU's hold on the hardware, through which it executes the VM instructions that change
    /// what it counts on (`hv_intrinsics::hardware::machine::Core`), until its VMX or SVM state
    /// takes it (`take_core`). The bootstrap processor's comes from `machine::start`
    /// (`install_bsp`), and each AP's from the APs' holds (`list`), before the CPU runs. Only the
    /// CPU itself takes it, or puts it back, before it comes online.
    core: UnsafeCell<Option<Core>>,
    /// The CPU in VMX root operation, once it's there (`vmx::start`). Only the CPU itself sets it,
    /// once, before it comes online, and so before another CPU reads it. Only the CPU itself
    /// changes it, once the bootstrap processor has published the capabilities that the CPUs share
    /// (`vmx::share`).
    vmx: UnsafeCell<Option<hv_vmx::cpu::Cpu>>,
    /// The CPU with SVM enabled, once it is (`svm::start`). Only the CPU itself sets it, once,
    /// before it comes online, and so before another CPU reads it. Only the CPU itself changes it,
    /// once the bootstrap processor has read every CPU's (`svm::share`): it takes it for its
    /// processor (`svm::processor`), and hv's child smoke test takes it for runners of the test's
    /// own before that, and puts it back (`take_svm`, `restore_svm`).
    svm: UnsafeCell<Option<hv_svm::cpu::Cpu>>,
    /// The CPU's processor for guest runs under SVM, built from its SVM state, which it then holds,
    /// once the CPU's root vCPU first asks for it (`svm::processor`). Only the CPU itself sets and
    /// reaches it.
    #[allow(
        dead_code,
        reason = "the root's SVM instance builds each CPU's processor through `svm::processor`"
    )]
    runner: UnsafeCell<Option<Runner<Wiring>>>,
    /// The CPU's descriptor tables, which only the CPU itself touches.
    tables: UnsafeCell<CpuTables>,
}

// SAFETY: once listed, a CPU's data changes only through its atomics and its mailbox, through its
// tables, which only that CPU uses, through its hold on the hardware, which only that CPU takes or
// puts back, before it comes online, through its VMX state, which it sets once before another CPU
// reads it and changes only once no other CPU reads it, through its SVM state, which it sets once
// before another CPU reads it and changes only once no other CPU reads it, and through its SVM
// processor, which only that CPU uses.
unsafe impl Sync for PerCpu {}

impl PerCpu {
    /// The data of a CPU that isn't listed. It's all zeros, so a static of it lives in `.bss`.
    const fn new() -> Self {
        Self {
            index: 0,
            apic_id: 0,
            role: Role::Root,
            online: AtomicBool::new(false),
            kick: AtomicBool::new(false),
            flush_asids: AtomicBool::new(false),
            kicking: AtomicBool::new(false),
            smi: AtomicU32::new(0),
            in_nmi: AtomicBool::new(false),
            stopped: AtomicBool::new(false),
            in_hv_since: AtomicU64::new(0),
            report: AtomicBool::new(false),
            checked: AtomicU64::new(0),
            seen: [const { AtomicU64::new(0) }; MAX_CPUS],
            seen_at: [const { AtomicU64::new(0) }; MAX_CPUS],
            mailbox: Mailbox::new(),
            core: UnsafeCell::new(None),
            vmx: UnsafeCell::new(None),
            svm: UnsafeCell::new(None),
            runner: UnsafeCell::new(None),
            tables: UnsafeCell::new(CpuTables::new()),
        }
    }

    /// Takes the CPU's hold on the hardware (`hv_intrinsics::hardware::machine::Core`), for its VMX
    /// or SVM state to keep, unless it's taken.
    ///
    /// # Safety
    ///
    /// The CPU that this data belongs to runs this, before it comes online: no other CPU reaches
    /// the hold.
    #[allow(dead_code, reason = "VMX's and SVM's starts are to take the hold")]
    pub unsafe fn take_core(&self) -> Option<Core> {
        // SAFETY: as the caller guarantees, only this CPU reaches its hold now.
        unsafe { (*self.core.get()).take() }
    }

    /// Puts back the CPU's hold on the hardware, `core`, which `take_core` took, where its VMX or
    /// SVM state didn't keep it.
    ///
    /// # Safety
    ///
    /// As for `take_core`, and `core` is the hold that the CPU took.
    #[allow(
        dead_code,
        reason = "VMX's and SVM's starts give the hold back where they don't keep it"
    )]
    pub unsafe fn put_core(&self, core: Core) {
        // SAFETY: as the caller guarantees, only this CPU reaches its hold now.
        unsafe { *self.core.get() = Some(core) };
    }

    /// The CPU in VMX root operation, if it entered it.
    ///
    /// # Safety
    ///
    /// The CPU that this data belongs to runs this, and holds no mutable reference to its VMX
    /// state (`vmx_mut`); or another CPU does, once it has seen the CPU online and before the
    /// bootstrap processor publishes the capabilities that the CPUs share (`vmx::share`): every CPU
    /// sets its VMX state before it comes online.
    pub unsafe fn vmx(&self) -> Option<&hv_vmx::cpu::Cpu> {
        // SAFETY: as the caller guarantees, nothing writes the state while the reference lives: the
        // CPU has set it, if ever, before this, and changes it only through `vmx_mut`, which the
        // caller's contract rules out meanwhile.
        unsafe { (*self.vmx.get()).as_ref() }
    }

    /// The CPU in VMX root operation, if it entered it, for the CPU itself to run guests on.
    ///
    /// # Safety
    ///
    /// The CPU that this data belongs to runs this, before it comes online or once the bootstrap
    /// processor has published the shared capabilities (`vmx::shared`), and holds no other
    /// reference to its VMX state.
    #[allow(
        clippy::mut_from_ref,
        reason = "the state is in an UnsafeCell, which no other CPU reads then"
    )]
    pub unsafe fn vmx_mut(&self) -> Option<&mut hv_vmx::cpu::Cpu> {
        // SAFETY: as the caller guarantees, nothing else reads or writes the state meanwhile.
        unsafe { (*self.vmx.get()).as_mut() }
    }

    /// Records that the CPU is in VMX root operation as `vmx`.
    ///
    /// # Safety
    ///
    /// The CPU that this data belongs to runs this, once, before it comes online, and so before
    /// another CPU reads its VMX state.
    pub unsafe fn set_vmx(&self, vmx: hv_vmx::cpu::Cpu) {
        // SAFETY: no other CPU reads the state yet.
        unsafe { *self.vmx.get() = Some(vmx) };
    }

    /// The CPU with SVM enabled, if it enabled it.
    ///
    /// # Safety
    ///
    /// The CPU that this data belongs to runs this, while it holds no reference from `svm_mut`; or
    /// another CPU does, once it has seen the CPU online and before the bootstrap processor's
    /// `svm::share` returns: every CPU sets its SVM state before it comes online, and changes it
    /// only after `svm::share`, through `svm_mut`, `take_svm`, and `restore_svm`.
    pub unsafe fn svm(&self) -> Option<&hv_svm::cpu::Cpu> {
        // SAFETY: as the caller guarantees, nothing writes the state while the reference lives: the
        // CPU set it, if ever, before this, and changes it only through `svm_mut`, `take_svm`, and
        // `restore_svm`, which the caller rules out meanwhile.
        unsafe { (*self.svm.get()).as_ref() }
    }

    /// Records that the CPU has SVM enabled as `svm`.
    ///
    /// # Safety
    ///
    /// The CPU that this data belongs to runs this, once, before it comes online, and so before
    /// another CPU reads its SVM state.
    pub unsafe fn set_svm(&self, svm: hv_svm::cpu::Cpu) {
        // SAFETY: no other CPU reads the state yet.
        unsafe { *self.svm.get() = Some(svm) };
    }

    /// The CPU with SVM enabled, if it enabled it, to change: to hand it its mitigations
    /// (`mitigation::apply_svm`).
    ///
    /// # Safety
    ///
    /// The CPU that this data belongs to runs this, once the bootstrap processor's `svm::share` has
    /// read every CPU's SVM state, and holds no other reference to it: no other CPU reads it then.
    #[allow(
        dead_code,
        reason = "the SVM root's run is to call it before the root's first VMRUN on each CPU"
    )]
    #[allow(
        clippy::mut_from_ref,
        reason = "the state is in an UnsafeCell, which no other CPU reads then"
    )]
    pub unsafe fn svm_mut(&self) -> Option<&mut hv_svm::cpu::Cpu> {
        // SAFETY: as the caller guarantees, only this CPU reaches its SVM state now, through this
        // reference alone.
        unsafe { (*self.svm.get()).as_mut() }
    }

    /// Takes the CPU's SVM state, to build its processor for guest runs from (`svm::processor`), or
    /// in hv's child smoke test, a runner of the test's own, which gives it back (`restore_svm`).
    ///
    /// # Safety
    ///
    /// The CPU that this data belongs to runs this, once the bootstrap processor's `svm::share` has
    /// read every CPU's SVM state, and holds no reference to it: no other CPU reads it then.
    #[allow(
        dead_code,
        reason = "the root's SVM instance builds each CPU's processor through `svm::processor`"
    )]
    pub unsafe fn take_svm(&self) -> Option<hv_svm::cpu::Cpu> {
        // SAFETY: as the caller guarantees, only this CPU reaches its SVM state now.
        unsafe { (*self.svm.get()).take() }
    }

    /// Puts back the CPU's SVM state, `svm`, which hv's child smoke test took for a runner of its
    /// own (`take_svm`) and took back from it (`hv_svm::processor::Runner::into_cpu`).
    ///
    /// # Safety
    ///
    /// The CPU that this data belongs to runs this, once the bootstrap processor's `svm::share` has
    /// read every CPU's SVM state, and before the CPU builds its processor (`svm::processor`).
    /// `svm` is the state that its last `take_svm` took, and the CPU holds no reference to its
    /// state: no other CPU reads it then.
    #[cfg(feature = "test-child")]
    pub unsafe fn restore_svm(&self, svm: hv_svm::cpu::Cpu) {
        // SAFETY: as the caller guarantees, only this CPU reaches its SVM state now.
        unsafe { *self.svm.get() = Some(svm) };
    }

    /// Records the CPU's processor for guest runs under SVM, `runner`.
    ///
    /// # Safety
    ///
    /// The CPU that this data belongs to runs this, and holds no reference to its processor.
    #[allow(
        dead_code,
        reason = "the root's SVM instance builds each CPU's processor through `svm::processor`"
    )]
    pub unsafe fn set_runner(&self, runner: Runner<Wiring>) {
        // SAFETY: as the caller guarantees, nothing else reaches the processor meanwhile.
        unsafe { *self.runner.get() = Some(runner) };
    }

    /// The CPU's processor for guest runs under SVM, if it has one.
    ///
    /// # Safety
    ///
    /// The CPU that this data belongs to runs this, and holds no other reference to its processor.
    #[allow(
        dead_code,
        reason = "the root's SVM instance builds each CPU's processor through `svm::processor`"
    )]
    #[allow(
        clippy::mut_from_ref,
        reason = "the processor is in an UnsafeCell, which no other CPU reaches"
    )]
    pub unsafe fn runner_mut(&self) -> Option<&mut Runner<Wiring>> {
        // SAFETY: as the caller guarantees, only this reference reaches the processor.
        unsafe { (*self.runner.get()).as_mut() }
    }

    /// The linear address of the CPU's GDT. Any CPU may ask, even while the CPU loads its tables:
    /// no reference to them is made.
    pub fn gdt_base(&self) -> u64 {
        CpuTables::gdt_base(self.tables.get())
    }

    /// The linear address of the CPU's TSS, as [`Self::gdt_base`].
    pub fn tss_base(&self) -> u64 {
        CpuTables::tss_base(self.tables.get())
    }
}

/// Every CPU's data, by index. The first `COUNT` entries are the listed CPUs.
static mut CPUS: [PerCpu; MAX_CPUS] = [const { PerCpu::new() }; MAX_CPUS];
static COUNT: AtomicUsize = AtomicUsize::new(0);

/// A handle on hv's hold on the hardware (`hv_intrinsics::hardware::machine::Handle`), which
/// [`install_bsp`] sets once, before any other CPU runs.
struct Machine(UnsafeCell<Option<Handle>>);

// SAFETY: only the bootstrap processor writes it, once, in `install_bsp`, before another CPU runs
// and before anything reads it.
unsafe impl Sync for Machine {}

static MACHINE: Machine = Machine(UnsafeCell::new(None));

/// A handle on hv's hold on the hardware, for the code that runs on any CPU without the CPU's
/// `Core`, such as the NMI handler's INVEPT (`shootdown`).
#[allow(dead_code, reason = "the VM instructions' callers are to use it")]
pub fn handle() -> Handle {
    // SAFETY: `install_bsp` set it before anything else ran, and nothing writes it again.
    let handle = unsafe { *MACHINE.0.get() };
    handle.expect("install_bsp sets the handle before anything runs")
}

/// The listed CPUs, by index.
pub fn cpus() -> &'static [PerCpu] {
    let count = COUNT.load(Ordering::Acquire);
    // SAFETY: the listed entries don't change once `COUNT` covers them, apart from what `Sync`
    // allows.
    unsafe { slice::from_raw_parts(&raw const CPUS as *const PerCpu, count) }
}

/// Lists the bootstrap processor, which runs this code, as CPU 0, with its hold on the hardware,
/// `core`, and installs its data, and the handle on the hardware ([`handle`]).
///
/// # Safety
///
/// Only the bootstrap processor runs, and it calls this once, first, with the hold that
/// `machine::start` gave it.
pub unsafe fn install_bsp(core: Core) {
    // SAFETY: nothing reads the handle yet.
    unsafe { *MACHINE.0.get() = Some(core.handle()) };
    let cpus = &raw mut CPUS;
    // SAFETY: nothing else references the table yet.
    let bsp = unsafe { &raw mut (*cpus)[0] };
    // SAFETY: as above.
    unsafe {
        (*bsp).apic_id = apic_id();
        (*bsp).core = UnsafeCell::new(Some(core));
    }
    COUNT.store(1, Ordering::Release);
    // SAFETY: the entry stays in place for good, and the caller guarantees that this is its CPU.
    // The static IST stacks serve until hv's page tables map the CPU's own.
    unsafe { install(&*bsp, stacks::boot_ist()) };
}

/// Moves the IST of the bootstrap processor, which runs this code, onto its own stacks.
///
/// # Safety
///
/// The bootstrap processor calls this once it runs on hv's page tables, which map the stacks.
pub unsafe fn adopt_stacks() {
    let cpu = current();
    // SAFETY: the tables are this CPU's, and the caller guarantees that the stacks are mapped.
    unsafe { gdt::set_ist(cpu.tables.get(), stacks::ist(cpu.index)) };
}

/// Lists `processors`, the MADT's enabled ones by x2APIC ID, after the bootstrap processor, each
/// once and at most [`MAX_CPUS`] in all, with their roles, where `smt` says whether `hv.toml` turns
/// SMT on: SMT is on only where CPUID also gives the SMT level (`hv_smp::topology::smt_on`), and
/// `hv_smp::topology::list` and `hv_smp::topology::runs_root_smt` decide. Each listed AP takes its
/// hold on the hardware from `aps`. Returns how many more processors there were, and whether SMT
/// is on.
///
/// # Safety
///
/// The bootstrap processor calls this once, after [`install_bsp`] and before it starts any AP,
/// with the APs' holds that `machine::start` gave it.
pub unsafe fn list(processors: &[u32], smt: bool, aps: &mut Aps) -> (usize, bool) {
    let (bsp, bits) = (apic_id(), thread_bits());
    if let Err(why) = bits {
        error!("{why}");
    }
    let bits = bits.ok();
    let smt = topology::smt_on(smt, bits);
    let mut ids = [0; MAX_CPUS];
    let (count, more) = topology::list(processors, bsp, bits, &mut ids);
    let cpus = &raw mut CPUS;
    // The bootstrap processor is already CPU 0, as `install_bsp` listed it.
    for (index, &id) in ids.iter().enumerate().take(count).skip(1) {
        // SAFETY: nothing references the entries past the listed ones.
        unsafe {
            let cpu = &raw mut (*cpus)[index];
            (*cpu).index = index as u32;
            (*cpu).apic_id = id;
            (*cpu).role = role(id, bsp, bits, smt);
            // The hold of the processor whose x2APIC ID is `id`, which the ghost CPU names: hv
            // lists each once, and not the bootstrap processor (docs/TRUSTED.md, "The machine").
            (*cpu).core = UnsafeCell::new(Some(aps.take(Ghost::assume_new())));
        }
    }
    COUNT.store(count, Ordering::Release);
    (more, smt)
}

/// The role of the CPU whose x2APIC ID is `id`, where the bootstrap processor's is `bsp`, the low
/// `bits` bits, if CPUID gives them, number a core's threads, and `smt` says whether SMT is on:
/// `hv_smp::topology` decides, and proves that with SMT off, no two CPUs that may be threads of one
/// core both run a root vCPU.
fn role(id: u32, bsp: u32, bits: Option<u32>, smt: bool) -> Role {
    if topology::runs_root_smt(id, bsp, bits, smt) {
        Role::Root
    } else {
        Role::Sibling
    }
}

/// Makes `cpu` the data of the CPU that runs this code: loads its descriptor tables, with the
/// stacks whose tops are `ist` as its IST stacks, then points the GS base at it.
///
/// # Safety
///
/// `cpu` is listed for the CPU that runs this code, which calls this once; the stacks stay mapped
/// until it replaces them, and only this CPU uses them.
pub unsafe fn install(cpu: &'static PerCpu, ist: [u64; 3]) {
    // SAFETY: the tables stay in place for good, and the caller guarantees that only this CPU
    // uses them and the stacks.
    unsafe { gdt::load(cpu.tables.get(), ist) };
    // SAFETY: IA32_GS_BASE exists on every x86-64 processor. The write points the GS base at this
    // CPU's data, as the code after it expects, after loading the segments, which may have
    // cleared it.
    unsafe { msr::write(GS_BASE_MSR, cpu as *const PerCpu as u64) };
}

/// The data of the CPU that runs this code. hv's entry paths (`main`, and the APs' entry) run
/// [`install`] on each CPU before anything on it calls this.
pub fn current() -> &'static PerCpu {
    // SAFETY: reading IA32_GS_BASE has no side effect.
    let base = unsafe { msr::read(GS_BASE_MSR) };
    // SAFETY: `install` pointed the GS base at this CPU's data, which stays in place for good, and
    // every CPU runs `install` before anything calls this. The CPU writes its descriptor tables
    // while references to its data are live, so the tables sit in an `UnsafeCell`, which these
    // references don't cover.
    unsafe { &*(base as *const PerCpu) }
}

/// The x2APIC ID of the processor that runs this code: `hv_smp::topology` decodes CPUID leaf 0x0B,
/// or leaf 1 where leaf 0x0B doesn't exist. A leaf above CPUID's maximum leaf returns another
/// leaf's registers, which the decoding ignores.
fn apic_id() -> u32 {
    let (max, level) = (cpu::cpuid(0, 0).eax, cpu::cpuid(0xb, 0));
    topology::apic_id_from_cpuid(max, level.ebx, level.edx, cpu::cpuid(1, 0).ebx)
}

/// The low x2APIC ID bits that number a core's hardware threads, if CPUID's topology leaves give
/// them, or why they don't: `hv_smp::topology` decides from the leaves that this reads. A leaf
/// above its maximum leaf returns another leaf's registers, which the decision ignores.
fn thread_bits() -> Result<u32, UnknownTopology> {
    let level = |leaf| {
        let registers = cpu::cpuid(leaf, 0);
        Level {
            eax: registers.eax,
            ebx: registers.ebx,
            ecx: registers.ecx,
        }
    };
    topology::thread_bits_from_cpuid(&Leaves {
        max_basic: cpu::cpuid(0, 0).eax,
        max_extended: cpu::cpuid(0x8000_0000, 0).eax,
        leaf_0b: level(0xb),
        leaf_1f: level(0x1f),
        leaf_8000_0026: level(0x8000_0026),
    })
}
