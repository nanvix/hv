// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! INIT and SIPI at the root's vCPUs (docs/architecture/boot.md, "AP start"), around hv-vp's
//! verified INIT/SIPI state machine and ICR emulation. Each CPU has a latch of the signals for
//! its root vCPU. The ICR emulation latches INIT and SIPI for their targets, recalls their root
//! vCPUs (`root::recall`), and kicks every other CPU among them with `ROOT_SIGNAL`, which its
//! mailbox only acks. A target applies its latch before it enters its root vCPU again, or in its
//! parked loop, where it spins until the latch holds signals (`root::run`).

use core::sync::atomic::Ordering;

use hv_intrinsics::cpu;
use hv_partition::root::cpus::RootCpus;
use hv_smp::x2apic;
use hv_virt::signal::ApSignal;
use hv_vp::icr::Sink;
use hv_vp::signal::latch::{Latch, Wait};

use crate::percpu::{self, MAX_CPUS, PerCpu, Role};
use crate::{apic, root, smp};

/// Each CPU's latch of the INIT and SIPI signals for its root vCPU, by CPU index.
static LATCHES: [Latch; MAX_CPUS] = [const { Latch::new() }; MAX_CPUS];

/// The latch of `cpu`'s root vCPU.
pub fn latch(cpu: &PerCpu) -> &'static Latch {
    &LATCHES[cpu.index as usize]
}

/// The x2APIC IDs of the root's vCPUs by CPU index, written to `ids`: `None` for the SMT
/// siblings, which run none, and for a root CPU that didn't come online, which runs none either.
/// INIT and SIPI to such a CPU's ID start nothing, as for a sibling, and the root gives up on it as
/// on a CPU that fails to start; hv never kicks a CPU that can't ack. hv calls this after it
/// started the APs; an AP that comes online only later, after `ap::start` gave up on it, stays out
/// of the table. `RootCpus` checks what the ICR emulation needs of the IDs, distinct IDs and no
/// broadcast one, which hv's CPU list guarantees.
pub fn root_cpus(ids: &mut [Option<u32>; MAX_CPUS]) -> RootCpus<'_> {
    let cpus = percpu::cpus();
    for cpu in cpus {
        let runs = cpu.role == Role::Root && cpu.online.load(Ordering::Acquire);
        ids[cpu.index as usize] = runs.then_some(cpu.apic_id);
    }
    RootCpus::new(&ids[..cpus.len()]).expect("the root's vCPUs have distinct x2APIC IDs")
}

/// The sink of hv's emulation of an ICR write by the root vCPU of CPU `sender`.
pub struct Icr {
    pub sender: usize,
}

impl Sink for Icr {
    fn send(&mut self, icr: u64) {
        apic::send(x2apic::Icr(icr));
    }

    fn init(&mut self, cpu: usize) {
        self.signal(cpu, ApSignal::Init);
    }

    fn sipi(&mut self, cpu: usize, vector: u8) {
        self.signal(cpu, ApSignal::Sipi { vector });
    }
}

impl Icr {
    /// Latches `signal` for the root vCPU of CPU `cpu`, recalls that vCPU, and kicks its CPU,
    /// unless it's the sender's, which applies its latch before it enters its root vCPU again. The
    /// latch comes first, so the target finds the signal once the recall or the kick's request
    /// reaches it.
    fn signal(&self, cpu: usize, signal: ApSignal) {
        let target = &percpu::cpus()[cpu];
        latch(target).signal(signal);
        root::recall(target);
        if cpu != self.sender {
            smp::send(target, smp::kind::ROOT_SIGNAL);
        }
    }
}

/// How a parked CPU waits for signals: it spins until its latch holds some, and serves its
/// mailbox from the NMIs that kick it. A halt would miss a kick that lands between the check and
/// the HLT, after which the sender, acked, doesn't kick again.
pub struct Spin;

impl Wait for Spin {
    fn wait(&self, latch: &Latch) {
        while latch.is_empty() {
            cpu::pause();
        }
    }
}
<<<<<<< HEAD
||||||| merged common ancestors

/// A root vCPU's guest state in memory, for a CPU that has no VMCS for it yet. Nothing runs the
/// vCPU, so no event is delivered into it, and it has no intercepts, filter, CR ownership, timer,
/// or translation.
struct Staged {
    regs: [u64; SLOTS],
    activity: Activity,
    blocking: (bool, bool),
}

/// The registers that `Staged` holds, one slot each.
const SLOTS: usize = 71;

/// RFLAGS.IF.
const RFLAGS_IF: u64 = 1 << 9;

/// Where `Staged` holds register `r`.
fn slot(r: Reg) -> usize {
    match r {
        Reg::Gpr(n) => usize::from(n % 16),
        Reg::Rip => 16,
        Reg::Rflags => 17,
        Reg::Cr0 => 18,
        Reg::Cr2 => 19,
        Reg::Cr3 => 20,
        Reg::Cr4 => 21,
        Reg::Dr(n) => 22 + usize::from(n % 4),
        Reg::Dr6 => 26,
        Reg::Dr7 => 27,
        Reg::Efer => 28,
        Reg::Pat => 29,
        Reg::DebugCtl => 30,
        Reg::SysenterCs => 31,
        Reg::SysenterEsp => 32,
        Reg::SysenterEip => 33,
        Reg::Selector(s) => 34 + s as usize,
        Reg::Base(s) => 42 + s as usize,
        Reg::Limit(s) => 50 + s as usize,
        Reg::Attributes(s) => 58 + s as usize,
        Reg::GdtrBase => 66,
        Reg::GdtrLimit => 67,
        Reg::IdtrBase => 68,
        Reg::IdtrLimit => 69,
        Reg::PendingDebug => 70,
    }
}

impl Staged {
    const fn new() -> Staged {
        Staged {
            regs: [0; SLOTS],
            activity: Activity::Active,
            blocking: (false, false),
        }
    }
}

impl ControlBlock for Staged {
    type Filter = ();

    fn reg(&self, r: Reg) -> u64 {
        self.regs[slot(r)]
    }

    fn set_reg(&mut self, r: Reg, v: u64) {
        self.regs[slot(r)] = v;
    }

    fn activity(&self) -> Activity {
        self.activity
    }

    fn set_activity(&mut self, a: Activity) {
        self.activity = a;
    }

    fn interruptibility(&self) -> Interruptibility {
        let (shadow, nmi_blocked) = self.blocking;
        Interruptibility {
            interrupt_flag: self.reg(Reg::Rflags) & RFLAGS_IF != 0,
            shadow,
            nmi_blocked,
        }
    }

    fn set_blocking(&mut self, shadow: bool, nmi_blocked: bool) {
        self.blocking = (shadow, nmi_blocked);
    }

    fn set_plan(&mut self, _: Plan) {}

    fn set_intercepts(&mut self, _: Intercepts) {}

    fn set_filter(&mut self, _: &()) {}

    fn set_cr_ownership(&mut self, _: Owned, _: Owned) {}

    fn set_timer(&mut self, _: Option<u64>) {}

    fn set_translation(&mut self, _: u64, _: u64) {}
}

/// Where each CPU's root vCPU last started: `STARTED` with its CS selector, or 0 before its first
/// start.
static STARTS: [AtomicU64; MAX_CPUS] = [const { AtomicU64::new(0) }; MAX_CPUS];

const STARTED: u64 = 1 << 63;

/// Runs the root vCPU of AP `cpu` as far as hv can without the root partition. The vCPU starts
/// out as INIT leaves it, so the CPU parks until a SIPI starts it, records where, and parks again
/// once an INIT resets it.
pub fn run_ap(cpu: &PerCpu) -> ! {
    let latch = latch(cpu);
    let signature = cpu::cpuid(1, 0).eax;
    let mut block = Staged::new();
    let init = Pending {
        init: true,
        sipi: None,
    };
    apply(&mut block, &mut Apic, false, init, signature);
    loop {
        // An AP's vCPU never resets the platform, so it parks until it can run.
        if park(latch, &mut block, &mut Apic, false, signature, &Spin) == Next::Enter {
            let selector = block.reg(Reg::Selector(Segment::Cs));
            STARTS[cpu.index as usize].store(STARTED | selector, Ordering::Release);
        }
        // The vCPU runs until its next signal, which a kick's NMI exit would bring.
        Spin.wait(latch);
    }
}

/// ICR values that the root's BSP writes to start an AP, as Linux does
/// (`wakeup_secondary_cpu_via_init`): a level-triggered INIT, its de-assert, and STARTUP, whose
/// vector names the page where the AP starts. `ALL_BUT_SELF` is the shorthand for all but the
/// sender.
const INIT_ASSERT: u64 = 0xc500;
const INIT_DEASSERT: u64 = 0x8500;
const STARTUP: u64 = 0x600;
const ALL_BUT_SELF: u64 = 0b11 << 18;

/// How long a root AP's vCPU gets to start, in microseconds.
const START_TIMEOUT_US: u64 = 1_000_000;

/// Checks the root's INIT and SIPI path before hv runs the root partition. As the root's BSP
/// would, the BSP starts each root AP's vCPU with Linux's INIT, INIT de-assert, SIPI, and SIPI,
/// then restarts them all as CPU hotplug does, with INIT and SIPIs to all but itself, and checks
/// that no SMT sibling got a signal.
pub fn smoke() {
    let mut ids = [None; MAX_CPUS];
    let root = root_cpus(&mut ids);
    let mut sink = Icr { sender: 0 };
    let mut write = |icr: u64| {
        if icr::write(root.ids(), 0, icr, &mut sink).is_err() {
            error!("ICR value {icr:#x} sets a reserved bit");
        }
    };
    // The root APs whose vCPUs the ICR emulation addresses: those in the table that `root_cpus`
    // captured. An AP that came online after it, late from `ap::start`, gets no signal.
    let aps = || {
        percpu::cpus().iter().filter(|cpu| {
            cpu.index != 0
                && root
                    .ids()
                    .get(cpu.index as usize)
                    .is_some_and(Option::is_some)
        })
    };
    for cpu in aps() {
        let destination = u64::from(cpu.apic_id) << 32;
        for icr in [INIT_ASSERT, INIT_DEASSERT, STARTUP | 0x9a, STARTUP | 0x9a] {
            write(icr | destination);
        }
        started(cpu, 0x9a);
    }
    for icr in [INIT_ASSERT, INIT_DEASSERT, STARTUP | 0x9b, STARTUP | 0x9b] {
        write(icr | ALL_BUT_SELF);
    }
    for cpu in aps() {
        started(cpu, 0x9b);
    }
    let mut siblings = percpu::cpus()
        .iter()
        .filter(|cpu| cpu.role == Role::Sibling);
    if siblings.all(|cpu| latch(cpu).is_empty()) {
        info!("no SMT sibling got INIT or SIPI");
    } else {
        error!("an SMT sibling got INIT or SIPI");
    }
}

/// Waits for the root vCPU of `cpu` to start at the page of `vector`, and logs whether it did.
fn started(cpu: &PerCpu, vector: u8) {
    let selector = u64::from(vector) << 8;
    let start = &STARTS[cpu.index as usize];
    if tsc::wait(START_TIMEOUT_US, || {
        start.load(Ordering::Acquire) == STARTED | selector
    }) {
        info!("root vCPU {} started at {selector:04X}:0000", cpu.index);
    } else {
        error!(
            "root vCPU {} didn't start at {selector:04X}:0000",
            cpu.index
        );
    }
}
=======

/// A root vCPU's guest state in memory, for a CPU that has no VMCS for it yet. Nothing runs the
/// vCPU, so no event is delivered into it, and it has no intercepts, filter, CR ownership, timer,
/// or translation.
struct Staged {
    regs: [u64; SLOTS],
    activity: Activity,
    blocking: (bool, bool),
}

/// The registers that `Staged` holds, one slot each.
const SLOTS: usize = 71;

/// RFLAGS.IF.
const RFLAGS_IF: u64 = 1 << 9;

/// Where `Staged` holds register `r`.
fn slot(r: Reg) -> usize {
    match r {
        Reg::Gpr(n) => usize::from(n % 16),
        Reg::Rip => 16,
        Reg::Rflags => 17,
        Reg::Cr0 => 18,
        Reg::Cr2 => 19,
        Reg::Cr3 => 20,
        Reg::Cr4 => 21,
        Reg::Dr(n) => 22 + usize::from(n % 4),
        Reg::Dr6 => 26,
        Reg::Dr7 => 27,
        Reg::Efer => 28,
        Reg::Pat => 29,
        Reg::DebugCtl => 30,
        Reg::SysenterCs => 31,
        Reg::SysenterEsp => 32,
        Reg::SysenterEip => 33,
        Reg::Selector(s) => 34 + s as usize,
        Reg::Base(s) => 42 + s as usize,
        Reg::Limit(s) => 50 + s as usize,
        Reg::Attributes(s) => 58 + s as usize,
        Reg::GdtrBase => 66,
        Reg::GdtrLimit => 67,
        Reg::IdtrBase => 68,
        Reg::IdtrLimit => 69,
        Reg::PendingDebug => 70,
    }
}

impl Staged {
    const fn new() -> Staged {
        Staged {
            regs: [0; SLOTS],
            activity: Activity::Active,
            blocking: (false, false),
        }
    }
}

impl ControlBlock for Staged {
    type Filter = ();

    fn reg(&self, r: Reg) -> u64 {
        self.regs[slot(r)]
    }

    fn set_reg(&mut self, r: Reg, v: u64) {
        self.regs[slot(r)] = v;
    }

    fn activity(&self) -> Activity {
        self.activity
    }

    fn set_activity(&mut self, a: Activity) {
        self.activity = a;
    }

    fn interruptibility(&self) -> Interruptibility {
        let (shadow, nmi_blocked) = self.blocking;
        Interruptibility {
            interrupt_flag: self.reg(Reg::Rflags) & RFLAGS_IF != 0,
            shadow,
            nmi_blocked,
        }
    }

    fn set_blocking(&mut self, shadow: bool, nmi_blocked: bool) {
        self.blocking = (shadow, nmi_blocked);
    }

    fn set_plan(&mut self, _: Plan) {}

    fn set_intercepts(&mut self, _: Intercepts) {}

    fn set_filter(&mut self, _: &()) {}

    fn set_cr_ownership(&mut self, _: Owned, _: Owned) {}

    fn set_timer(&mut self, _: Option<u64>) {}

    fn set_translation(&mut self, _: u64, _: u64) {}

    fn set_tsc_offset(&mut self, _: u64) {}
}

/// Where each CPU's root vCPU last started: `STARTED` with its CS selector, or 0 before its first
/// start.
static STARTS: [AtomicU64; MAX_CPUS] = [const { AtomicU64::new(0) }; MAX_CPUS];

const STARTED: u64 = 1 << 63;

/// Runs the root vCPU of AP `cpu` as far as hv can without the root partition. The vCPU starts
/// out as INIT leaves it, so the CPU parks until a SIPI starts it, records where, and parks again
/// once an INIT resets it.
pub fn run_ap(cpu: &PerCpu) -> ! {
    let latch = latch(cpu);
    let signature = cpu::cpuid(1, 0).eax;
    let mut block = Staged::new();
    let init = Pending {
        init: true,
        sipi: None,
    };
    apply(&mut block, &mut Apic, false, init, signature);
    loop {
        // An AP's vCPU never resets the platform, so it parks until it can run.
        if park(latch, &mut block, &mut Apic, false, signature, &Spin) == Next::Enter {
            let selector = block.reg(Reg::Selector(Segment::Cs));
            STARTS[cpu.index as usize].store(STARTED | selector, Ordering::Release);
        }
        // The vCPU runs until its next signal, which a kick's NMI exit would bring.
        Spin.wait(latch);
    }
}

/// ICR values that the root's BSP writes to start an AP, as Linux does
/// (`wakeup_secondary_cpu_via_init`): a level-triggered INIT, its de-assert, and STARTUP, whose
/// vector names the page where the AP starts. `ALL_BUT_SELF` is the shorthand for all but the
/// sender.
const INIT_ASSERT: u64 = 0xc500;
const INIT_DEASSERT: u64 = 0x8500;
const STARTUP: u64 = 0x600;
const ALL_BUT_SELF: u64 = 0b11 << 18;

/// How long a root AP's vCPU gets to start, in microseconds.
const START_TIMEOUT_US: u64 = 1_000_000;

/// Checks the root's INIT and SIPI path before hv runs the root partition. As the root's BSP
/// would, the BSP starts each root AP's vCPU with Linux's INIT, INIT de-assert, SIPI, and SIPI,
/// then restarts them all as CPU hotplug does, with INIT and SIPIs to all but itself, and checks
/// that no SMT sibling got a signal.
pub fn smoke() {
    let mut ids = [None; MAX_CPUS];
    let root = root_cpus(&mut ids);
    let mut sink = Icr { sender: 0 };
    let mut write = |icr: u64| {
        if icr::write(root.ids(), 0, icr, &mut sink).is_err() {
            error!("ICR value {icr:#x} sets a reserved bit");
        }
    };
    // The root APs whose vCPUs the ICR emulation addresses: those in the table that `root_cpus`
    // captured. An AP that came online after it, late from `ap::start`, gets no signal.
    let aps = || {
        percpu::cpus().iter().filter(|cpu| {
            cpu.index != 0
                && root
                    .ids()
                    .get(cpu.index as usize)
                    .is_some_and(Option::is_some)
        })
    };
    for cpu in aps() {
        let destination = u64::from(cpu.apic_id) << 32;
        for icr in [INIT_ASSERT, INIT_DEASSERT, STARTUP | 0x9a, STARTUP | 0x9a] {
            write(icr | destination);
        }
        started(cpu, 0x9a);
    }
    for icr in [INIT_ASSERT, INIT_DEASSERT, STARTUP | 0x9b, STARTUP | 0x9b] {
        write(icr | ALL_BUT_SELF);
    }
    for cpu in aps() {
        started(cpu, 0x9b);
    }
    let mut siblings = percpu::cpus()
        .iter()
        .filter(|cpu| cpu.role == Role::Sibling);
    if siblings.all(|cpu| latch(cpu).is_empty()) {
        info!("no SMT sibling got INIT or SIPI");
    } else {
        error!("an SMT sibling got INIT or SIPI");
    }
}

/// Waits for the root vCPU of `cpu` to start at the page of `vector`, and logs whether it did.
fn started(cpu: &PerCpu, vector: u8) {
    let selector = u64::from(vector) << 8;
    let start = &STARTS[cpu.index as usize];
    if tsc::wait(START_TIMEOUT_US, || {
        start.load(Ordering::Acquire) == STARTED | selector
    }) {
        info!("root vCPU {} started at {selector:04X}:0000", cpu.index);
    } else {
        error!(
            "root vCPU {} didn't start at {selector:04X}:0000",
            cpu.index
        );
    }
}
>>>>>>> origin/main
