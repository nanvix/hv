// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! DispatchVp (docs/abi.md, "The run page" and "Exit messages"; docs/architecture/
//! partitions-and-world-switch.md): hv-vp's verified `dispatch`, with what only hv's glue knows.
//!
//! The glue reads the VMM's inputs from the VP's run page once, and checks them and the state that
//! hv loads into the CPU itself with hv-vp's checks (`hv_vp::exits`). Around the run it switches
//! the state that hv switches in software, XCR0, the XSAVE components that a child may use, and
//! `switch::SWITCHED_MSRS`, from the root's to the child's and back, with IBPB both ways. The run's
//! host serves the VP's asserted events from its slot, the windows from the run page, the EPT
//! invalidation protocol, and hv's NMI handler, and completes the exits that hv handles in place
//! with hv-vp's decisions. When the run ends, the glue rewrites the register page from the VP's
//! record, writes the exit message, and returns the call's result.

use core::cell::UnsafeCell;
use core::ptr::{addr_of, addr_of_mut};

use hv_abi::hypercall::Status;
use hv_abi::message::{
    AccessType, ExecutionState, HypercallIntercept, InterceptHeader, InterruptionDeliverable,
    InvalidVpRegister, IoPortIntercept, MemoryIntercept, Message, MessageHeader, MessageType,
    MsrIntercept, PAYLOAD_SIZE,
};
use hv_abi::policy::HANDLEABLE_MSRS;
use hv_abi::register::{InterruptState, PendingInterruption, RegisterName, SegmentRegister};
use hv_abi::run_page::{ControlPage, RegisterPage};
use hv_abi::vp::{DispatchOutcome, VpIndex};
use hv_ept::child as ept;
use hv_hwspec::cr::CrState;
use hv_hypercall::result;
use hv_intrinsics::{cpu, msr};
use hv_partition::ports::vps::CpuidEntry;
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::exit::{CrOp, Exit, ExitInfo};
use hv_virt::guest::{Activity, Owned, Reg, Segment};
use hv_virt::nested::Rights;
use hv_virt::processor::Processor;
use hv_vmx::block::Block;
use hv_vmx::cpu::Cpu;
use hv_vp::child::{Events, Handled, Host, Stop, Windows};
use hv_vp::directory::slot::{Claim, Observed, Slot};
use hv_vp::directory::{MAX_VPS, Phase};
use hv_vp::dispatch::{Binding, Refusal, dispatch};
use hv_vp::exits::{self, Cr0Write, IA32_PRED_CMD, OWNED_CR0, OWNED_CR4, PredCmd};
use hv_vp::record::{CPUID_ENTRIES, Record};
use hv_vp::root::complete;
use hv_vp::switch::{CHILD_XSTATE, IA32_XSS, SWITCHED_MSRS};
use hv_vp::vps::policy;
use hv_vp::vps::{page, regs};
use vstd::prelude::Ghost;

use super::{Frames, Vps, Xsave, capacity, directory, la57, xsave, xsave_same};
use crate::log::error;
use crate::percpu::{MAX_CPUS, PerCpu};
use crate::ports::space;
use crate::{hypercall, mce, memory, mitigation, root, shootdown, stats, stop, watchdog};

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
/// block `root` is current on `vmx`, and returns the call's RAX and outputs: RDX holds the
/// outcome of a dispatch that ran the VP. `root` is current again when it returns.
pub fn dispatch_vp(
    cpu: &'static PerCpu,
    vmx: &mut Cpu,
    root: &mut Block,
    partition: u64,
    vp: u64,
) -> (u64, Option<(u64, u64)>) {
    match run(cpu, vmx, partition, vp) {
        Ok(outcome) => {
            vmx.load(root);
            (result::value(Status::SUCCESS, 0), Some((outcome.0, 0)))
        }
        Err(status) => (result::value(status, 0), None),
    }
}

/// Dispatches VP `vp` of child `partition` on `cpu`, and returns the outcome, or why it didn't run
/// the VP. Only an outcome leaves no block current on `vmx`.
fn run(cpu: &PerCpu, vmx: &mut Cpu, partition: u64, vp: u64) -> Result<DispatchOutcome, Status> {
    let Some(vps) = directory() else {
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
    // that state as the boot CPU does (`xsave_same`) and its controls of the MSR (hv-vp's verified
    // `Enumerated::same_controls`).
    let Some(xsave) = xsave() else {
        return Err(Status::FEATURE_UNAVAILABLE);
    };
    let index = cpu.index as usize;
    if !mitigation::runs_children() || !xsave_same(xsave, index) {
        return Err(Status::FEATURE_UNAVAILABLE);
    }
    let slot = vps.slot(partition, vp);
    let mut host = Child {
        vps,
        slot,
        partition: partition as u16,
        vp: vp as u32,
        cpu: index,
        xsave,
        policy: vps.msrs(partition),
        enabled: 0,
        run_page: [0; 2],
        nested_root: 0,
        windows: Windows {
            interrupt: false,
            class: 0,
            nmi: false,
        },
        bad: Status::INVALID_PARAMETER,
        taken: false,
        root: Saved {
            xcr0: 0,
            msrs: [0; 7],
        },
        snapshot: Snapshot::ZERO,
        outcome: DispatchOutcome::INTERRUPTED,
    };
    // SAFETY: only this CPU's run loop uses its binding, one dispatch at a time.
    let binding = unsafe { &mut *BINDINGS.0[index].get() };
    binding.cpu = u64::from(cpu.index);
    let key = partition * MAX_VPS + vp;
    let (outcome, shut) = dispatch(vmx, binding, slot, key, &mut host, Ghost::assume_new());
    // Back in hv for the root's VMCALL, however the run ended: an entry that the gate held back
    // cleared the watchdog's stamp, and the run loop tells `exited` of no exit for it.
    watchdog::enter();
    if let Some(claim) = shut {
        park_shut(partition, vp, claim);
    }
    match outcome {
        Ok(_) => Ok(host.outcome),
        Err(refusal) => Err(match refusal {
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

/// Parks VP `vp` of child `partition` shut under the partition table's lock, with `claim`, what
/// the dispatch that found it shut down, or that it shut down in, kept of it: no dispatch takes it
/// until a call revives it.
fn park_shut(partition: u64, vp: u64, claim: Claim<Record<Block>, Frames>) {
    let mut guard = hypercall::PARTITIONS.lock();
    match guard.get_mut() {
        Some(table) => table.park_shut(partition, vp as u32, claim, Ghost::assume_new()),
        None => stop::fatal(|| error!("world: a VP ran before the partition table existed")),
    }
    guard.unlock();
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

    /// The registers of the VP of record `rec`, as GetVpRegisters reads them.
    fn of(rec: &Record<Block>) -> Self {
        let read = |n: RegisterName, k: usize| regs::read::<Block, Frames>(rec, n.0 + k as u32);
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

/// The host of one dispatch of a child's VP.
struct Child<'a> {
    vps: &'a Vps,
    slot: &'a Slot<Record<Block>, Frames>,
    partition: u16,
    vp: u32,
    /// The CPU's index.
    cpu: usize,
    xsave: &'static Xsave,
    /// The partition's MSR policy: bit `k` for hv-abi's `HANDLEABLE_MSRS[k]`.
    policy: u64,
    /// The XSAVE components that the VP's CPUID enables: its area's format.
    enabled: u64,
    run_page: [u64; 2],
    /// The root of the partition's EPT, which the VP's control block holds.
    nested_root: u64,
    windows: Windows,
    /// Why `prepare` refused the dispatch.
    bad: Status,
    /// `prepare` took the run page's injection.
    taken: bool,
    root: Saved,
    snapshot: Snapshot,
    /// DispatchVp's outcome of a run, which `ended` writes.
    outcome: DispatchOutcome,
}

impl Child<'_> {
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

    /// Clears the run page's injection once `prepare` took it: it's pending in hv now.
    fn clear_injection(&self) {
        if self.taken {
            // SAFETY: the run page is root RAM, which the VP keeps while it exists, and the
            // dispatch still holds the VP (`Host::refused`, `Host::ended`).
            unsafe {
                addr_of_mut!((*self.control()).injection).write_volatile(PendingInterruption(0))
            };
        }
    }

    /// Ends the dispatch that stopped for `stop`: writes the exit message, if the VMM gets one,
    /// and returns the outcome.
    fn end(&self, stop: Stop) -> DispatchOutcome {
        self.clear_injection();
        let message = match stop {
            Stop::Interrupted => return DispatchOutcome::INTERRUPTED,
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
            Stop::Idle => message(
                MessageType::X64_HALT,
                self.header(0, AccessType::READ, false),
            ),
        };
        // SAFETY: as in `clear_injection`.
        unsafe { addr_of_mut!((*self.control()).message).write_volatile(message) };
        DispatchOutcome::EXIT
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
                ..
            } => message(
                MessageType::UNMAPPED_GPA,
                MemoryIntercept {
                    header: self.header(0, access_of(rights), interrupted),
                    cache_type: 0,
                    instruction_byte_count: 0,
                    access_info: 0,
                    tpr_priority: 0,
                    reserved: 0,
                    gva: 0,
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
    /// may have set: its XSAVE area's header and MXCSR, its XCR0, its software-switched MSRs, whose
    /// addresses WRMSR checks for the CPUs' linear-address width (`la57`), and its CR0 and CR4
    /// (`hv_vp::exits`). Records the area's components.
    fn loadable(&mut self, rec: &Record<Block>) -> bool {
        let area = memory::virt(rec.xsave);
        // SAFETY: the area is the VP's pool frame, which hv's direct map reaches, and which only
        // the holder of the VP writes: this dispatch.
        let (xstate_bv, xcomp_bv, rest_zero, mxcsr) = unsafe {
            let header = area.add(512).cast::<u64>();
            (
                header.read(),
                header.add(1).read(),
                (2..8).all(|k| header.add(k).read() == 0),
                area.add(24).cast::<u32>().read(),
            )
        };
        if !exits::area_loadable(xstate_bv, xcomp_bv, rest_zero, mxcsr, self.xsave.host) {
            return false;
        }
        self.enabled = xcomp_bv & !(1 << 63);
        exits::loadable(
            rec.xcr0,
            &rec.msrs,
            rec.block.reg(Reg::Cr0),
            rec.block.reg(Reg::Cr4),
            self.enabled,
            self.xsave.host,
            la57(),
        )
    }

    /// The VP's CPUID results for `leaf` and `subleaf`: its table's entry for the subleaf, else
    /// for the leaf, else zeros, with OSXSAVE and OSPKE following CR4, whose bits hv doesn't own,
    /// and leaf 0Dh's XSAVE sizes from the CPU, which has the VP's XCR0 and IA32_XSS in place:
    /// subleaf 0's EBX, and subleaf 1's where its EAX reports XSAVEC or XSAVES (docs/abi.md).
    fn cpuid(&self, rec: &Record<Block>, leaf: u32, subleaf: u32) -> [u32; 4] {
        const XSAVEC_OR_XSAVES: u32 = (1 << 1) | (1 << 3);
        let table = memory::virt(rec.cpuid).cast::<CpuidEntry>();
        let mut found = None;
        for k in 0..(rec.cpuid_len as usize).min(CPUID_ENTRIES) {
            // SAFETY: the table is the VP's pool frame, whose first `cpuid_len` entries hold its
            // CPUID, which only setup's calls write.
            let e = unsafe { table.add(k).read() };
            if e.leaf == leaf && (!e.significant || e.subleaf == subleaf) {
                found = Some(e.result);
                if e.significant {
                    break;
                }
            }
        }
        let mut r = found.unwrap_or([0; 4]);
        let cr4 = rec.block.reg(Reg::Cr4);
        match (leaf, subleaf) {
            (1, _) => r[2] = (r[2] & !(1 << 27)) | (((cr4 >> 18) as u32 & 1) << 27),
            (7, 0) => r[2] = (r[2] & !(1 << 4)) | (((cr4 >> 22) as u32 & 1) << 4),
            (0xd, 0) => r[1] = cpu::cpuid(0xd, 0).ebx,
            (0xd, 1) if r[0] & XSAVEC_OR_XSAVES != 0 => r[1] = cpu::cpuid(0xd, 1).ebx,
            _ => {}
        }
        r
    }

    /// hv's root XSAVE area on this CPU.
    fn root_area(&self) -> *mut u8 {
        memory::virt(self.xsave.areas + self.cpu as u64 * self.xsave.size)
    }
}

impl Host<Block> for Child<'_> {
    fn prepare(&mut self, rec: &mut Record<Block>) -> bool {
        // `run` checked the partition before the dispatch held the VP, so the partition may have
        // been deleted and its identifier reused meanwhile. Now the held VP keeps the partition, so
        // its phase and MSR policy are read again.
        let partition = u64::from(self.partition);
        match self.vps.phase(partition) {
            Phase::Finalized => self.policy = self.vps.msrs(partition),
            Phase::None => {
                self.bad = Status::INVALID_PARTITION_ID;
                return false;
            }
            Phase::Setup => {
                self.bad = Status::INVALID_PARTITION_STATE;
                return false;
            }
        }
        self.run_page = rec.run_page;
        self.nested_root = rec.block.nested_root();
        let (control, registers) = (self.control(), self.registers());
        // SAFETY: the run page is root RAM, which the VP keeps while it exists and hv's direct
        // map reaches. The VMM may write it at any time, so hv reads each input once.
        let (injection, interrupt, nmi, class, dirty) = unsafe {
            (
                addr_of!((*control).injection).read_volatile().0,
                addr_of!((*control).interrupt_window).read_volatile(),
                addr_of!((*control).nmi_window).read_volatile(),
                addr_of!((*control).interrupt_priority).read_volatile(),
                addr_of!((*registers).dirty).read_volatile(),
            )
        };
        let event = injection_of(injection);
        let Some(event) = event.filter(|_| {
            interrupt <= 1 && nmi <= 1 && class <= 15 && dirty & RegisterPage::DIRTY_RESERVED == 0
        }) else {
            self.bad = Status::INVALID_PARAMETER;
            return false;
        };
        if rec.block.activity() == Activity::Shutdown {
            self.bad = Status::INVALID_VP_STATE;
            return false;
        }
        if !self.loadable(rec) {
            self.bad = Status::INVALID_REGISTER_VALUE;
            return false;
        }
        // SAFETY: as above.
        let (fields, n) = unsafe { read_dirty(registers, dirty) };
        let fields = &fields[..n];
        // The values must be ones that SetVpRegisters would take, which the port's verified check
        // decides for the limits of the VP's CPUID table, which its record keeps (docs/abi.md,
        // the register page).
        let limits = rec.limits;
        if !fields
            .iter()
            .all(|&(name, value)| policy::check(&limits, name, value, Ghost::assume_new()))
        {
            self.bad = Status::INVALID_REGISTER_VALUE;
            return false;
        }
        self.windows = Windows {
            interrupt: interrupt == 1,
            class,
            nmi: nmi == 1,
        };
        let rip = dirty & RegisterPage::DIRTY_INSTRUCTION_POINTER != 0;
        // SAFETY: as above.
        unsafe { take_dirty(rec, registers, fields, rip) };
        if let Some(e) = event {
            self.assert(e);
        }
        self.taken = true;
        true
    }

    fn enter(&mut self, rec: &Record<Block>) {
        mitigation::ibpb();
        let xcr0 = cpu::xgetbv();
        let all = xcr0 | self.switched();
        self.root.xcr0 = xcr0;
        // SAFETY: XCR0 then enables the root's components and the children's, which the CPU
        // supports and which `all` combines validly; the root area fits them all and only this
        // CPU uses it; the VP's area is compacted for components within `all` (`loadable`), and
        // XRSTOR initializes the others that hv switches; the VP's XCR0 is one that XSETBV takes
        // (`loadable`). hv uses no XSAVE state of its own.
        unsafe {
            if all != xcr0 {
                cpu::xsetbv(all);
            }
            cpu::xsavec(self.root_area(), all);
            cpu::xrstor(memory::virt(rec.xsave), self.switched());
            cpu::xsetbv(rec.xcr0);
        }
        for (i, &m) in SWITCHED_MSRS.iter().enumerate() {
            // SAFETY: the CPU has these MSRs, takes the VP's values (`loadable`), and hv uses
            // none of them itself.
            unsafe {
                self.root.msrs[i] = msr::read(m);
                msr::write(m, rec.msrs[i]);
            }
        }
    }

    fn leave(&mut self, rec: &mut Record<Block>) {
        for (i, &m) in SWITCHED_MSRS.iter().enumerate() {
            // SAFETY: as in `enter`; the root's values are the ones that the CPU had.
            unsafe {
                rec.msrs[i] = msr::read(m);
                msr::write(m, self.root.msrs[i]);
            }
        }
        let all = self.root.xcr0 | self.switched();
        // SAFETY: as in `enter`: XSAVEC keeps the VP's area compacted for its components, which
        // it fits, and the root's area holds what `enter` saved.
        unsafe {
            cpu::xsetbv(all);
            cpu::xsavec(memory::virt(rec.xsave), self.enabled);
            cpu::xrstor(self.root_area(), all);
            if all != self.root.xcr0 {
                cpu::xsetbv(self.root.xcr0);
            }
        }
        mitigation::ibpb();
        self.snapshot = Snapshot::of(rec);
        // SAFETY: the VP's run page is the root's RAM: CreateVp checked it, and the partition
        // table keeps it the root's while the VP exists.
        unsafe { page::rewrite::<Block, Frames>(rec) };
    }

    fn refused(&mut self) {
        self.clear_injection();
    }

    fn ended(&mut self, stop: Stop) {
        self.outcome = self.end(stop);
    }

    fn events(&mut self) -> Events {
        self.slot.events()
    }

    fn windows(&self) -> Windows {
        self.windows
    }

    fn take(&mut self, e: Injection) {
        self.slot.take(e);
    }

    fn assert(&mut self, e: Injection) {
        match e {
            Injection::Nmi => self.slot.assert_nmi(),
            Injection::Interrupt { vector } => self.slot.assert_interrupt(vector),
            _ => {}
        }
    }

    fn refresh(&mut self) -> bool {
        shootdown::enter(self.partition)
    }

    fn tsc_offset(&self) -> u64 {
        self.vps.tsc_offset(u64::from(self.partition))
    }

    fn entering(&mut self) {
        // Once another CPU has reported a fatal error, no CPU enters a partition again (`stop`).
        stop::park_if_stopping();
        watchdog::leave();
    }

    fn exited(&mut self, reason: u32) {
        watchdog::enter();
        watchdog::check();
        stats::exit(false, reason);
    }

    fn nmi(&mut self) {
        // SAFETY: the run calls it right after the NMI's exit, before anything unblocks NMIs. hv's
        // NMI handler, which this runs, stops the CPU for good right after it takes the kick if
        // another CPU has reported a fatal error (`stop::park_if_stopping`).
        unsafe { root::reflect_nmi() };
    }

    fn covered(&self, msr: u32) -> bool {
        // Of the MSRs that a policy can hold, only IA32_XSS and IA32_PRED_CMD exit: a child
        // reaches the others natively, and IA32_DEBUGCTL's writes stay the VMM's.
        (msr == IA32_XSS || msr == IA32_PRED_CMD)
            && HANDLEABLE_MSRS
                .iter()
                .position(|&m| m == msr)
                .is_some_and(|bit| self.policy & (1 << bit) != 0)
    }

    fn spurious(&mut self, gpa: u64, access: Rights) -> bool {
        let access = ept::Rights {
            read: access.read,
            write: access.write,
            execute: access.execute,
        };
        // The CPU holds its shootdown refresh back while it walks (`shootdown::withheld`): it acks
        // no unmap before the walk ends, so no table that the walk reaches leaves the pool
        // meanwhile.
        let root = self.nested_root;
        shootdown::withheld(|| {
            // SAFETY: the walk reads only the child's EPT, from its root, and ends within
            // `withheld`, before the CPU refreshes its shootdown generation.
            let load = unsafe { space::direct_load() };
            ept::allows(&load, root, gpa, access)
        })
    }

    fn handle(&mut self, rec: &mut Record<Block>, info: ExitInfo) -> Handled {
        let len = info.insn_len;
        let gp = Handled::Raise {
            vector: 13,
            error_code: Some(0),
        };
        let ud = Handled::Raise {
            vector: 6,
            error_code: None,
        };
        let reg = |rec: &Record<Block>, n: u8| rec.block.reg(Reg::Gpr(n));
        let pair = |rec: &Record<Block>| (reg(rec, 2) << 32) | (reg(rec, 0) & 0xffff_ffff);
        let done = |rec: &mut Record<Block>| {
            complete(&mut rec.block, len);
            Handled::Done
        };
        match info.exit {
            Exit::Cpuid => {
                let r = self.cpuid(rec, reg(rec, 0) as u32, reg(rec, 1) as u32);
                for (n, value) in [(0, r[0]), (3, r[1]), (1, r[2]), (2, r[3])] {
                    rec.block.set_reg(Reg::Gpr(n), u64::from(value));
                }
                done(rec)
            }
            Exit::Xsetbv => {
                match exits::xsetbv(reg(rec, 1) as u32, pair(rec), self.enabled, self.xsave.host) {
                    Some(xcr0) => {
                        rec.xcr0 = xcr0;
                        // SAFETY: the CPU supports the value, which XSETBV takes, and the VP's
                        // area holds every component that it enables.
                        unsafe { cpu::xsetbv(xcr0) };
                        done(rec)
                    }
                    None => gp,
                }
            }
            Exit::CrAccess { cr, op } => {
                let long = rec.block.reg(Reg::Efer) & (1 << 10) != 0
                    && rec.block.reg(Reg::Attributes(Segment::Cs)) & (1 << 13) != 0;
                let source = |rec: &Record<Block>, gpr: u8| {
                    let v = reg(rec, gpr);
                    if long { v } else { v & 0xffff_ffff }
                };
                match (cr, op) {
                    (8, CrOp::Read { gpr }) => {
                        rec.block.set_reg(Reg::Gpr(gpr), u64::from(rec.cr8));
                        done(rec)
                    }
                    (8, CrOp::Write { gpr }) => match exits::mov_to_cr8(source(rec, gpr)) {
                        Some(cr8) => {
                            rec.cr8 = cr8;
                            done(rec)
                        }
                        None => gp,
                    },
                    (0, CrOp::Write { gpr }) => {
                        let tr = rec.block.reg(Reg::Attributes(Segment::Tr)) & 0xf;
                        let s = CrState {
                            cr0: rec.block.reg(Reg::Cr0),
                            cr3: rec.block.reg(Reg::Cr3),
                            cr4: rec.block.reg(Reg::Cr4),
                            efer: rec.block.reg(Reg::Efer),
                            cs_l: rec.block.reg(Reg::Attributes(Segment::Cs)) & (1 << 13) != 0,
                            tr_16bit: tr == 1 || tr == 3,
                        };
                        match exits::mov_to_cr0(&s, source(rec, gpr)) {
                            Cr0Write::Gp => gp,
                            Cr0Write::Set { shadow, actual } => {
                                let cr0 = Owned {
                                    mask: OWNED_CR0,
                                    shadow,
                                };
                                let cr4 = Owned {
                                    mask: OWNED_CR4,
                                    shadow: 0,
                                };
                                rec.block.set_cr_ownership(cr0, cr4);
                                rec.block.set_reg(Reg::Cr0, actual);
                                done(rec)
                            }
                            Cr0Write::Unsupported => Handled::Vmm,
                        }
                    }
                    (4, CrOp::Write { gpr }) if exits::mov_to_cr4(source(rec, gpr)) => gp,
                    _ => Handled::Vmm,
                }
            }
            Exit::Msr {
                msr: IA32_XSS,
                write: false,
            } => {
                let xss = rec.msrs[6];
                rec.block.set_reg(Reg::Gpr(0), xss & 0xffff_ffff);
                rec.block.set_reg(Reg::Gpr(2), xss >> 32);
                done(rec)
            }
            Exit::Msr {
                msr: IA32_XSS,
                write: true,
            } => {
                let value = pair(rec);
                if !exits::write_xss(value) {
                    return gp;
                }
                rec.msrs[6] = value;
                // SAFETY: the CPU takes 0, the VP's IA32_XSS while it runs.
                unsafe { msr::write(IA32_XSS, value) };
                done(rec)
            }
            Exit::Msr {
                msr: IA32_PRED_CMD,
                write,
            } => match exits::pred_cmd(write, pair(rec), mitigation::has_ibpb()) {
                PredCmd::Ibpb => {
                    mitigation::ibpb();
                    done(rec)
                }
                PredCmd::Nothing => done(rec),
                PredCmd::Gp => gp,
            },
            Exit::Rdpmc => gp,
            Exit::Mwait | Exit::Monitor | Exit::Getsec | Exit::VirtInstruction => ud,
            // The VP's memory is write-back and coherent, so the caches hold nothing to write
            // back or drop for it: INVD and WBINVD complete as no-ops, as PAUSE does.
            Exit::Invd | Exit::Wbinvd | Exit::Pause => done(rec),
            _ => Handled::Vmm,
        }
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

/// The most register-page fields that a dispatch takes: the 16 general registers, RIP, RFLAGS,
/// XMM0 to XMM5, and the six segments.
const DIRTY_FIELDS: usize = 30;

/// The fields of register page `page` that `dirty` marks, read once each, as the register names and
/// values that SetVpRegisters would take, in the page's order, and how many there are.
///
/// # Safety
///
/// `page` is the VP's register page, which hv's direct map reaches.
unsafe fn read_dirty(
    page: *const RegisterPage,
    dirty: u32,
) -> ([(u32, u128); DIRTY_FIELDS], usize) {
    let mut fields = [(0, 0); DIRTY_FIELDS];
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
    (fields, n)
}

/// Takes `fields`, the register page's dirty fields that `read_dirty` read, into the VP of record
/// `rec`, as SetVpRegisters would set them, and clears the dirty bits of register page `page`. A
/// dirty RIP (`rip`) ends an STI or MOV SS interrupt shadow.
///
/// # Safety
///
/// `page` is the VP's register page, which hv's direct map reaches.
unsafe fn take_dirty(
    rec: &mut Record<Block>,
    page: *mut RegisterPage,
    fields: &[(u32, u128)],
    rip: bool,
) {
    for &(name, value) in fields {
        regs::write::<Block, Frames>(rec, name, value);
    }
    // SAFETY: as the caller guarantees.
    unsafe { addr_of_mut!((*page).dirty).write_volatile(0) };
    if rip {
        let nmi_blocked = rec.block.interruptibility().nmi_blocked;
        rec.block.set_blocking(false, nmi_blocked);
    }
}
