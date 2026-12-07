// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The child smoke test, the test hook of the `child-smoke` scenario: hv runs a child's VP through
//! hv-vp's `dispatch`, as DispatchVp does for the root, on every CPU in turn, so that the VP
//! migrates from CPU to CPU. The child is a real-mode guest under an EPT that maps only its code
//! page, with a child's control block (its forced intercepts: external interrupts, NMIs, #AC, #DB,
//! RDPMC, and CR8, and hv's ownership of the child's bits of CR0 and CR4) and a filter that sends
//! every port access to its VMM. Its code writes port E9h, which goes to the VMM (the smoke test,
//! which completes it), halts, which goes to the VMM too, and then loops on CPUID, which hv handles
//! itself, so every later dispatch returns once hv has handled 64 exits in a row, which the smoke
//! counts. The bootstrap processor builds the child and dispatches it three times, each AP
//! dispatches it once as it starts, and the bootstrap processor dispatches it once more after the
//! APs. Then it dispatches the child's second VP, whose #DB deliveries each raise another #DB (a
//! data breakpoint on its interrupt table's entry), a delivery loop that hv's bounds still end, and
//! last the first VP again with an interrupt waiting, which ends the run with an external-interrupt
//! exit before any CPUID, and stays for the root.

use core::mem::MaybeUninit;
use core::sync::atomic::{AtomicBool, Ordering};

use hv_intrinsics::msr;
use hv_smp::x2apic::Icr;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::event::Injection;
use hv_virt::exit::{Exit, ExitInfo, HANDLED_LIMIT};
use hv_virt::filter::FilterPolicy;
use hv_virt::guest::{CHILD_CR0, CHILD_CR4, Owned, Reg, Segment};
use hv_virt::nested::Rights;
use hv_virt::processor::Processor;
use hv_vmx::block::Block;
use hv_vmx::cpu::{Cpu, Region};
use hv_vmx::filter::{Bitmaps, Filter};
use hv_vp::apic::history::LocalHistory;
use hv_vp::apic::{LocalCell, LocalPred};
use hv_vp::child::{Events, Handled, Host, Stop, Windows};
use hv_vp::directory::events::Entry;
use hv_vp::directory::{Directory, Records};
use hv_vp::dispatch::{Binding, CHILD_VP_TAG, dispatch};
use hv_vp::inputs::{Inputs, MAX_FIELDS};
use hv_vp::record::{Record, XsaveArea};
use hv_vp::root::complete;
use hv_vp::vps::xsave::{RESET_FEATURES, reset_area};
use vstd::prelude::{Ghost, Tracked};
use vstd::raw_ptr::PointsTo;
use vstd::rwlock::RwLock;

use crate::backend::{Backend, Vmx};
use crate::log::{error, info};
use crate::percpu::PerCpu;
use crate::vmx::physical;
use crate::{apic, stop};

/// A 4-KByte page of the child's setup.
#[repr(C, align(4096))]
struct Page([u64; 512]);

/// The child's pages, in this order.
const EPT_PML4: usize = 0;
const EPT_PDPT: usize = 1;
const EPT_PD: usize = 2;
const EPT_PT: usize = 3;
const CODE: usize = 4;

static mut PAGES: [Page; 5] = [const { Page([0; 512]) }; 5];

/// The child's I/O and MSR bitmaps: every port access exits, and no MSR access does.
static mut BITMAPS: Bitmaps = Bitmaps {
    io: [0; 1024],
    msr: [0; 512],
};

/// The child VP's VMCS region, which moves with the VP from CPU to CPU.
static mut VMCS: Region = Region([0; 1024]);

/// The VMCS region of the child's second VP, which runs into a #DB delivery loop.
static mut LOOP_VMCS: Region = Region([0; 1024]);

/// The frame that holds the child VP's record.
#[repr(C, align(4096))]
struct Frame(MaybeUninit<Record<Block>>);

static mut RECORD: Frame = Frame(MaybeUninit::uninit());

static mut LOOP_RECORD: Frame = Frame(MaybeUninit::uninit());

/// The frame of a VP's XSAVE area, which hv-vp's dispatch checks after each run. The smoke's host
/// switches no XSAVE state, so the area stays in the initial configuration that `park` gives it.
#[repr(C, align(4096))]
struct Area(XsaveArea);

static mut AREA: Area = Area([0; 4096]);

static mut LOOP_AREA: Area = Area([0; 4096]);

/// The directory of the child's VPs: one partition, with VP 0, once the bootstrap processor has
/// built them (`BUILT`).
static mut DIRECTORY: Option<Directory<Record<Block>, Image>> = None;

static BUILT: AtomicBool = AtomicBool::new(false);

/// The child's code, at the start of its page: OUT E9h, AL; HLT; then CPUID in a loop.
const CHILD_CODE: [u8; 7] = [0xe6, 0xe9, 0xf4, 0x0f, 0xa2, 0xeb, 0xfc];

/// Where the second VP's code and its interrupt table are in the code page. Its stack ends at the
/// page's end.
const LOOP_IP: u64 = 0x800;
const LOOP_IVT: u64 = 0x400;

/// The guest-physical address of the child's code page, which is its real-mode CS and SS base: VM
/// entry requires those bases to fit in 32 bits, and hv's image may be anywhere.
const CODE_GPA: u64 = 0x1000;

/// The second VP's code: MOV EAX, imm32, the linear address of its table's #DB entry, which `build`
/// fills in; MOV DR0, EAX; MOV EAX, F0001h, a 4-byte read or write breakpoint in DR0 (DR7's L0,
/// R/W0, and LEN0); MOV DR7, EAX; INT1, which raises #DB; JMP $. Each #DB's delivery reads the
/// entry, which raises #DB again, before the handler runs: a delivery loop, which would keep the
/// CPU for good without hv's bounds.
const LOOP_CODE: [u8; 21] = [
    0x66, 0xb8, 0, 0, 0, 0, 0x0f, 0x23, 0xc0, 0x66, 0xb8, 0x01, 0x00, 0x0f, 0x00, 0x0f, 0x23, 0xf8,
    0xf1, 0xeb, 0xfe,
];

/// The physical address of page `i`.
fn page(i: usize) -> u64 {
    // SAFETY: only the address is taken.
    physical(unsafe { &raw const PAGES[i] } as u64)
}

/// The linear address in hv's image of physical address `pa`, which is in hv's image.
fn linear(pa: u64) -> u64 {
    let va = &raw const RECORD as u64;
    pa.wrapping_add(va.wrapping_sub(physical(va)))
}

/// Records in hv's image, which hv reaches at their frames' linear addresses.
struct Image;

impl Records<Record<Block>> for Image {
    fn exec_page<T>(frame: u64) -> *mut T {
        linear(frame) as *mut T
    }

    unsafe fn take<T>(_: u64) -> Tracked<PointsTo<T>> {
        Tracked::assume_new()
    }
}

/// A filter policy that sends every port access to the VMM, and no MSR access.
struct Ports;

impl FilterPolicy for Ports {
    fn msr_exits(&self, _msr: u32, _write: bool) -> bool {
        false
    }

    fn port_exits(&self, _port: u16) -> bool {
        true
    }
}

/// hv's side of the child's runs: no VMM inputs, no state that hv switches in software (the child
/// uses none of it), no events or windows, translations that never change, NMIs that go to hv's
/// NMI handler, and CPUID, which hv answers with zeros. It counts, in a dispatch, the CPUIDs that
/// it answered, the entries, and the exits that reached the processor, and keeps the raw reason of
/// the last of those exits, and whether it was an NMI's. `vp` is the VP that the dispatch holds,
/// whose slot's APIC side is `local`'s.
#[derive(Default)]
struct Smoke {
    vp: u64,
    cpuids: u32,
    entries: u32,
    exits: u32,
    last: Option<u32>,
    last_nmi: bool,
}

impl Host<Block> for Smoke {
    fn inputs(&mut self, _: &Record<Block>) -> Option<Inputs> {
        Some(Inputs {
            fields: [(0, 0); MAX_FIELDS],
            len: 0,
        })
    }

    fn took(&mut self) {}

    fn enter(&mut self, _: &mut Record<Block>) {}

    fn leave(&mut self, _: &mut Record<Block>) {}

    // The smoke reads the dispatch's outcome itself, and the child has no run page to write.
    fn refused(&mut self) {}

    fn ended(&mut self, _: Stop) {}

    fn events(&mut self) -> (Events, Tracked<(Entry, Entry, Entry)>) {
        let events = Events {
            nmi: false,
            interrupt: None,
        };
        (events, Tracked::assume_new())
    }

    fn windows(&self) -> Windows {
        Windows {
            interrupt: false,
            class: 0,
            nmi: false,
        }
    }

    fn take(&mut self, _: Injection) {}

    fn assert(&mut self, _: Injection) {}

    fn local(
        &self,
    ) -> (
        &RwLock<LocalCell, LocalPred>,
        Tracked<&LocalHistory::Instance>,
    ) {
        directory().slot(0, self.vp).local()
    }

    fn refresh(&mut self) -> bool {
        true
    }

    fn tsc_offset(&self) -> u64 {
        0
    }

    // The smoke's runs are short, and its CPUs aren't the root's yet, so neither the watchdog nor
    // the exit statistics follow them.
    fn entering(&mut self) {
        self.entries += 1;
    }

    fn exited(&mut self, info: &ExitInfo) {
        self.exits += 1;
        self.last = Some(info.reason);
        self.last_nmi = false;
    }

    fn nmi(&mut self) {
        self.last_nmi = true;
        // SAFETY: the loop calls this right after the NMI's exit, before anything unblocks NMIs.
        unsafe { Vmx::take_nmi() };
    }

    fn covered(&self, _: u32) -> bool {
        false
    }

    // The smoke test's partition covers no MSR, so its run never calls these.
    fn page_read(&self, _: u32) -> u64 {
        0
    }

    fn page_msr(&mut self, _: u32, _: u64) -> bool {
        false
    }

    fn spurious(&mut self, _: u64, _: Rights) -> bool {
        false
    }

    fn handle(&mut self, rec: &mut Record<Block>, info: ExitInfo) -> Handled {
        if info.exit != Exit::Cpuid {
            return Handled::Vmm;
        }
        self.cpuids += 1;
        for r in 0..4 {
            rec.block.set_reg(Reg::Gpr(r), 0);
        }
        complete(&mut rec.block, info.insn_len);
        Handled::Done
    }
}

/// Builds the child on the bootstrap processor, `vmx`: its EPT, which maps guest-physical
/// `CODE_GPA` to its code page, its bitmaps, and its two VPs, each with its control block and its
/// record, idle in partition 0's slots 0 and 1 of the directory. The first runs the code at the
/// page's start, and the second the delivery loop at `LOOP_IP`, with its interrupt table at
/// `LOOP_IVT` and its stack at the page's end.
fn build(vmx: &Cpu) {
    let code = page(CODE);
    let entries = [
        (EPT_PML4, (CODE_GPA >> 39) & 0x1ff, page(EPT_PDPT) | 0x7),
        (EPT_PDPT, (CODE_GPA >> 30) & 0x1ff, page(EPT_PD) | 0x7),
        (EPT_PD, (CODE_GPA >> 21) & 0x1ff, page(EPT_PT) | 0x7),
        (EPT_PT, (CODE_GPA >> 12) & 0x1ff, code | 0x37),
    ];
    let pages = &raw mut PAGES;
    for (table, index, entry) in entries {
        // SAFETY: only the bootstrap processor writes the pages, before any CPU runs the child.
        unsafe { (*pages)[table].0[index as usize] = entry };
    }
    // SAFETY: as above.
    let bytes = unsafe { &mut *(&raw mut (*pages)[CODE]).cast::<[u8; 4096]>() };
    bytes[..CHILD_CODE.len()].copy_from_slice(&CHILD_CODE);
    let at = LOOP_IP as usize;
    bytes[at..at + LOOP_CODE.len()].copy_from_slice(&LOOP_CODE);
    let entry = (CODE_GPA + LOOP_IVT + 4) as u32;
    bytes[at + 2..at + 6].copy_from_slice(&entry.to_le_bytes());
    let bitmaps = &raw mut BITMAPS;
    // SAFETY: as above, for the child's bitmaps.
    unsafe { (*bitmaps).fill(&Ports) };
    // SAFETY: the bitmaps don't change from now on, and they're in hv's image, at this address.
    let filter = unsafe { Filter::new(&*bitmaps, physical(bitmaps as u64)) };
    let directory = Directory::new(
        1,
        crate::percpu::cpus().len() as u64,
        crate::world::msr_rules::<crate::backend::Vmx>(),
    );
    let first = child_block(vmx, &filter, &raw mut VMCS);
    park(&directory, 0, &raw mut RECORD, &raw mut AREA, first);
    let mut looping = child_block(vmx, &filter, &raw mut LOOP_VMCS);
    looping.set_reg(Reg::Rip, LOOP_IP);
    looping.set_reg(Reg::Base(Segment::Ss), CODE_GPA);
    looping.set_reg(Reg::Gpr(4), 0x1000);
    looping.set_reg(Reg::IdtrBase, CODE_GPA + LOOP_IVT);
    looping.set_reg(Reg::IdtrLimit, 0x3ff);
    park(
        &directory,
        1,
        &raw mut LOOP_RECORD,
        &raw mut LOOP_AREA,
        looping,
    );
    let directory_slot = &raw mut DIRECTORY;
    // SAFETY: only the bootstrap processor writes the directory, before any CPU reads it.
    unsafe { *directory_slot = Some(directory) };
    BUILT.store(true, Ordering::Release);
}

/// A child VP's control block in VMCS region `region`, on the bootstrap processor, `vmx`: with the
/// child's EPT, filter, forced intercepts, HLT exiting, which a CPU may allow without forcing it,
/// and hv's ownership of its CR0 and CR4 bits, in real mode with its code segment at `CODE_GPA`.
fn child_block(vmx: &Cpu, filter: &Filter, region: *mut Region) -> Block {
    // SAFETY: no CPU uses the VP's VMCS region yet.
    unsafe { (*region).0[0] = vmx.caps().revision() };
    let (host, _) = vmx.host();
    // SAFETY: the region is the VP's VMCS region, which starts with the revision identifier, and
    // no other block uses it.
    let mut block = unsafe { Block::new(vmx.caps(), host, physical(region as u64), filter, true) };
    block.set_translation(page(EPT_PML4), CHILD_VP_TAG);
    // The child's HLT must exit, as `run` expects.
    block.set_intercepts(
        Intercepts {
            nmi: true,
            hlt: true,
            ..vmx.capabilities().forced
        }
        .for_child(),
    );
    let owned = |mask| Owned { mask, shadow: 0 };
    block.set_cr_ownership(owned(CHILD_CR0), owned(CHILD_CR4));
    block.set_reg(Reg::Base(Segment::Cs), CODE_GPA);
    block
}

/// Puts the VP of control block `block`, with its record in frame `record` and its XSAVE area in
/// frame `area`, idle in slot `i` of partition 0 of `directory`.
fn park(
    directory: &Directory<Record<Block>, Image>,
    i: u64,
    record: *mut Frame,
    area: *mut Area,
    block: Block,
) {
    // SAFETY: the frame is the VP's area, and nothing reads it yet.
    unsafe { (*area).0 = reset_area(RESET_FEATURES) };
    // The smoke's host answers CPUID itself, so the record names no run page or CPUID table.
    let record_of = Record::new(
        block,
        [0; 2],
        physical(area as u64),
        Tracked::assume_new(),
        0,
        Tracked::assume_new(),
        false,
    );
    // SAFETY: the frame is the record's, and nothing reads it yet.
    unsafe { (*record).0.write(record_of) };
    let slot = directory.slot(0, i);
    // The record's frame holds the record, and the directory owns it from now on.
    let Ok(vp) = slot.create(physical(record as u64), Tracked::assume_new()) else {
        stop::fatal(|| error!("child: slot {i} isn't empty"));
    };
    slot.park(vp);
}

/// The directory, once the bootstrap processor built it.
fn directory() -> &'static Directory<Record<Block>, Image> {
    if !BUILT.load(Ordering::Acquire) {
        stop::fatal(|| error!("child: the child isn't built"));
    }
    let directory = &raw const DIRECTORY;
    // SAFETY: the directory doesn't change once built.
    match unsafe { &*directory } {
        Some(d) => d,
        None => stop::fatal(|| error!("child: no directory")),
    }
}

/// What a dispatch did: why hv stopped, how many CPUIDs hv answered, the raw reason of the last
/// exit that reached the processor, if any did, and whether its last entry ran the VP, which then
/// exited for an exception: an exit of basic reason 0 that no NMI caused.
#[derive(Clone, Copy, Debug)]
struct Ran {
    stop: Stop,
    cpuids: u32,
    last: Option<u32>,
    by_exception: bool,
}

/// Dispatches the child's VP `vp` on the CPU with index `index`, `vmx`, which remembers the children
/// that it ran in `binding`, and says what the dispatch did.
fn go_vp(index: u32, vmx: &mut Cpu, binding: &mut Binding, vp: u64) -> Ran {
    let directory = directory();
    let slot = directory.slot(0, vp);
    let mut host = Smoke {
        vp,
        ..Smoke::default()
    };
    let (outcome, shut) = dispatch(
        vmx,
        binding,
        slot,
        vp,
        &mut host,
        directory.msr_rules(),
        Ghost::assume_new(),
    );
    if let Some(claim) = shut {
        let _token = slot.park_shut(claim);
        stop::fatal(|| error!("child: CPU {index}: the VP shut down"));
    }
    match outcome {
        Ok(stop) => Ran {
            stop,
            cpuids: host.cpuids,
            last: host.last,
            by_exception: host.entries == host.exits
                && !host.last_nmi
                && host.last.is_some_and(|r| r & 0xffff == 0),
        },
        Err(refused) => stop::fatal(|| error!("child: CPU {index}: refused: {refused:?}")),
    }
}

/// Dispatches the child's first VP, as `go_vp` does.
fn go(index: u32, vmx: &mut Cpu, binding: &mut Binding) -> Ran {
    go_vp(index, vmx, binding, 0)
}

/// Dispatches the child's VP until hv returns for something other than a physical interrupt, an
/// NMI, or a held-back entry, and checks that it's `expected`. A return that `expected` names as
/// `Interrupted` counts only after `HANDLED_LIMIT` CPUIDs, the bound that it checks.
fn expect(index: u32, vmx: &mut Cpu, binding: &mut Binding, expected: Stop) -> Stop {
    for _ in 0..16 {
        let ran = go(index, vmx, binding);
        let stop = ran.stop;
        let early = stop == Stop::Interrupted
            && (expected != Stop::Interrupted || ran.cpuids < HANDLED_LIMIT);
        if !early {
            if stop != expected {
                stop::fatal(|| error!("child: CPU {index}: {ran:?}, expected {expected:?}"));
            }
            return stop;
        }
    }
    stop::fatal(|| error!("child: CPU {index}: interrupted again and again"))
}

/// The VMM's part of an exit for it: it completes the instruction that exited, from CPU `me`.
fn complete_for_vmm(me: u32, info: ExitInfo) {
    let slot = directory().slot(0, 0);
    let Ok(mut vp) = slot.hold(u64::from(me)) else {
        stop::fatal(|| error!("child: the VP isn't idle"));
    };
    complete(&mut vp.get_mut().block, info.insn_len);
    slot.park(vp);
}

/// Builds the child on the bootstrap processor, `cpu`, and dispatches it there: until its port
/// access, until its HLT, and then until hv has handled 64 exits in a row.
///
/// # Safety
///
/// `cpu` is the bootstrap processor's data, before it comes online.
pub unsafe fn run(cpu: &PerCpu) {
    // SAFETY: as the caller guarantees, the CPU isn't online, so nothing else uses its VMX state.
    let Some(vmx) = (unsafe { cpu.vmx_mut() }) else {
        stop::fatal(|| error!("child: CPU {}: not in VMX operation", cpu.index));
    };
    build(vmx);
    let index = cpu.index;
    let mut binding = Binding {
        cpu: u64::from(index),
        last: None,
    };
    let io = expect(index, vmx, &mut binding, Stop::Exit(port_exit()));
    if let Stop::Exit(info) = io {
        complete_for_vmm(index, info);
    }
    info!("child: CPU {index}: exit for the VMM: port E9h");
    let hlt = ExitInfo {
        exit: Exit::Hlt,
        insn_len: 1,
        interrupted: None,
        // HLT's basic exit reason (SDM Vol. 3C, Appendix C).
        reason: 12,
    };
    expect(index, vmx, &mut binding, Stop::Exit(hlt));
    info!("child: CPU {index}: exit for the VMM: HLT");
    rejoin(index, vmx, &mut binding);
}

/// The child's port write as its exit reports it.
fn port_exit() -> ExitInfo {
    ExitInfo {
        exit: Exit::PortIo {
            port: 0xe9,
            size: 1,
            write: true,
            string: false,
            rep: false,
        },
        insn_len: 2,
        interrupted: None,
        // An I/O instruction's basic exit reason (SDM Vol. 3C, Appendix C).
        reason: 30,
    }
}

/// Dispatches the child on the CPU with index `index`, `vmx`, where it loops on CPUID, and checks
/// that hv returns after 64 exits that it handled.
fn rejoin(index: u32, vmx: &mut Cpu, binding: &mut Binding) {
    expect(index, vmx, binding, Stop::Interrupted);
    info!("child: CPU {index}: back after {HANDLED_LIMIT} exits that hv handled");
}

/// Dispatches the child on `cpu` as it starts, or on the bootstrap processor once the APs are
/// online, so the VP migrates to it, and checks that hv returns after 64 exits that it handled.
///
/// # Safety
///
/// `cpu` is the data of the CPU that runs this, and nothing else holds its VMX state.
pub unsafe fn migrate(cpu: &PerCpu) {
    // SAFETY: as the caller guarantees.
    let Some(vmx) = (unsafe { cpu.vmx_mut() }) else {
        stop::fatal(|| error!("child: CPU {}: not in VMX operation", cpu.index));
    };
    let mut binding = Binding {
        cpu: u64::from(cpu.index),
        last: None,
    };
    rejoin(cpu.index, vmx, &mut binding);
}

/// The vector of the interrupt that the CPU sends itself while the child runs.
const VECTOR: u32 = 0xef;

/// The first of the x2APIC's interrupt-request registers, 32 vectors each.
const IRR_MSR: u32 = 0x820;

/// Whether `VECTOR` waits in this CPU's local APIC.
fn requested() -> bool {
    // SAFETY: in x2APIC mode the interrupt-request registers are read-only MSRs.
    let irr = unsafe { msr::read(IRR_MSR + VECTOR / 32) };
    irr & (1 << (VECTOR % 32)) != 0
}

/// Sends `cpu` a fixed interrupt, which waits while hv runs with interrupts disabled, and then
/// dispatches the child: the interrupt ends the run at its first entry, and since hv doesn't
/// acknowledge interrupts on exits, it still waits in the local APIC afterwards, for the root to
/// take when hv enters it.
///
/// # Safety
///
/// As for `migrate`.
pub unsafe fn interrupt(cpu: &PerCpu) {
    // SAFETY: as the caller guarantees.
    let Some(vmx) = (unsafe { cpu.vmx_mut() }) else {
        stop::fatal(|| error!("child: CPU {}: not in VMX operation", cpu.index));
    };
    let index = cpu.index;
    let mut binding = Binding {
        cpu: u64::from(index),
        last: None,
    };
    // A fixed interrupt to this CPU itself: the self shorthand, level assert, and the vector.
    apic::send(Icr((1 << 18) | (1 << 14) | u64::from(VECTOR)));
    while !requested() {
        hv_intrinsics::cpu::pause();
    }
    // An entry that the gate held back left nothing behind but the interrupt: try again.
    let mut ran = go(index, vmx, &mut binding);
    for _ in 0..16 {
        if ran.stop != Stop::Interrupted || ran.last.is_some() {
            break;
        }
        ran = go(index, vmx, &mut binding);
    }
    // The run's only exit must be the interrupt's (basic exit reason 1, SDM Vol. 3C, Appendix C),
    // with no CPUID answered first.
    if ran.stop != Stop::Interrupted || ran.last != Some(1) || ran.cpuids != 0 || !requested() {
        stop::fatal(|| error!("child: CPU {index}: {ran:?} with the interrupt sent"));
    }
    info!("child: CPU {index}: a physical interrupt ended the run, and waits for the root");
}

/// How many times the bootstrap processor dispatches the second VP, in its #DB delivery loop.
const LOOP_RUNS: u32 = 3;

/// DR6's B0: DR0's breakpoint was hit.
const DR6_B0: u64 = 1 << 0;

/// Dispatches the child's second VP on `cpu`, which ends up in a #DB delivery loop: each #DB that
/// hv reflects raises another as the processor delivers it. Each dispatch must still return the CPU
/// to the root, through hv's bounds: after a reflected exception that interrupted a delivery, or
/// after 64 exits that hv handled. `LOOP_RUNS` dispatches that those bounds ended must come back,
/// and DR6 then shows the breakpoint's hits.
///
/// # Safety
///
/// As for `migrate`.
pub unsafe fn delivery_loop(cpu: &PerCpu) {
    // SAFETY: as the caller guarantees.
    let Some(vmx) = (unsafe { cpu.vmx_mut() }) else {
        stop::fatal(|| error!("child: CPU {}: not in VMX operation", cpu.index));
    };
    let index = cpu.index;
    let mut binding = Binding {
        cpu: u64::from(index),
        last: None,
    };
    // A physical interrupt, an NMI, or a held-back entry can end a dispatch too: only the
    // dispatches that hv's bounds ended, after an exception's exit, count, and the others go again.
    let mut runs = 0;
    for _ in 0..LOOP_RUNS * 16 {
        let ran = go_vp(index, vmx, &mut binding, 1);
        if ran.stop != Stop::Interrupted {
            stop::fatal(|| error!("child: CPU {index}: the delivery loop stopped with {ran:?}"));
        }
        if ran.by_exception {
            runs += 1;
            if runs == LOOP_RUNS {
                break;
            }
        }
    }
    if runs < LOOP_RUNS {
        stop::fatal(|| error!("child: CPU {index}: the delivery loop's runs were cut short"));
    }
    let slot = directory().slot(0, 1);
    let Ok(mut vp) = slot.hold(u64::from(index)) else {
        stop::fatal(|| error!("child: the looping VP isn't idle"));
    };
    let (dr6, rsp) = (
        vp.get_mut().block.reg(Reg::Dr6),
        vp.get_mut().block.reg(Reg::Gpr(4)),
    );
    slot.park(vp);
    if dr6 & DR6_B0 == 0 {
        stop::fatal(|| error!("child: CPU {index}: no breakpoint hit, DR6 {dr6:#x}"));
    }
    // Each delivery that completed pushed 6 bytes from the stack's top, at the page's end.
    let deliveries = 0x1000u64.wrapping_sub(rsp) / 6;
    info!(
        "child: CPU {index}: a #DB delivery loop returned to the root {LOOP_RUNS} times, after \
         {deliveries} deliveries"
    );
}
