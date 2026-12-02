// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The child smoke test, the test hook of the `child-smoke` scenario: hv runs a child's VP through
//! hv-vp's `dispatch`, as DispatchVp does for the root, on every CPU in turn, so that the VP
//! migrates from CPU to CPU. The child is a real-mode guest under an EPT that maps only its code
//! page, with a child's control block (its forced intercepts: external interrupts, NMIs, #AC, #DB,
//! RDPMC, and CR8, and hv's ownership of the child's bits of CR0 and CR4) and a filter that sends
//! every port access to its VMM. Its code writes port E9h, which goes to the VMM (the smoke test,
//! which completes it), halts, which goes to the VMM too, and then loops on CPUID, which hv handles
//! itself, so every later dispatch returns once hv has handled 64 exits in a row. The bootstrap
//! processor builds the child and dispatches it three times, each AP dispatches it once as it
//! starts, and the bootstrap processor dispatches it once more after the APs, and then again with
//! an interrupt waiting, which ends the run and stays for the root.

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
use hv_vp::child::{Events, Handled, Host, Stop, Windows};
use hv_vp::directory::{Directory, Records};
use hv_vp::dispatch::{Binding, CHILD_VPID, dispatch};
use hv_vp::record::Record;
use hv_vp::root::complete;
use vstd::prelude::{Ghost, Tracked};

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

/// The frame that holds the child VP's record.
#[repr(C, align(4096))]
struct Frame(MaybeUninit<Record<Block>>);

static mut RECORD: Frame = Frame(MaybeUninit::uninit());

/// The directory of the child's VPs: one partition, with VP 0, once the bootstrap processor has
/// built them (`BUILT`).
static mut DIRECTORY: Option<Directory<Record<Block>, Image>> = None;

static BUILT: AtomicBool = AtomicBool::new(false);

/// The child's code, at the start of its page: OUT E9h, AL; HLT; then CPUID in a loop.
const CHILD_CODE: [u8; 7] = [0xe6, 0xe9, 0xf4, 0x0f, 0xa2, 0xeb, 0xfc];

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
    fn exec_address(frame: u64) -> *mut Record<Block> {
        linear(frame) as *mut Record<Block>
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

/// hv's side of the child's runs: no events or windows, translations that never change, NMIs
/// that go to hv's NMI handler, and CPUID, which hv answers with zeros.
struct Smoke;

impl Host<Block> for Smoke {
    fn events(&mut self) -> Events {
        Events {
            nmi: false,
            interrupt: None,
        }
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

    fn refresh(&mut self) -> bool {
        true
    }

    fn nmi(&mut self) {
        // SAFETY: the loop calls this right after the NMI's exit, before anything unblocks NMIs.
        unsafe { crate::root::reflect_nmi() };
    }

    fn covered(&self, _: u32) -> bool {
        false
    }

    fn spurious(&mut self, _: u64, _: Rights) -> bool {
        false
    }

    fn handle(&mut self, rec: &mut Record<Block>, info: ExitInfo) -> Handled {
        if info.exit != Exit::Cpuid {
            return Handled::Vmm;
        }
        for r in 0..4 {
            rec.block.set_reg(Reg::Gpr(r), 0);
        }
        complete(&mut rec.block, info.insn_len);
        Handled::Done
    }
}

/// Builds the child on the bootstrap processor, `vmx`: its EPT, which maps its code page to
/// itself, its bitmaps, its control block in `VMCS`, its record in `RECORD`, and the directory,
/// with the VP idle in partition 0's slot 0.
fn build(vmx: &Cpu) {
    let code = page(CODE);
    let entries = [
        (EPT_PML4, (code >> 39) & 0x1ff, page(EPT_PDPT) | 0x7),
        (EPT_PDPT, (code >> 30) & 0x1ff, page(EPT_PD) | 0x7),
        (EPT_PD, (code >> 21) & 0x1ff, page(EPT_PT) | 0x7),
        (EPT_PT, (code >> 12) & 0x1ff, code | 0x37),
    ];
    let pages = &raw mut PAGES;
    for (table, index, entry) in entries {
        // SAFETY: only the bootstrap processor writes the pages, before any CPU runs the child.
        unsafe { (*pages)[table].0[index as usize] = entry };
    }
    // SAFETY: as above.
    let bytes = unsafe { &mut *(&raw mut (*pages)[CODE]).cast::<[u8; 4096]>() };
    bytes[..CHILD_CODE.len()].copy_from_slice(&CHILD_CODE);
    let bitmaps = &raw mut BITMAPS;
    // SAFETY: as above, for the child's bitmaps.
    unsafe { (*bitmaps).fill(&Ports) };
    // SAFETY: the bitmaps don't change from now on, and they're in hv's image, at this address.
    let filter = unsafe { Filter::new(&*bitmaps, physical(bitmaps as u64)) };
    let region = &raw mut VMCS;
    // SAFETY: no CPU uses the child's VMCS region yet.
    unsafe { (*region).0[0] = vmx.caps().revision() };
    let (host, _) = vmx.host();
    // SAFETY: the region is the child's VMCS region, which starts with the revision identifier,
    // and no other block uses it.
    let mut block = unsafe { Block::new(vmx.caps(), host, physical(region as u64), &filter, true) };
    block.set_translation(page(EPT_PML4), CHILD_VPID);
    block.set_intercepts(
        Intercepts {
            nmi: true,
            ..vmx.capabilities().forced
        }
        .for_child(),
    );
    let owned = |mask| Owned { mask, shadow: 0 };
    block.set_cr_ownership(owned(CHILD_CR0), owned(CHILD_CR4));
    block.set_reg(Reg::Base(Segment::Cs), code);
    let record = &raw mut RECORD;
    // SAFETY: the frame is the record's, and nothing reads it yet.
    unsafe { (*record).0.write(Record::new(block)) };
    let directory = Directory::new(1);
    let slot = directory.slot(0, 0);
    // The record's frame holds the record, and the directory owns it from now on.
    let Ok(vp) = slot.create(physical(record as u64), Tracked::assume_new()) else {
        stop::fatal(|| error!("child: slot 0 isn't empty"));
    };
    slot.park(vp);
    let directory_slot = &raw mut DIRECTORY;
    // SAFETY: only the bootstrap processor writes the directory, before any CPU reads it.
    unsafe { *directory_slot = Some(directory) };
    BUILT.store(true, Ordering::Release);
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

/// Dispatches the child's VP on the CPU with index `index`, `vmx`, which remembers the children
/// that it ran in `binding`, and returns why hv stopped.
fn go(index: u32, vmx: &mut Cpu, binding: &mut Binding) -> Stop {
    let slot = directory().slot(0, 0);
    match dispatch(vmx, binding, slot, 0, 0, &mut Smoke, Ghost::assume_new()) {
        Ok(stop) => stop,
        Err(refused) => stop::fatal(|| error!("child: CPU {index}: refused: {refused:?}")),
    }
}

/// Dispatches the child's VP until hv returns for something other than a physical interrupt, and
/// checks that it's `expected`.
fn expect(index: u32, vmx: &mut Cpu, binding: &mut Binding, expected: Stop) -> Stop {
    for _ in 0..16 {
        let stop = go(index, vmx, binding);
        if stop != Stop::Interrupted || expected == Stop::Interrupted {
            if stop != expected {
                stop::fatal(|| error!("child: CPU {index}: {stop:?}, expected {expected:?}"));
            }
            return stop;
        }
    }
    stop::fatal(|| error!("child: CPU {index}: interrupted again and again"))
}

/// The VMM's part of an exit for it: it completes the instruction that exited.
fn complete_for_vmm(info: ExitInfo) {
    let slot = directory().slot(0, 0);
    let Ok(mut vp) = slot.hold() else {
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
        complete_for_vmm(info);
    }
    info!("child: CPU {index}: exit for the VMM: port E9h");
    let hlt = ExitInfo {
        exit: Exit::Hlt,
        insn_len: 1,
        interrupted: None,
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
    let stop = go(index, vmx, &mut binding);
    if stop != Stop::Interrupted || !requested() {
        stop::fatal(|| error!("child: CPU {index}: {stop:?} with the interrupt sent"));
    }
    info!("child: CPU {index}: a physical interrupt ended the run, and waits for the root");
}
