// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child on the BSP while an AP commands the SMI handler. The child's VP has a value of its own in
//! every general-purpose register, and counts its turns of a loop in its memory, so that the AP
//! gives each command while the VP runs. The handler runs on the BSP too, where it changes the
//! registers that it finds, and notes them: it must find none of the VP's, and the VP must keep them
//! all.

use core::array;
use core::sync::atomic::{AtomicU32, Ordering};

use hv_abi::hypercall::{CallCode, Status};
use hv_abi::memory::Access;
use hv_abi::register::RegisterName;
use hv_abi::vp::DispatchOutcome;

use super::handler;
use super::{CALL_US, COMMANDS, IDS, came_to, finds_only_commands, pattern};
use crate::child::{
    Pages, RunPage, dispatch, fast, set_cpuid, set_registers, status, unmap, withdraw,
};
use crate::harness::Harness;
use crate::hypercall::{self, Frames};
use crate::{apic, irq, smp, time, x86};

/// The pages that the case deposits in hv's pool, for the child's metadata.
static POOL: Frames<32> = Frames::new();
/// The child's pages, which it maps from its guest page 0 on: the page tables, which map its first 2
/// MiB to themselves, its code, and the count of its turns.
static SHARED: Pages<PAGES> = Pages::new();
const PAGES: usize = 5;
const PML4: usize = 0;
const PDPT: usize = 1;
const PD: usize = 2;
const CODE: usize = 3;
const COUNT: usize = 4;
static RUN: RunPage = RunPage::new();

/// The page tables' entries: present and writable, and a 2 MiB page's, with PS too.
const TABLE: u64 = 0x3;
const LARGE: u64 = 0x83;
/// The VP's 64-bit state: CR0 (PE, ET, NE, and PG), CR4 (PAE), EFER (LME and LMA), and CS; and
/// CPUID.80000001H:EDX.LM, which its table reports so that its EFER may set LME and LMA.
const LONG_CR0: u64 = 0x8000_0031;
const LONG_CR4: u64 = 0x20;
const LONG_EFER: u64 = 0x500;
const LONG_CS: u64 = 0xffff_ffff | 8 << 32 | 0xa09b << 48;
const LONG_MODE: u32 = 1 << 29;
/// `inc dword ptr [4000h]`, then `jmp` back to it: a loop that uses no register.
const LOOP: [u8; 9] = [0xff, 0x04, 0x25, 0x00, 0x40, 0x00, 0x00, 0xeb, 0xf7];
/// How long the VP may take to count a turn, in microseconds.
const TURN_US: u64 = 5_000_000;

/// Whether the AP is done with its commands.
static DONE: AtomicU32 = AtomicU32::new(0);

/// RSP's place among the registers of the VP's register page.
const RSP: usize = 4;

/// What the VP has in register `i` of its register page.
fn mark(i: usize) -> u64 {
    0xc41d_c41d_0000_0000 | (i as u64) << 16 | 0x9669
}

pub fn run(h: &mut Harness) {
    if !hypercall::ready(h, "a child's registers and the SMI handler") {
        return;
    }
    let (child, built) = setup();
    h.check("a child gets its pages, and a VP in 64-bit mode", built);
    if let Some(child) = child.filter(|_| built) {
        commands_at(h, child);
    }
    if let Some(child) = child {
        let deleted = status(fast(CallCode::DELETE_VP, child, 0)) == Status::SUCCESS
            && (0..PAGES).all(|i| unmap(child, i as u64) == Status::SUCCESS)
            && status(fast(CallCode::DELETE_PARTITION, child, 0)) == Status::SUCCESS;
        h.check("the child goes", deleted);
    }
    withdraw(h, &POOL);
}

/// The AP gives [`COMMANDS`] commands, each once the child has run on the BSP since the last one.
fn commands_at(h: &mut Harness, child: u64) {
    handler::expect(1 << 0);
    let runs = handler::runs();
    DONE.store(0, Ordering::Release);
    let bsp = apic::id();
    let ap = IDS[1].load(Ordering::Relaxed);
    let mut runs_ended = smp::post(0, ap, at_child).is_some();
    let mut dispatches = 0_u32;
    while runs_ended && DONE.load(Ordering::Acquire) == 0 {
        runs_ended = dispatch(child, 0) == Ok(DispatchOutcome::INTERRUPTED);
        dispatches += 1;
        x86::sti();
        x86::cli();
    }
    let ran = smp::join(0, at_child, CALL_US) && handler::settled();
    // The AP's interrupt may come only now.
    x86::sti();
    time::wait_for(TURN_US, || irq::taken(bsp) != 0);
    x86::cli();
    h.check(
        format_args!("{COMMANDS} commands of cpu {ap} reach a child that runs on the BSP"),
        runs_ended && ran && came_to(runs, COMMANDS),
    );
    crate::console::println!("child: {dispatches} dispatches");
    let seen = handler::seen(0);
    h.check(
        "the handler finds the commands, and none of the child's registers",
        finds_only_commands(&[1]),
    );
    // SAFETY: hv writes the register page only while a dispatch runs.
    let kept: [u64; 16] = unsafe { (&raw const (*RUN.registers()).gp).read_volatile() };
    h.check(
        "the child keeps its registers",
        (0..16).filter(|&i| i != RSP).all(|i| kept[i] == mark(i)),
    );
    crate::console::println!("child: the handler found on the BSP {seen:#x?}");
    crate::console::println!("child: the child has {kept:#x?}");
}

/// Gives [`COMMANDS`] commands, each once the child has counted on since the last one, and then
/// interrupts the BSP, which ends the child's run.
fn at_child() {
    let count = SHARED.page(COUNT).cast::<u32>();
    // SAFETY: the page is the child's memory, which this payload keeps, and only reads.
    let turns = || unsafe { count.read_volatile() };
    for _ in 0..COMMANDS {
        let before = turns();
        if !time::wait_for(TURN_US, || turns() != before) {
            break;
        }
        // SAFETY: the payload's handler takes the command, and changes only the BSP's registers.
        unsafe { handler::smi_command(&mut pattern()) };
    }
    DONE.store(1, Ordering::Release);
    // SAFETY: the interrupt only runs irq's handler, which counts it.
    let _ = unsafe { apic::send(IDS[0].load(Ordering::Relaxed), irq::VECTOR as u32) };
}

/// Creates the child, with VP 0 in 64-bit mode at its loop. Returns the child, if it exists, and
/// whether every step succeeded.
fn setup() -> (Option<u64>, bool) {
    let frames: [u64; 32] = array::from_fn(|i| POOL.frame(i));
    // SAFETY: the payload never touches POOL's pages.
    let (deposited, _) = unsafe { hypercall::deposit(0, &frames) };
    let Ok(child) = hypercall::create(0) else {
        return (None, false);
    };
    SHARED.write(PML4, (0, ((PDPT as u64) << 12 | TABLE).to_le_bytes()));
    SHARED.write(PDPT, (0, ((PD as u64) << 12 | TABLE).to_le_bytes()));
    SHARED.write(PD, (0, LARGE.to_le_bytes()));
    SHARED.write(CODE, (0, LOOP));
    let long = [
        (RegisterName::CR0, LONG_CR0, 0),
        (RegisterName::CR3, (PML4 as u64) << 12, 0),
        (RegisterName::CR4, LONG_CR4, 0),
        (RegisterName::EFER, LONG_EFER, 0),
        (RegisterName::CS, 0, LONG_CS),
        (RegisterName::RIP, (CODE << 12) as u64, 0),
    ];
    let marks: [_; 16] =
        array::from_fn(|i| (RegisterName(RegisterName::RAX.0 + i as u32), mark(i), 0));
    let vp = RUN.create_vp(child, 0) == Status::SUCCESS
        && set_cpuid(child, 0, &[[0x8000_0001, 0, 0, 0, 0, LONG_MODE]]) == Status::SUCCESS
        && set_registers(child, &long) == Status::SUCCESS
        && set_registers(child, &marks) == Status::SUCCESS;
    let all = Access::READ.0 | Access::WRITE.0 | Access::EXECUTE.0;
    let mapped = (0..PAGES).all(|i| SHARED.map(child, i as u64, i, all) == Status::SUCCESS);
    let finalized = status(fast(CallCode::FINALIZE_PARTITION, child, 0)) == Status::SUCCESS;
    let built = deposited == Status::SUCCESS && vp && mapped && finalized;
    (Some(child), built)
}
