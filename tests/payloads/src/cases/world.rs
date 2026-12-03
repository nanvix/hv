// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The world switch (docs/abi.md, `DispatchVp`; `world-switch`): the root runs a child's VP on its
//! own CPU. The case builds a child with one VP in its reset state, whose code at the reset vector
//! writes a byte to port E9h and then spins, and checks that:
//! - the port write ends the dispatch with an exit message for the VMM;
//! - a physical interrupt that arrives while the VP spins ends the dispatch with nothing for the
//!   VMM, and reaches the root;
//! - a VP that single-steps through its own #DB handler, an exit for every instruction, doesn't
//!   keep the CPU from the root: hv returns it after 64 exits that it handled itself.

use core::cell::UnsafeCell;

use hv_abi::hypercall::{CallCode, Control, PAGE_SIZE, Status};
use hv_abi::memory::Access;
use hv_abi::message::{AccessType, IoPortIntercept, MessageType};
use hv_abi::run_page::{ControlPage, RegisterPage};
use hv_abi::vp::DispatchOutcome;

use crate::harness::Harness;
use crate::hypercall::{self, Frames, Regs};
use crate::{apic, catch, irq, time, x86};

/// The pages that the case deposits in hv's pool, for the child's metadata: its EPT tables, and
/// its VP's control block, XSAVE area, and CPUID table.
static POOL: Frames<32> = Frames::new();

#[repr(C, align(4096))]
struct Page([u8; PAGE_SIZE]);

/// The root pages that the case shares with hv and the child: the VP's run page, then the child's
/// low page and its reset page.
struct Shared(UnsafeCell<[Page; 4]>);

// SAFETY: only the BSP's cases use the pages, one call at a time.
unsafe impl Sync for Shared {}

static SHARED: Shared = Shared(UnsafeCell::new([const { Page([0; PAGE_SIZE]) }; 4]));

/// The pages of [`SHARED`].
const CONTROL: usize = 0;
const REGISTERS: usize = 1;
const LOW: usize = 2;
const RESET: usize = 3;

/// The guest pages of the low page, which holds the real-mode IVT and the stack, and of the reset
/// page, which holds the code.
const LOW_PAGE: u64 = 0;
const RESET_PAGE: u64 = 0xf_ffff;
/// The code at F000:F000, the reset page's first byte: `mov al, 42h; out E9h, al; jmp $`.
const CODE: [u8; 6] = [0xb0, 0x42, 0xe6, 0xe9, 0xeb, 0xfe];
/// The port that the code writes, the byte that it writes, and the IPs of the `out` and the spin.
const PORT: u16 = 0xe9;
const BYTE: u64 = 0x42;
const OUT_IP: u64 = 0xf002;
const SPIN_IP: u64 = 0xf004;
/// The #DB handler at F000:F010, `iret`, and the IVT's #DB entry at linear address 4, which points
/// to it.
const HANDLER: (usize, [u8; 1]) = (0x10, [0xcf]);
const DB_ENTRY: (usize, [u8; 4]) = (4, [0x10, 0xf0, 0x00, 0xf0]);
/// The reset vector at F000:FFF0: `jmp near F000h`.
const RESET_VECTOR: (usize, [u8; 3]) = (0xff0, [0xe9, 0x0d, 0xf0]);
/// The stack pointer that the #DB loop starts with: the low page's top.
const STACK: u64 = 0x1000;
/// RFLAGS with TF, and its reserved bit 1.
const SINGLE_STEP: u64 = 0x102;

/// The 8259s' mask registers, and the x2APIC's timer registers.
const PIC_MASKS: [u16; 2] = [0x21, 0xa1];
const LVT_TIMER: u32 = 0x832;
const TIMER_INITIAL: u32 = 0x838;
const TIMER_DIVIDE: u32 = 0x83e;
/// The timer's count, at the APIC timer's undivided rate: a few milliseconds.
const TIMER_COUNT: u64 = 1 << 20;
/// How long the case waits for the timer's interrupt to reach the root, in microseconds.
const TIMER_WAIT_US: u64 = 1_000_000;
/// How many times the case dispatches the single-stepping VP.
const DB_RUNS: usize = 3;

pub fn run(h: &mut Harness) {
    if !hypercall::ready(h, "the world switch") {
        return;
    }
    let (child, built) = setup(h);
    if let Some(child) = child.filter(|_| built) {
        exit_to_vmm(h, child);
        interrupt(h, child);
        db_loop(h, child);
    }
    if let Some(child) = child {
        teardown(h, child);
    }
}

/// Builds the child: deposits [`POOL`], creates the child and its VP 0, writes and maps its two
/// pages, and finalizes it. Returns the child, if it exists, and whether every step succeeded.
fn setup(h: &mut Harness) -> (Option<u64>, bool) {
    let frames: [u64; 32] = core::array::from_fn(|i| POOL.frame(i));
    // SAFETY: the payload never touches POOL's pages.
    let (deposited, _) = unsafe { hypercall::deposit(0, &frames) };
    h.check(
        "DepositMemory gives hv's pool the pages for a child",
        deposited == Status::SUCCESS,
    );
    let child = hypercall::create(0);
    h.check("CreatePartition creates a child", child.is_ok());
    let Ok(child) = child else {
        return (None, false);
    };
    write(LOW, DB_ENTRY);
    write(RESET, (0, CODE));
    write(RESET, HANDLER);
    write(RESET, RESET_VECTOR);
    let input = [child, 0, frame(CONTROL), frame(REGISTERS)];
    // SAFETY: CreateVp makes the run page's frames the VP's, which the case only reads and
    // writes as hv's run page.
    let created = status(unsafe { hypercall::paged(Control::simple(CallCode::CREATE_VP), input) });
    h.check(
        "CreateVp creates VP 0 in its reset state, with its run page",
        created == Status::SUCCESS,
    );
    let mapped = [(LOW_PAGE, LOW), (RESET_PAGE, RESET)]
        .into_iter()
        .all(|(page, i)| map(child, page, frame(i)) == Status::SUCCESS);
    h.check(
        "MapGpaPages maps the child's low page and reset page",
        mapped,
    );
    let finalized = status(fast(CallCode::FINALIZE_PARTITION, child, 0));
    h.check(
        "FinalizePartition ends the child's setup",
        finalized == Status::SUCCESS,
    );
    let built = deposited == Status::SUCCESS
        && created == Status::SUCCESS
        && mapped
        && finalized == Status::SUCCESS;
    (Some(child), built)
}

/// The port write ends the dispatch with an exit for the VMM, whose message describes it.
fn exit_to_vmm(h: &mut Harness, child: u64) {
    let outcome = dispatch(child);
    let message = control().message;
    h.check(
        "DispatchVp returns EXIT at the VP's port write",
        outcome == Ok(DispatchOutcome::EXIT),
    );
    // SAFETY: the payload holds at least an IoPortIntercept, which is plain data.
    let io = unsafe {
        message
            .payload
            .as_ptr()
            .cast::<IoPortIntercept>()
            .read_unaligned()
    };
    h.check(
        "the exit message is the port write, with its port, byte, and instruction",
        message.header.kind == MessageType::X64_IO_PORT_INTERCEPT
            && io.port == PORT
            && io.header.access_type == AccessType::WRITE
            && io.rax & 0xff == BYTE
            && io.header.rip == OUT_IP
            && io.header.instruction_length_and_cr8 & 0xf == 2,
    );
}

/// A physical interrupt ends a dispatch of the spinning VP with nothing for the VMM, and stays
/// pending for the root, which takes it.
fn interrupt(h: &mut Harness, child: u64) {
    // The VMM completes the port write.
    set_rip(SPIN_IP);
    for port in PIC_MASKS {
        // SAFETY: masking the 8259's inputs only keeps their interrupts away.
        unsafe { x86::outb(port, 0xff) };
    }
    let id = apic::id();
    let before = irq::taken(id);
    // SAFETY: a one-shot timer interrupt on irq's vector, which its handler counts and acknowledges.
    let armed = unsafe {
        catch::wrmsr(TIMER_DIVIDE, 0b1011)
            .and_then(|()| catch::wrmsr(LVT_TIMER, irq::VECTOR))
            .and_then(|()| catch::wrmsr(TIMER_INITIAL, TIMER_COUNT))
    };
    h.check("the root arms its APIC timer", armed.is_ok());
    let outcome = dispatch(child);
    x86::sti();
    let taken = time::wait_for(TIMER_WAIT_US, || irq::taken(id) > before);
    x86::cli();
    h.check(
        "a physical interrupt ends the dispatch with INTERRUPTED",
        outcome == Ok(DispatchOutcome::INTERRUPTED),
    );
    h.check("the interrupt reaches the root", taken);
    h.check("the VP still spins", registers_rip() == SPIN_IP);
}

/// A VP that single-steps, each step a #DB that hv reflects, returns the CPU to the root.
fn db_loop(h: &mut Harness, child: u64) {
    let registers = registers();
    // SAFETY: the register page is the VP's, which hv rewrote when the last dispatch ended, and no
    // dispatch runs now.
    unsafe {
        let mut gp = (&raw const (*registers).gp).read_volatile();
        gp[4] = STACK;
        (&raw mut (*registers).gp).write_volatile(gp);
        (&raw mut (*registers).rflags).write_volatile(SINGLE_STEP);
        let dirty = (&raw const (*registers).dirty).read_volatile();
        (&raw mut (*registers).dirty).write_volatile(
            dirty | RegisterPage::DIRTY_GENERAL_PURPOSE | RegisterPage::DIRTY_FLAGS,
        );
    }
    let returned = (0..DB_RUNS).all(|_| dispatch(child) == Ok(DispatchOutcome::INTERRUPTED));
    h.check(
        "a VP in a #DB loop doesn't keep the CPU: each dispatch returns INTERRUPTED",
        returned,
    );
}

/// Deletes the VP, unmaps the child's pages, deletes the child, and withdraws the pool's pages.
fn teardown(h: &mut Harness, child: u64) {
    let deleted = status(fast(CallCode::DELETE_VP, child, 0));
    h.check("DeleteVp deletes the idle VP", deleted == Status::SUCCESS);
    let unmapped = [LOW_PAGE, RESET_PAGE]
        .into_iter()
        .all(|page| unmap(child, page) == Status::SUCCESS);
    h.check("UnmapGpaPages unmaps the child's pages", unmapped);
    let gone = status(fast(CallCode::DELETE_PARTITION, child, 0));
    h.check("DeletePartition deletes the child", gone == Status::SUCCESS);
    h.check(
        "WithdrawMemory gives the root its pages back",
        hypercall::drain() == Status::NO_RESOURCES,
    );
}

/// DispatchVp of VP 0 of `child`: its outcome, or the status that it failed with.
fn dispatch(child: u64) -> Result<DispatchOutcome, Status> {
    match fast(CallCode::DISPATCH_VP, child, 0) {
        Ok(regs) if regs.result.status() == Status::SUCCESS => Ok(DispatchOutcome(regs.rdx)),
        regs => Err(status(regs)),
    }
}

/// The fast call `code` with `rdx` and `r8`.
fn fast(code: CallCode, rdx: u64, r8: u64) -> Result<Regs, catch::Exception> {
    // SAFETY: the fast VP and partition calls touch only the run page, which the case shares with
    // hv as its run page.
    unsafe { hypercall::call(Control::fast(code), rdx, r8) }
}

/// A call's status.
fn status(regs: Result<Regs, catch::Exception>) -> Status {
    hypercall::outcome(regs).0
}

/// MapGpaPages of root frame `frame` at guest page `page` of `child`, readable, writable, and
/// executable.
fn map(child: u64, page: u64, frame: u64) -> Status {
    let Some(control) = Control::rep(CallCode::MAP_GPA_PAGES, 1) else {
        return hypercall::RAISED;
    };
    let rights = Access::READ.0 | Access::WRITE.0 | Access::EXECUTE.0;
    // SAFETY: the case gives the child its own two pages, which it writes only before it maps
    // them.
    status(unsafe { hypercall::paged(control, [child, page, rights, frame]) })
}

/// UnmapGpaPages of guest page `page` of `child`.
fn unmap(child: u64, page: u64) -> Status {
    let Some(control) = Control::rep(CallCode::UNMAP_GPA_PAGES, 1) else {
        return hypercall::RAISED;
    };
    // SAFETY: UnmapGpaPages touches none of the root's memory.
    status(unsafe { hypercall::paged(control, [child, page, 0]) })
}

/// Page `i` of [`SHARED`].
fn page(i: usize) -> *mut u8 {
    SHARED.0.get().cast::<Page>().wrapping_add(i).cast()
}

/// The frame number of page `i` of [`SHARED`].
fn frame(i: usize) -> u64 {
    hypercall::physical(page(i)) >> 12
}

/// Writes `bytes` at `offset` in page `i` of [`SHARED`].
fn write<const N: usize>(i: usize, (offset, bytes): (usize, [u8; N])) {
    assert!(offset + N <= PAGE_SIZE);
    for (k, byte) in bytes.into_iter().enumerate() {
        // SAFETY: the page is the case's, and the child doesn't run yet.
        unsafe { page(i).add(offset + k).write_volatile(byte) };
    }
}

/// The run page's control page, as hv left it.
fn control() -> ControlPage {
    // SAFETY: the page is the VP's control page, which hv writes only while a dispatch runs.
    unsafe { page(CONTROL).cast::<ControlPage>().read_volatile() }
}

/// The run page's register page.
fn registers() -> *mut RegisterPage {
    page(REGISTERS).cast()
}

/// The VP's RIP, from its register page.
fn registers_rip() -> u64 {
    // SAFETY: as in `control`.
    unsafe { (&raw const (*registers()).rip).read_volatile() }
}

/// Sets the VP's RIP through its register page, as a VMM that completes an instruction does.
fn set_rip(rip: u64) {
    let registers = registers();
    // SAFETY: as in `db_loop`.
    unsafe {
        (&raw mut (*registers).rip).write_volatile(rip);
        let dirty = (&raw const (*registers).dirty).read_volatile();
        (&raw mut (*registers).dirty)
            .write_volatile(dirty | RegisterPage::DIRTY_INSTRUCTION_POINTER);
    }
}
