// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The interrupts that hv holds for a stage A child, against the VP's CR8 (docs/abi.md, "Calls" and
//! "The run page"; `vlapic-hv`, #2701). The BSP plays the VMM: it hands hv an interrupt that the VP
//! can't take yet, in the run page's injection, as OpenVMM posts one, and the VP then moves CR8
//! around it. The case checks that:
//! - hv holds the interrupt back while CR8 is above its class or at it, though the VP has
//!   interrupts on, and injects it as soon as the VP's own MOV takes CR8 below its class;
//! - an exit with interrupts on doesn't mean that the interrupt is in while CR8 holds it back, and
//!   the exit of an `STI; HLT` after the VP lowered CR8 finds it in hv still, with RFLAGS.IF and
//!   CR8 in its message, so a VMM that let the VP sleep there would hang it; the VP's next dispatch
//!   injects it;
//! - while CR8 holds it back, an interrupt of a higher class, an NMI, the VMM's interrupt window at
//!   priority 0, and the pending interruption, as which a VMM hands hv its PIC's interrupt, all go
//!   ahead;
//! - it goes in at the VP's next dispatch once the VMM lowers CR8 with SetVpRegisters, as OpenVMM
//!   does for a TPR that the guest writes in its APIC's page;
//! - the VMM reads what hv holds in two registers (docs/abi.md, "Registers"; #2700). Zeros there
//!   drop it, as a VMM's INIT needs, so that the VP takes none of it once it turns interrupts on.
//!   What the VMM read, written back, is what the VP then takes.

mod guest;

use hv_abi::event::InterruptType;
use hv_abi::hypercall::{CallCode, Control, PAGE_SIZE, Status};
use hv_abi::memory::Access;
use hv_abi::message::MessageType;
use hv_abi::register::{PendingInterruption, RegisterName};
use hv_abi::vp::DispatchOutcome;

use self::guest::{
    AFTER_NMI, AFTER_PIC, BOTTOM, DROPPED, HANDLER, HELD, HIGHER, HIGHEST, HOLDING, LEVEL, LOWERED,
    MASKED, NMI, OFF, ON, PIC, PORT, RAISED, RESTORED, SAVED, STILL, TOP, VECTORS, WOKEN,
};
use crate::child::{
    Pages, RunPage, dispatch, fast, set_cpuid, set_register, set_registers, status, unmap,
    wide_register, withdraw,
};
use crate::harness::Harness;
use crate::hypercall::{self, Frames};

/// The pages that the case deposits in hv's pool, for the child's metadata: its EPT tables, and
/// its VP's control block, XSAVE area, and CPUID table.
static POOL: Frames<32> = Frames::new();
/// The root pages that the case shares with hv and the child, which maps them from its guest page 0
/// on: its page tables, which map its first 2 MiB to themselves, its code page, and its data page,
/// which holds its GDT, its IDT, and its stack.
static SHARED: Pages<PAGES> = Pages::new();
const PAGES: usize = 5;
static RUN: RunPage = RunPage::new();

/// The pages of [`SHARED`], which are the child's guest pages too.
const PML4: usize = 0;
const PDPT: usize = 1;
const PD: usize = 2;
const CODE: usize = 3;
const DATA: usize = 4;
/// The page tables' entries: present and writable, and a 2 MiB page's, with PS too.
const TABLE: u64 = 0x3;
const LARGE: u64 = 0x83;
/// The VP's 64-bit state: CR0 (PE, ET, NE, and PG), CR4 (PAE), EFER (LME and LMA), and CS, a 64-bit
/// code segment of selector 8, base 0, and limit 4 GiB; and CPUID.80000001H:EDX.LM, which its
/// table reports so that its EFER may set LME and LMA.
const LONG_CR0: u64 = 0x8000_0031;
const LONG_CR4: u64 = 0x20;
const LONG_EFER: u64 = 0x500;
const LONG_CS: u64 = 0xffff_ffff | SELECTOR << 32 | 0xa09b << 48;
const LONG_MODE: u32 = 1 << 29;
const SELECTOR: u64 = 8;
/// The data page's offsets: the GDT, whose second entry is CS's, the IDT, up to the last of the
/// VP's vectors, and the stack's top, the page's end.
const GDT: usize = 0;
const CODE_SEGMENT: u64 = 0x00af_9b00_0000_ffff;
const IDT: usize = 0x100;
const GATE: usize = 16;
const GATES: usize = HIGHEST as usize + 1;
const STACK: usize = PAGE_SIZE;
/// An IDT entry's type, a present interrupt gate of DPL 0, with its selector, but for its offset,
/// which is below 64 KiB.
const INTERRUPT_GATE: u64 = 0x8e00 << 32 | SELECTOR << 16;
/// RFLAGS.IF.
const INTERRUPT_FLAG: u64 = 1 << 9;

const _: () = assert!(IDT + GATES * GATE < STACK - 0x100);

pub fn run(h: &mut Harness) {
    let what = "hv checks a stage A VP's CR8 before it injects an interrupt that it holds";
    if !hypercall::ready(h, what) {
        return;
    }
    let (child, built) = setup(h);
    if let Some(child) = child.filter(|_| built) {
        held_back(h, child);
        halt(h, child);
        passes(h, child);
        registers(h, child);
    }
    match child {
        Some(child) => teardown(h, child),
        // CreatePartition failed, but the pool still holds the deposit.
        None => withdraw(h, &POOL),
    }
}

/// Builds the child: deposits [`POOL`], creates a stage A child with VP 0 in 64-bit mode at its
/// code, with interrupts off and CR8 0, writes and maps its pages, and finalizes it. Returns the
/// child, if it exists, and whether every step succeeded.
fn setup(h: &mut Harness) -> (Option<u64>, bool) {
    let frames: [u64; 32] = core::array::from_fn(|i| POOL.frame(i));
    // SAFETY: the payload never touches POOL's pages.
    let (deposited, _) = unsafe { hypercall::deposit(0, &frames) };
    let Ok(child) = hypercall::create(0) else {
        h.check("CreatePartition creates a stage A child", false);
        return (None, false);
    };
    let data = (DATA << 12) as u64;
    // A table register's value: its limit in bits 63:48, and its base in the high quadword.
    let table = |name, at: usize, size: usize| (name, (size as u64 - 1) << 48, data + at as u64);
    let long = [
        (RegisterName::CR0, LONG_CR0, 0),
        (RegisterName::CR3, (PML4 as u64) << 12, 0),
        (RegisterName::CR4, LONG_CR4, 0),
        (RegisterName::EFER, LONG_EFER, 0),
        (RegisterName::CS, 0, LONG_CS),
        table(RegisterName::GDTR, GDT, 16),
        table(RegisterName::IDTR, IDT, GATES * GATE),
        (RegisterName::RSP, data + STACK as u64, 0),
        (RegisterName::RIP, (CODE << 12) as u64, 0),
    ];
    let vp = RUN.create_vp(child, 0) == Status::SUCCESS
        && set_cpuid(child, 0, &[[0x8000_0001, 0, 0, 0, 0, LONG_MODE]]) == Status::SUCCESS
        && set_registers(child, &long) == Status::SUCCESS;
    let written = write_pages();
    let all = Access::READ.0 | Access::WRITE.0 | Access::EXECUTE.0;
    let mapped = (0..PAGES).all(|i| SHARED.map(child, i as u64, i, all) == Status::SUCCESS);
    let finalized = status(fast(CallCode::FINALIZE_PARTITION, child, 0)) == Status::SUCCESS;
    let built = deposited == Status::SUCCESS && vp && written && mapped && finalized;
    h.check(
        "a stage A child gets its pages, and a VP in 64-bit mode with an IDT",
        built,
    );
    (Some(child), built)
}

/// Writes the child's pages: the page tables, the code, the GDT, and the IDT's entries for the VP's
/// handlers. Returns whether the code fits its page.
fn write_pages() -> bool {
    SHARED.write(PML4, (0, ((PDPT as u64) << 12 | TABLE).to_le_bytes()));
    SHARED.write(PDPT, (0, ((PD as u64) << 12 | TABLE).to_le_bytes()));
    SHARED.write(PD, (0, LARGE.to_le_bytes()));
    let code = guest::code();
    if code.len() > PAGE_SIZE {
        return false;
    }
    for (k, &byte) in code.iter().enumerate() {
        SHARED.write(CODE, (k, [byte]));
    }
    SHARED.write(DATA, (GDT + 8, CODE_SEGMENT.to_le_bytes()));
    for (k, vector) in VECTORS.into_iter().enumerate() {
        let handler = (CODE << 12) + guest::handlers() + HANDLER * k;
        let gate = INTERRUPT_GATE | handler as u64;
        SHARED.write(DATA, (IDT + GATE * usize::from(vector), gate.to_le_bytes()));
    }
    true
}

/// The BSP hands hv [`HELD`], of class 4, while the VP has interrupts off and CR8 0. The VP then
/// turns interrupts on with CR8 5, moves CR8 to 4, and then to 3.
fn held_back(h: &mut Harness, child: u64) {
    RUN.inject(interrupt(HELD));
    h.check(
        "hv holds the run page's interrupt back while CR8 is above its class, with interrupts on",
        step(child) == Some((RAISED, 5)),
    );
    let asserted = assert_interrupt(child, HIGHER) == Status::SUCCESS;
    h.check(
        "an interrupt of a class above CR8 goes in meanwhile, and the other stays",
        asserted && steps(child) == [Some((HIGHER, 5)), Some((STILL, 5))],
    );
    h.check(
        "hv holds the interrupt back while CR8 is at its class",
        step(child) == Some((LEVEL, 4)),
    );
    h.check(
        "hv injects the interrupt once the VP's MOV takes CR8 below its class, before the VP's \
         next exit",
        steps(child) == [Some((HELD, 3)), Some((LOWERED, 3))],
    );
}

/// The BSP hands hv [`HELD`] again while the VP has interrupts off. The VP raises CR8 to its class,
/// turns interrupts on, and exits; then it turns them off, lowers CR8, and runs `STI; HLT`.
fn halt(h: &mut Harness, child: u64) {
    let off = step(child) == Some((OFF, 3));
    RUN.inject(interrupt(HELD));
    h.check(
        "an exit with interrupts on doesn't mean that the interrupt is in while CR8 is at its \
         class",
        off && step(child) == Some((ON, 4)),
    );
    let exited = dispatch(child, 0) == Ok(DispatchOutcome::EXIT);
    let hlt = RUN.halt().filter(|_| exited);
    h.check(
        "an STI; HLT after the VP lowered CR8 exits with the interrupt still in hv, and with \
         RFLAGS.IF and CR8 below its class in the message",
        hlt.is_some_and(|hlt| {
            hlt.rflags & INTERRUPT_FLAG != 0 && hlt.instruction_length_and_cr8 >> 4 == 3
        }),
    );
    h.check(
        "the VP's next dispatch injects the interrupt, before the instruction after the HLT",
        steps(child) == [Some((HELD, 3)), Some((WOKEN, 3))],
    );
}

/// With CR8 15, which holds back every interrupt, the BSP asserts [`HELD`], and then hands hv an NMI,
/// asks for the interrupt window at priority 0, and sets [`PIC`] as the VP's pending interruption.
/// Then it sets the VP's CR8 to 3 itself.
fn passes(h: &mut Harness, child: u64) {
    let top = step(child) == Some((TOP, 15));
    let asserted = assert_interrupt(child, HELD) == Status::SUCCESS;
    RUN.inject(PendingInterruption::new(PendingInterruption::NMI, NMI));
    h.check(
        "an NMI goes in whatever CR8 is, and AssertInterrupt's interrupt stays",
        top && asserted && steps(child) == [Some((NMI, 15)), Some((AFTER_NMI, 15))],
    );
    RUN.ask_window(true);
    let exited = dispatch(child, 0) == Ok(DispatchOutcome::EXIT);
    let kind = RUN.control().message.header.kind;
    RUN.ask_window(false);
    h.check(
        "the VMM's interrupt window at priority 0 opens while CR8 holds the interrupt back",
        exited && kind == MessageType::X64_INTERRUPTION_DELIVERABLE,
    );
    let pending = set_register(child, RegisterName::PENDING_INTERRUPTION, interrupt(PIC).0);
    h.check(
        "the pending interruption, as which a VMM hands hv its PIC's interrupt, goes in whatever \
         CR8 is",
        pending == Status::SUCCESS && steps(child) == [Some((PIC, 15)), Some((AFTER_PIC, 15))],
    );
    let lowered = set_register(child, RegisterName::CR8, 3) == Status::SUCCESS;
    h.check(
        "the VP's next dispatch injects the interrupt once the VMM sets CR8 below its class",
        lowered && steps(child) == [Some((HELD, 3)), Some((BOTTOM, 0))],
    );
}

/// The BSP hands hv an interrupt from the run page and another with AssertInterrupt while the VP has
/// interrupts off, and drops both. Later it asserts three events, saves them, drops them as INIT
/// does, and restores them.
fn registers(h: &mut Harness, child: u64) {
    let masked = step(child) == Some((MASKED, 0));
    RUN.inject(interrupt(HELD));
    let asserted = assert_interrupt(child, HIGHEST) == Status::SUCCESS;
    // The dispatch takes the run page's interrupt, and the VP exits with interrupts still off.
    let holding = step(child) == Some((HOLDING, 0));
    h.check(
        "the held events' registers read as the interrupts that hv took from the run page and \
         AssertInterrupt",
        masked && asserted && holding && held(child) == Some(events(&[HELD, HIGHEST])),
    );
    // The second register comes first, with zeros, so a call that wrote its registers until one
    // failed would drop HIGHEST.
    let refused = [
        (RegisterName::HELD_EVENTS1, 0, 0),
        (RegisterName::HELD_EVENTS0, 1, 0),
    ];
    h.check(
        "a write of one of HELD_EVENTS0's reserved bits fails with INVALID_REGISTER_VALUE, and \
         drops nothing",
        set_registers(child, &refused) == Status::INVALID_REGISTER_VALUE
            && held(child) == Some(events(&[HELD, HIGHEST])),
    );
    let dropped = set_held(child, (0, 0)) == Status::SUCCESS;
    h.check(
        "with zeros written to the held events' registers, as a VMM's INIT does, the VP takes \
         neither interrupt once it turns interrupts on",
        dropped && held(child) == Some((0, 0)) && step(child) == Some((DROPPED, 0)),
    );
    let asserted = step(child) == Some((SAVED, 0))
        && assert_nmi(child) == Status::SUCCESS
        && assert_interrupt(child, HELD) == Status::SUCCESS
        && assert_interrupt(child, HIGHEST) == Status::SUCCESS;
    let saved = held(child).filter(|&saved| asserted && saved == events(&[NMI, HELD, HIGHEST]));
    let restored = saved.is_some_and(|saved| {
        set_held(child, (0, 0)) == Status::SUCCESS
            && held(child) == Some((0, 0))
            && set_held(child, saved) == Status::SUCCESS
    });
    h.check(
        "an NMI and two interrupts that the VMM read, dropped, and wrote back all go in, the NMI \
         first and then the highest vector",
        restored
            && steps(child) == [Some((NMI, 0)), Some((HIGHEST, 0))]
            && steps(child) == [Some((HELD, 0)), Some((RESTORED, 0))],
    );
}

/// The held events' registers of VP 0, the first and the second.
fn held(child: u64) -> Option<(u128, u128)> {
    let low = wide_register(child, RegisterName::HELD_EVENTS0).ok()?;
    let high = wide_register(child, RegisterName::HELD_EVENTS1).ok()?;
    Some((low, high))
}

/// Sets both of VP 0's held events' registers in one SetVpRegisters.
fn set_held(child: u64, (low, high): (u128, u128)) -> Status {
    let halves = |name, value: u128| (name, value as u64, (value >> 64) as u64);
    let registers = [
        halves(RegisterName::HELD_EVENTS0, low),
        halves(RegisterName::HELD_EVENTS1, high),
    ];
    set_registers(child, &registers)
}

/// The held events' registers that stand for `vectors`.
fn events(vectors: &[u8]) -> (u128, u128) {
    let mut held = [0; 2];
    for &vector in vectors {
        held[usize::from(vector) / 128] |= 1 << (vector % 128);
    }
    (held[0], held[1])
}

/// The external interrupt `vector`, in the pending-interruption format.
fn interrupt(vector: u8) -> PendingInterruption {
    PendingInterruption::new(PendingInterruption::EXTERNAL_INTERRUPT, vector)
}

/// AssertInterrupt of a fixed interrupt on `vector` to VP 0: the call's status.
fn assert_interrupt(child: u64, vector: u8) -> Status {
    assert_event(child, InterruptType::FIXED, vector)
}

/// AssertInterrupt of an NMI to VP 0: the call's status.
fn assert_nmi(child: u64) -> Status {
    assert_event(child, InterruptType::NMI, 0)
}

/// AssertInterrupt of `kind` and `vector` to VP 0: the call's status.
fn assert_event(child: u64, kind: InterruptType, vector: u8) -> Status {
    // VP 0, with the type, and the vector.
    let input = [child, u64::from(kind.0) << 32, u64::from(vector)];
    // SAFETY: AssertInterrupt writes none of the root's memory.
    status(unsafe { hypercall::paged(Control::simple(CallCode::ASSERT_INTERRUPT), input) })
}

/// Dispatches the VP until its next exit, which it completes if it's an OUT to the port: the byte
/// that the VP wrote, a step or a vector, and the CR8 in the exit's message.
fn step(child: u64) -> Option<(u8, u8)> {
    let exited = dispatch(child, 0) == Ok(DispatchOutcome::EXIT);
    let io = RUN.io().filter(|_| exited)?;
    let al = RUN.complete(PORT, 2)?;
    Some((al as u8, io.header.instruction_length_and_cr8 >> 4))
}

/// The VP's next two exits, as [`step`] gives them.
fn steps(child: u64) -> [Option<(u8, u8)>; 2] {
    core::array::from_fn(|_| step(child))
}

/// Deletes the VP, unmaps the child's pages, deletes the child, and withdraws the pool's pages.
fn teardown(h: &mut Harness, child: u64) {
    let deleted = status(fast(CallCode::DELETE_VP, child, 0)) == Status::SUCCESS;
    let unmapped = (0..PAGES as u64).all(|page| unmap(child, page) == Status::SUCCESS);
    let gone = status(fast(CallCode::DELETE_PARTITION, child, 0)) == Status::SUCCESS;
    h.check(
        "DeleteVp, UnmapGpaPages and DeletePartition take the child down",
        deleted && unmapped && gone,
    );
    withdraw(h, &POOL);
}
