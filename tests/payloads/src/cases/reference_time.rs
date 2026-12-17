// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP index and reference time, the enlightenments' fast paths 3 and 4 (docs/abi.md, "The VP
//! index and reference time"; `hyperv-enlightenments`): a child whose VMM puts their four synthetic
//! MSRs in its MSR policy has hv answer them. The case builds such a child, with two VPs in their
//! reset state, which run the same code, and checks that:
//! - each VP's read of `HV_X64_MSR_VP_INDEX` returns its own index, 0 or 1, without an exit to the
//!   VMM, and VP 0's read of `HV_X64_MSR_TSC_FREQUENCY` the TSC's frequency that discovery's leaf
//!   4000_0005h reports; VP 1 stops there, and VP 0 runs the rest;
//! - each of VP 0's two reads of `HV_X64_MSR_TIME_REF_COUNT` returns reference time at the child's
//!   TSC, the host's plus the TSC offset that the case gives the child, during the dispatch that
//!   ran it, `(tsc * scale) >> 64` for the frequency's scale, and the second is no less than the
//!   first;
//! - its write of `HV_X64_MSR_REFERENCE_TSC`, which enables the reference TSC page at a guest page
//!   that the child maps writable, runs in hv, which writes the page in place: sequence 1, the
//!   scale, an offset of 0, and zeros; and its read of the MSR returns what it wrote;
//! - its write of `HV_X64_MSR_VP_INDEX`, which is read-only, raises #GP;
//! - GetVpRegisters reads `HvRegisterReferenceTsc` as the VP wrote it, and the value that
//!   SetVpRegisters sets, which disables the page, reaches the VP's next read and leaves the page;
//! - SetVpRegisters' value that enables the page again, at another guest page that the child maps
//!   writable, has hv write the page there in place: the partition's next sequence, 2, the scale,
//!   an offset of 0, and zeros; it leaves the old page and reaches the VP's next read.
//!
//! Where hv would wrongly let an instruction through, the VP writes what AL holds to the port
//! rather than spin, so the dispatch ends and the check fails.

use core::cell::UnsafeCell;

use hv_abi::hypercall::{CallCode, Control, PAGE_SIZE, Status};
use hv_abi::memory::{Access, WITHDRAW_MAX_REPS};
use hv_abi::message::{IoPortIntercept, MessageType};
use hv_abi::partition::Property;
use hv_abi::register::RegisterName;
use hv_abi::run_page::{ControlPage, RegisterPage};
use hv_abi::tlfs::{REFERENCE_TIME_HZ, ReferenceTscPage};
use hv_abi::vp::DispatchOutcome;

use crate::harness::Harness;
use crate::hypercall::{self, Frames, Regs};
use crate::{catch, x86};

/// The pages that the case deposits in hv's pool, for the child's metadata: its EPT tables, and
/// its VPs' control blocks, XSAVE areas, and CPUID tables.
static POOL: Frames<POOL_PAGES> = Frames::new();
const POOL_PAGES: usize = 32;

#[repr(C, align(4096))]
struct Page([u8; PAGE_SIZE]);

/// The root pages that the case shares with hv and the child: VP 0's run page, then the child's
/// low page, its reset page, the page where the child enables its reference TSC page, VP 1's run
/// page, and the page where SetVpRegisters moves the reference TSC page.
struct Shared(UnsafeCell<[Page; 8]>);

// SAFETY: only the BSP's cases use the pages, one call at a time.
unsafe impl Sync for Shared {}

static SHARED: Shared = Shared(UnsafeCell::new([const { Page([0; PAGE_SIZE]) }; 8]));

/// The pages of [`SHARED`].
const CONTROL: usize = 0;
const REGISTERS: usize = 1;
const LOW: usize = 2;
const RESET: usize = 3;
const TSC_PAGE: usize = 4;
const SECOND_CONTROL: usize = 5;
const SECOND_REGISTERS: usize = 6;
const MOVED_TSC_PAGE: usize = 7;

/// Each VP's run page, its control and register pages, by VP index.
const RUN_PAGES: [(usize, usize); 2] = [(CONTROL, REGISTERS), (SECOND_CONTROL, SECOND_REGISTERS)];

/// The child's TSC offset, which hv adds to the host's TSC for the child's: far from 0, so that
/// the counter's reads show that hv adds the child's own offset, and small enough that the child's
/// TSC doesn't wrap.
const OFFSET: u64 = 1 << 40;

/// How far past the child's TSC SetVpRegisters sets the VP's TSC between the counter's reads, which
/// moves the child's TSC offset: far enough that the counter still moves forward.
const MARGIN: u64 = 1 << 40;

/// What the reference TSC page holds until hv writes it: anything but the zeros that hv must leave
/// past the page's fields, so that the case sees hv clear them.
const SENTINEL: u8 = 0xa5;

/// The guest pages of the low page, which holds the real-mode IVT, the handlers, the read's code,
/// and the stack, of the reset page, which holds the code, of the reference TSC page, and of the
/// page where SetVpRegisters moves it.
const LOW_PAGE: u64 = 0;
const RESET_PAGE: u64 = 0xf_ffff;
const REFERENCE_PAGE: u64 = 3;
const MOVED_PAGE: u64 = 5;

/// The reference TSC MSR's values: the page enabled at [`REFERENCE_PAGE`], then disabled there,
/// then enabled at [`MOVED_PAGE`].
const ENABLED: u64 = REFERENCE_PAGE << 12 | 1;
const DISABLED: u64 = REFERENCE_PAGE << 12;
const MOVED: u64 = MOVED_PAGE << 12 | 1;

/// The code at F000:F000:
/// - `mov ecx, 40000002h; rdmsr; out E9h, eax`, the VP index;
/// - `mov ecx, 40000022h; rdmsr`, the TSC's frequency, then twice `mov ecx, 40000020h` once and
///   `rdmsr`, the reference counter, each value written as `out E9h, eax; mov eax, edx; out E9h,
///   eax`, low half first;
/// - `mov ecx, 40000021h; mov eax, 3001h; xor edx, edx; wrmsr`, which enables the reference TSC
///   page at guest page 3, then `rdmsr`, written out the same way;
/// - `mov ecx, 40000002h; wrmsr`, a write of the read-only VP index, then `out E9h, al; jmp $`.
const CODE: (usize, [u8; 96]) = (
    0,
    [
        0x66, 0xb9, 0x02, 0x00, 0x00, 0x40, // mov ecx, 40000002h
        0x0f, 0x32, // rdmsr
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x66, 0xb9, 0x22, 0x00, 0x00, 0x40, // mov ecx, 40000022h
        0x0f, 0x32, // rdmsr
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x66, 0x89, 0xd0, // mov eax, edx
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x66, 0xb9, 0x20, 0x00, 0x00, 0x40, // mov ecx, 40000020h
        0x0f, 0x32, // rdmsr
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x66, 0x89, 0xd0, // mov eax, edx
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x0f, 0x32, // rdmsr
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x66, 0x89, 0xd0, // mov eax, edx
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x66, 0xb9, 0x21, 0x00, 0x00, 0x40, // mov ecx, 40000021h
        0x66, 0xb8, 0x01, 0x30, 0x00, 0x00, // mov eax, 3001h
        0x66, 0x31, 0xd2, // xor edx, edx
        0x0f, 0x30, // wrmsr
        0x0f, 0x32, // rdmsr
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x66, 0x89, 0xd0, // mov eax, edx
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x66, 0xb9, 0x02, 0x00, 0x00, 0x40, // mov ecx, 40000002h
        0x0f, 0x30, // wrmsr
        0xe6, 0xe9, // out e9h, al
        0xeb, 0xfe, // jmp $
    ],
);
/// The reset vector at F000:FFF0: `jmp near F000h`.
const RESET_VECTOR: (usize, [u8; 3]) = (0xff0, [0xe9, 0x0d, 0xf0]);
/// The IVT's #GP entry, at linear address 34h, which points to its handler at 0000:0510, `mov al,
/// 0Dh; out E9h, al; jmp $`. Every other entry points to the stray handler at 0000:0520, `mov al,
/// FFh; out E9h, al; jmp $`, so that a vector that hv shouldn't raise shows rather than run the
/// IVT's zeros as code.
const GP_ENTRY: (usize, [u8; 4]) = (0x34, [0x10, 0x05, 0x00, 0x00]);
const STRAY_ENTRY: [u8; 4] = [0x20, 0x05, 0x00, 0x00];
const GP_HANDLER: (usize, [u8; 6]) = (0x510, [0xb0, 0x0d, 0xe6, 0xe9, 0xeb, 0xfe]);
const STRAY_HANDLER: (usize, [u8; 6]) = (0x520, [0xb0, 0xff, 0xe6, 0xe9, 0xeb, 0xfe]);
/// What the #GP handler writes to port E9h, and the IP of its OUT.
const GP_BYTE: u64 = 0x0d;
const GP_OUT_IP: u64 = 0x512;
/// The code at 0000:0640: `mov ecx, 40000021h; rdmsr; out E9h, eax; mov eax, edx; out E9h, eax;
/// jmp $`, a read of the reference TSC MSR.
const READ_IP: u64 = 0x640;
const READ_CODE: (usize, [u8; 19]) = (
    0x640,
    [
        0x66, 0xb9, 0x21, 0x00, 0x00, 0x40, // mov ecx, 40000021h
        0x0f, 0x32, // rdmsr
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x66, 0x89, 0xd0, // mov eax, edx
        0x66, 0xe7, 0xe9, // out e9h, eax
        0xeb, 0xfe, // jmp $
    ],
);
/// The stack pointer: the low page's top. The #GP that the VP takes in real mode pushes FLAGS,
/// CS, and IP there.
const STACK: u64 = 0x1000;
/// The port that the code writes.
const PORT: u16 = 0xe9;
/// The MSR policy's ranges: the VP index's, then reference time's and the TSC frequency's, fast
/// paths 3 and 4, which hv has where the TSC runs faster than 10 MHz.
const POLICY: [(u64, u64); 2] = [(0x4000_0002, 0x4000_0002), (0x4000_0020, 0x4000_0022)];
/// hv's frequency leaf, whose EAX and EBX hold the TSC's frequency in Hz.
const LEAF_FREQUENCY: u32 = 0x4000_0005;

pub fn run(h: &mut Harness) {
    if !hypercall::ready(h, "the VP index and reference time") {
        return;
    }
    let frequency = x86::cpuid(LEAF_FREQUENCY, 0);
    let hz = u64::from(frequency.eax) | u64::from(frequency.ebx) << 32;
    if hz <= REFERENCE_TIME_HZ {
        h.skip(
            "the VP index and reference time",
            "hv has reference time only where the TSC runs faster than 10 MHz",
        );
        return;
    }
    let (child, built) = setup(h);
    if let Some(child) = child.filter(|_| built) {
        reads(h, child, hz);
        second_vp(h, child);
        page(h, child, hz);
        read_only(h, child);
        registers(h, child);
        moved(h, child, hz);
    }
    match child {
        Some(child) => teardown(h, child),
        // CreatePartition failed, but the pool still holds the deposit.
        None => withdraw(h),
    }
}

/// Builds the child: deposits [`POOL`], creates the child, gives it an MSR policy of fast paths 3
/// and 4's MSRs, creates its VPs 0 and 1, writes and maps its pages, and finalizes it. Returns the
/// child, if it exists, and whether every step succeeded.
fn setup(h: &mut Harness) -> (Option<u64>, bool) {
    let frames: [u64; POOL_PAGES] = core::array::from_fn(|i| POOL.frame(i));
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
    let ranges = POLICY.map(|(first, last)| first | last << 32);
    let input = [child, ranges.len() as u64, ranges[0], ranges[1]];
    // SAFETY: SetMsrPolicy writes none of the root's memory.
    let policy =
        status(unsafe { hypercall::paged(Control::simple(CallCode::SET_MSR_POLICY), input) });
    h.check(
        "SetMsrPolicy takes the VP index's and reference time's MSRs, fast paths 3 and 4's",
        policy == Status::SUCCESS,
    );
    let input = [child, u64::from(Property::TSC_OFFSET.0), OFFSET];
    // SAFETY: SetPartitionProperty writes none of the root's memory.
    let offset = status(unsafe {
        hypercall::paged(Control::simple(CallCode::SET_PARTITION_PROPERTY), input)
    });
    h.check(
        "SetPartitionProperty sets the child's TSC offset",
        offset == Status::SUCCESS,
    );
    for vector in 0..256 {
        write(LOW, (4 * vector, STRAY_ENTRY));
    }
    write(LOW, GP_ENTRY);
    write(LOW, GP_HANDLER);
    write(LOW, STRAY_HANDLER);
    write(LOW, READ_CODE);
    write(RESET, CODE);
    write(RESET, RESET_VECTOR);
    let created = RUN_PAGES
        .into_iter()
        .enumerate()
        .all(|(vp, (control, registers))| {
            let input = [child, vp as u64, frame(control), frame(registers)];
            // SAFETY: CreateVp makes the run page's frames the VP's, which the case only reads and
            // writes as hv's run page.
            let created = unsafe { hypercall::paged(Control::simple(CallCode::CREATE_VP), input) };
            status(created) == Status::SUCCESS
        });
    h.check(
        "CreateVp creates VPs 0 and 1 in their reset state, each with its run page",
        created,
    );
    fill(TSC_PAGE, SENTINEL);
    fill(MOVED_TSC_PAGE, SENTINEL);
    let all = Access::READ.0 | Access::WRITE.0 | Access::EXECUTE.0;
    let mapped = [
        (LOW_PAGE, LOW),
        (RESET_PAGE, RESET),
        (REFERENCE_PAGE, TSC_PAGE),
        (MOVED_PAGE, MOVED_TSC_PAGE),
    ]
    .into_iter()
    .all(|(page, i)| map(child, page, frame(i), all) == Status::SUCCESS);
    h.check(
        "MapGpaPages maps the child's low page, reset page, and two reference TSC pages",
        mapped,
    );
    let finalized = status(fast(CallCode::FINALIZE_PARTITION, child, 0));
    h.check(
        "FinalizePartition ends the child's setup",
        finalized == Status::SUCCESS,
    );
    let built = deposited == Status::SUCCESS
        && policy == Status::SUCCESS
        && offset == Status::SUCCESS
        && created
        && mapped
        && finalized == Status::SUCCESS;
    (Some(child), built)
}

/// The reference TSC page's scale for a TSC of `hz` Hz, `(10^7 << 64) / hz`, and reference time at
/// TSC `tsc` with it, as hv-abi's `tlfs::ReferenceTscPage` defines them.
fn scale(hz: u64) -> u64 {
    ((u128::from(REFERENCE_TIME_HZ) << 64) / u128::from(hz)) as u64
}

fn reference_time(tsc: u64, scale: u64) -> u64 {
    ((u128::from(tsc) * u128::from(scale)) >> 64) as u64
}

/// The VP's reads of the VP index, the frequency, and the reference counter run in hv. Each of the
/// counter's reads is reference time at the child's TSC, the host's plus the child's offset, during
/// the dispatch that ran it; the dispatch's OUT ends it. The offset is [`OFFSET`] for the first
/// read, and for the second what SetVpRegisters makes it between them, which sets the VP's TSC
/// [`MARGIN`] past the child's at the first read's end (docs/abi.md: the counter takes it at its
/// next read).
fn reads(h: &mut Harness, child: u64, hz: u64) {
    let read = timed_outs::<5>(child);
    h.check(
        "VP 0's read of HV_X64_MSR_VP_INDEX returns its own index, 0",
        read.is_some_and(|(read, _)| read[0] == 0),
    );
    h.check(
        "a VP's read of HV_X64_MSR_TSC_FREQUENCY returns the frequency that leaf 4000_0005h reports",
        read.is_some_and(|(read, _)| read[1] | read[2] << 32 == hz),
    );
    let what = "a VP's reads of HV_X64_MSR_TIME_REF_COUNT return reference time at the host's TSC \
                plus the child's offset during their dispatches, the second after SetVpRegisters \
                set the VP's TSC past the child's, and don't go backward";
    let Some((read, times)) = read else {
        h.check(what, false);
        return;
    };
    // The VP's TSC goes past the child's at the first read's end, wherever the host's TSC is; hv
    // makes the offset that value less the host's TSC during the call.
    let (b1, a1) = times[3];
    let set_tsc = a1 + OFFSET + MARGIN;
    let before = x86::rdtsc();
    let set = set_register(child, RegisterName::TSC, set_tsc);
    let after = x86::rdtsc();
    let Some((next, next_times)) = timed_outs::<2>(child).filter(|_| set == Status::SUCCESS) else {
        h.check(what, false);
        return;
    };
    // Each read, and the reference times at the child's TSC before and after its dispatch.
    let scale = scale(hz);
    let (first, second) = (read[3] | read[4] << 32, next[0] | next[1] << 32);
    let (b2, a2) = next_times[0];
    let (low1, high1) = (
        reference_time(b1 + OFFSET, scale),
        reference_time(a1 + OFFSET, scale),
    );
    let low2 = reference_time(set_tsc + (b2 - after), scale);
    let high2 = reference_time(set_tsc + (a2 - before), scale);
    h.check(
        format_args!(
            "{what}: {first} in [{low1}, {high1}] at TSC {b1}..{a1}, then {second} in [{low2}, \
             {high2}] at TSC {b2}..{a2}"
        ),
        (low1..=high1).contains(&first) && (low2..=high2).contains(&second) && first <= second,
    );
}

/// VP 1, from its own reset state, runs the code's first read, of the VP index, which returns its
/// own index, not VP 0's, and stays at the OUT that follows it.
fn second_vp(h: &mut Harness, child: u64) {
    let outcome = dispatch(child, 1);
    let io = port_write(1);
    h.check(
        "VP 1's read of HV_X64_MSR_VP_INDEX returns its own index, 1",
        outcome == Ok(DispatchOutcome::EXIT)
            && io.is_some_and(|(_, rax, len)| len == 3 && rax & 0xffff_ffff == 1),
    );
}

/// The VP's write of the reference TSC MSR runs in hv, which writes the page in place, and its read
/// of the MSR returns what it wrote.
fn page(h: &mut Harness, child: u64, hz: u64) {
    let read = outs::<2>(child);
    h.check(
        "a VP's read of HV_X64_MSR_REFERENCE_TSC returns the value that it wrote",
        read == Some([ENABLED & 0xffff_ffff, ENABLED >> 32]),
    );
    h.check(
        "hv writes the reference TSC page in place, over a page of sentinels: sequence 1, the \
         scale, an offset of 0, and zeros",
        fresh(TSC_PAGE, 1, hz),
    );
}

/// Whether page `i` of [`SHARED`] holds the reference TSC page that hv writes with sequence
/// `sequence` for a TSC of `hz` Hz: the sequence, the scale, an offset of 0, and zeros. It reads
/// the page in place, rather than copy it onto the root's small stack.
fn fresh(i: usize, sequence: u32, hz: u64) -> bool {
    let page = tsc_page(i);
    // SAFETY: the page is the case's, and hv writes it only during a dispatch or a SetVpRegisters
    // call, neither of which runs now.
    unsafe {
        let tail: *const [u64] = &raw const (*page).reserved_tail;
        (&raw const (*page).sequence).read_volatile() == sequence
            && (&raw const (*page).reserved).read_volatile() == 0
            && (&raw const (*page).scale).read_volatile() == scale(hz)
            && (&raw const (*page).offset).read_volatile() == 0
            && (0..tail.len()).all(|k| tail.cast::<u64>().add(k).read_volatile() == 0)
    }
}

/// The VP's write of the read-only VP index, the next instruction, raises #GP, whose handler
/// writes [`GP_BYTE`]. The #GP's delivery needs a stack.
fn read_only(h: &mut Harness, child: u64) {
    set_rsp(STACK);
    let outcome = dispatch(child, 0);
    let io = port_write(0);
    h.check(
        "a VP's write of HV_X64_MSR_VP_INDEX raises #GP",
        outcome == Ok(DispatchOutcome::EXIT)
            && io.is_some_and(|(rip, rax, _)| rip == GP_OUT_IP && rax & 0xff == GP_BYTE),
    );
}

/// GetVpRegisters reads the reference TSC MSR as the VP wrote it. SetVpRegisters sets a value that
/// disables the page, which leaves the page as it is and reaches the VP's next read.
fn registers(h: &mut Harness, child: u64) {
    h.check(
        "GetVpRegisters reads HvRegisterReferenceTsc as the VP wrote it",
        register(child, RegisterName::REFERENCE_TSC) == Ok(ENABLED),
    );
    // SAFETY: as in `page`.
    let before = unsafe { tsc_page(TSC_PAGE).read_volatile() };
    let set = set_register(child, RegisterName::REFERENCE_TSC, DISABLED);
    // SAFETY: as in `page`; SetVpRegisters has returned.
    let after = unsafe { tsc_page(TSC_PAGE).read_volatile() };
    h.check(
        "SetVpRegisters sets HvRegisterReferenceTsc, and a value that disables the page leaves it",
        set == Status::SUCCESS
            && register(child, RegisterName::REFERENCE_TSC) == Ok(DISABLED)
            && after == before,
    );
    set_rip(READ_IP);
    h.check(
        "a VP's read of HV_X64_MSR_REFERENCE_TSC returns the value that SetVpRegisters set",
        outs::<2>(child) == Some([DISABLED, 0]),
    );
}

/// SetVpRegisters sets a value that enables the page again, at [`MOVED_PAGE`], which the child
/// maps writable: hv writes the page there in place, with the partition's next sequence, 2, leaves
/// the old page, and the value reaches the VP's next read.
fn moved(h: &mut Harness, child: u64, hz: u64) {
    let set = set_register(child, RegisterName::REFERENCE_TSC, MOVED);
    h.check(
        "SetVpRegisters sets HvRegisterReferenceTsc to a value that enables the page at another \
         guest page, and hv writes the page there in place, over a page of sentinels: sequence 2, \
         the scale, an offset of 0, and zeros; the old page stays",
        set == Status::SUCCESS
            && register(child, RegisterName::REFERENCE_TSC) == Ok(MOVED)
            && fresh(MOVED_TSC_PAGE, 2, hz)
            && fresh(TSC_PAGE, 1, hz),
    );
    set_rip(READ_IP);
    h.check(
        "a VP's read of HV_X64_MSR_REFERENCE_TSC returns the value that moved the page",
        outs::<2>(child) == Some([MOVED & 0xffff_ffff, MOVED >> 32]),
    );
}

/// Deletes the VPs, unmaps the child's pages, deletes the child, and withdraws the pool's pages.
fn teardown(h: &mut Harness, child: u64) {
    let deleted = [0, 1].map(|vp| status(fast(CallCode::DELETE_VP, child, vp)));
    h.check(
        "DeleteVp deletes the idle VPs",
        deleted == [Status::SUCCESS; 2],
    );
    let unmapped = [LOW_PAGE, RESET_PAGE, REFERENCE_PAGE, MOVED_PAGE]
        .into_iter()
        .all(|page| unmap(child, page) == Status::SUCCESS);
    h.check("UnmapGpaPages unmaps the child's pages", unmapped);
    let gone = status(fast(CallCode::DELETE_PARTITION, child, 0));
    h.check("DeletePartition deletes the child", gone == Status::SUCCESS);
    withdraw(h);
}

/// Withdraws the pool's pages, which must be exactly the case's.
fn withdraw(h: &mut Harness) {
    let (status, withdrawn, exact) = withdraw_all();
    h.check(
        format_args!(
            "WithdrawMemory gives back exactly the pages that the case deposited ({withdrawn} of \
             {POOL_PAGES}, then {status:?})"
        ),
        status == Status::NO_RESOURCES && exact,
    );
}

/// Withdraws hv's pool until it's empty: the status that ended it, NO_RESOURCES unless a call
/// failed otherwise, how many pages came back, and whether they're exactly [`POOL`]'s pages, each
/// once, as the isolation case checks its own.
fn withdraw_all() -> (Status, usize, bool) {
    let mut back = [false; POOL_PAGES];
    let mut exact = true;
    let mut withdrawn = 0;
    for _ in 0..=POOL_PAGES / usize::from(WITHDRAW_MAX_REPS) + 1 {
        let (status, reps) = hypercall::withdraw(WITHDRAW_MAX_REPS);
        for i in 0..usize::from(reps) {
            let frame = hypercall::output(i);
            match (0..POOL_PAGES).find(|&k| POOL.frame(k) == frame) {
                Some(k) if !back[k] => back[k] = true,
                _ => exact = false,
            }
        }
        withdrawn += usize::from(reps);
        if status != Status::SUCCESS {
            return (status, withdrawn, exact && back.iter().all(|&back| back));
        }
    }
    (Status::SUCCESS, withdrawn, false)
}

/// The values that VP 0 writes to [`PORT`] with its next `N` OUTs, each of which the VMM
/// completes, or `None` if a dispatch ends otherwise.
fn outs<const N: usize>(child: u64) -> Option<[u64; N]> {
    timed_outs(child).map(|(values, _)| values)
}

/// The host's TSC before and after a dispatch.
type Window = (u64, u64);

/// `outs`, with the host's TSC window around the dispatch that ended with each OUT.
fn timed_outs<const N: usize>(child: u64) -> Option<([u64; N], [Window; N])> {
    let mut values = [0; N];
    let mut times = [(0, 0); N];
    for (value, time) in values.iter_mut().zip(&mut times) {
        let before = x86::rdtsc();
        let outcome = dispatch(child, 0);
        *time = (before, x86::rdtsc());
        if outcome != Ok(DispatchOutcome::EXIT) {
            return None;
        }
        let (rip, rax, len) = port_write(0)?;
        // Only the code's `out e9h, eax` has three bytes. A handler's or a fallback's two-byte
        // `out e9h, al` means that something faulted or got through, and completing it would leave
        // the VP spinning for the next dispatch.
        if len != 3 {
            return None;
        }
        *value = rax & 0xffff_ffff;
        set_rip(rip + len);
    }
    Some((values, times))
}

/// VP `vp`'s last dispatch's exit, if it's a write to [`PORT`]: the OUT's IP, RAX, and length.
fn port_write(vp: u64) -> Option<(u64, u64, u64)> {
    let message = control(vp).message;
    // SAFETY: the payload holds at least an IoPortIntercept, which is plain data.
    let io = unsafe {
        message
            .payload
            .as_ptr()
            .cast::<IoPortIntercept>()
            .read_unaligned()
    };
    (message.header.kind == MessageType::X64_IO_PORT_INTERCEPT && io.port == PORT).then_some((
        io.header.rip,
        io.rax,
        u64::from(io.header.instruction_length_and_cr8 & 0xf),
    ))
}

/// Register `name` of VP 0 of `child`, through GetVpRegisters.
fn register(child: u64, name: RegisterName) -> Result<u64, Status> {
    let input = [child, 1 << 32, u64::from(name.0)];
    // SAFETY: GetVpRegisters writes only the output page.
    match status(unsafe { hypercall::paged(Control::simple(CallCode::GET_VP_REGISTERS), input) }) {
        Status::SUCCESS => Ok(hypercall::output(0)),
        status => Err(status),
    }
}

/// Sets register `name` of VP 0 of `child` to `value`, through SetVpRegisters.
fn set_register(child: u64, name: RegisterName, value: u64) -> Status {
    let input = [child, 1 << 32, u64::from(name.0), 0, value, 0];
    // SAFETY: SetVpRegisters writes none of the root's memory but the VP's register page and, for
    // a value that enables or moves the reference TSC page, the page, which the case gave the
    // child.
    status(unsafe { hypercall::paged(Control::simple(CallCode::SET_VP_REGISTERS), input) })
}

/// DispatchVp of VP `vp` of `child`: its outcome, or the status that it failed with.
fn dispatch(child: u64, vp: u64) -> Result<DispatchOutcome, Status> {
    match fast(CallCode::DISPATCH_VP, child, vp) {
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

/// MapGpaPages of root frame `frame` at guest page `page` of `child`, with rights `rights`.
fn map(child: u64, page: u64, frame: u64, rights: u64) -> Status {
    let Some(control) = Control::rep(CallCode::MAP_GPA_PAGES, 1) else {
        return hypercall::RAISED;
    };
    // SAFETY: the case gives the child its own pages, which it writes only before it maps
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
fn shared(i: usize) -> *mut u8 {
    SHARED.0.get().cast::<Page>().wrapping_add(i).cast()
}

/// The frame number of page `i` of [`SHARED`].
fn frame(i: usize) -> u64 {
    hypercall::physical(shared(i)) >> 12
}

/// The reference TSC page, as hv wrote it in page `i` of [`SHARED`], which the child maps at guest
/// page [`REFERENCE_PAGE`] or [`MOVED_PAGE`].
fn tsc_page(i: usize) -> *const ReferenceTscPage {
    shared(i).cast()
}

/// Writes `bytes` at `offset` in page `i` of [`SHARED`].
fn write<const N: usize>(i: usize, (offset, bytes): (usize, [u8; N])) {
    assert!(offset + N <= PAGE_SIZE);
    for (k, byte) in bytes.into_iter().enumerate() {
        // SAFETY: the page is the case's, and the child doesn't run yet.
        unsafe { shared(i).add(offset + k).write_volatile(byte) };
    }
}

/// Fills page `i` of [`SHARED`] with `byte`.
fn fill(i: usize, byte: u8) {
    for k in 0..PAGE_SIZE {
        // SAFETY: the page is the case's, and the child doesn't run yet.
        unsafe { shared(i).add(k).write_volatile(byte) };
    }
}

/// VP `vp`'s control page, as hv left it.
fn control(vp: u64) -> ControlPage {
    let (page, _) = RUN_PAGES[vp as usize];
    // SAFETY: the page is the VP's control page, which hv writes only while a dispatch runs.
    unsafe { shared(page).cast::<ControlPage>().read_volatile() }
}

/// Sets VP 0's RIP through its register page, as a VMM that completes an instruction does.
fn set_rip(rip: u64) {
    let registers = shared(REGISTERS).cast::<RegisterPage>();
    // SAFETY: the register page is the VP's, which hv rewrote when the last dispatch ended, and no
    // dispatch runs now.
    unsafe {
        (&raw mut (*registers).rip).write_volatile(rip);
        let dirty = (&raw const (*registers).dirty).read_volatile();
        (&raw mut (*registers).dirty)
            .write_volatile(dirty | RegisterPage::DIRTY_INSTRUCTION_POINTER);
    }
}

/// Sets VP 0's RSP through its register page, the other general registers as they are.
fn set_rsp(rsp: u64) {
    let registers = shared(REGISTERS).cast::<RegisterPage>();
    // SAFETY: as in `set_rip`.
    unsafe {
        let mut gp = (&raw const (*registers).gp).read_volatile();
        gp[4] = rsp;
        (&raw mut (*registers).gp).write_volatile(gp);
        let dirty = (&raw const (*registers).dirty).read_volatile();
        (&raw mut (*registers).dirty).write_volatile(dirty | RegisterPage::DIRTY_GENERAL_PURPOSE);
    }
}
