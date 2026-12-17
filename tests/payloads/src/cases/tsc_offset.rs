// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's TSC offset as the child sees it (`child-tests`): the case gives a child a nonzero
//! TSC_OFFSET in setup, and checks that the RDTSC of the child's VP returns the host's TSC plus the
//! offset, modulo 2^64, somewhere between the root's own reads of the TSC right before and right
//! after the dispatch that ran it, on the same CPU. The root's TSC_OFFSET is 0, so its reads are
//! the host's TSC.
//!
//! The check passes only when the root's reads lie close enough together that a VP without the
//! offset would fall outside them: a window that couldn't tell the offset from 0 fails it. The case
//! reports only the outcome, not the counter's values.

use core::cell::UnsafeCell;

use hv_abi::hypercall::{CallCode, Control, PAGE_SIZE, Status};
use hv_abi::memory::{Access, WITHDRAW_MAX_REPS};
use hv_abi::message::{IoPortIntercept, MessageType};
use hv_abi::partition::Property;
use hv_abi::run_page::{ControlPage, RegisterPage};
use hv_abi::vp::DispatchOutcome;

use crate::harness::Harness;
use crate::hypercall::{self, Frames, Regs};
use crate::{catch, x86};

/// The pages that the case deposits in hv's pool, for the child's metadata: its EPT tables, and
/// its VP's control block, XSAVE area, and CPUID table.
static POOL: Frames<POOL_PAGES> = Frames::new();
const POOL_PAGES: usize = 32;

#[repr(C, align(4096))]
struct Page([u8; PAGE_SIZE]);

/// The root pages that the case shares with hv and the child: the VP's run page, then the child's
/// reset page.
struct Shared(UnsafeCell<[Page; 3]>);

// SAFETY: only the BSP's cases use the pages, one call at a time.
unsafe impl Sync for Shared {}

static SHARED: Shared = Shared(UnsafeCell::new([const { Page([0; PAGE_SIZE]) }; 3]));

/// The pages of [`SHARED`].
const CONTROL: usize = 0;
const REGISTERS: usize = 1;
const RESET: usize = 2;

/// The child's TSC offset: far from 0 both ways modulo 2^64, so that a window of the root's reads
/// tells it from 0, with bits set in both halves, so that a missing, truncated, or negated offset
/// fails the check.
const OFFSET: u64 = 0x9e37_79b9_7f4a_7c15;

/// The guest page of the reset page, which holds the code.
const RESET_PAGE: u64 = 0xf_ffff;

/// The code at F000:F000: `rdtsc`, then EAX and EDX, each written as `out E9h, eax`, low half
/// first, then `jmp $`.
const CODE: (usize, [u8; 13]) = (
    0,
    [
        0x0f, 0x31, // rdtsc
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x66, 0x89, 0xd0, // mov eax, edx
        0x66, 0xe7, 0xe9, // out e9h, eax
        0xeb, 0xfe, // jmp $
    ],
);
/// The reset vector at F000:FFF0: `jmp near F000h`.
const RESET_VECTOR: (usize, [u8; 3]) = (0xff0, [0xe9, 0x0d, 0xf0]);
/// The port that the code writes.
const PORT: u16 = 0xe9;

pub fn run(h: &mut Harness) {
    if !hypercall::ready(h, "a child's TSC offset") {
        return;
    }
    let (child, built) = setup(h);
    if let Some(child) = child.filter(|_| built) {
        read(h, child);
    }
    match child {
        Some(child) => teardown(h, child),
        // CreatePartition failed, but the pool still holds the deposit.
        None => withdraw(h),
    }
}

/// Builds the child: deposits [`POOL`], creates the child, sets its TSC offset to [`OFFSET`],
/// creates its VP 0, writes and maps its reset page, and finalizes it. Returns the child, if it
/// exists, and whether every step succeeded.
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
    let input = [child, u64::from(Property::TSC_OFFSET.0), OFFSET];
    // SAFETY: SetPartitionProperty writes none of the root's memory.
    let offset = status(unsafe {
        hypercall::paged(Control::simple(CallCode::SET_PARTITION_PROPERTY), input)
    });
    h.check(
        "SetPartitionProperty sets the child's TSC offset",
        offset == Status::SUCCESS,
    );
    write(RESET, CODE);
    write(RESET, RESET_VECTOR);
    let input = [child, 0, frame(CONTROL), frame(REGISTERS)];
    // SAFETY: CreateVp makes the run page's frames the VP's, which the case only reads and
    // writes as hv's run page.
    let created = status(unsafe { hypercall::paged(Control::simple(CallCode::CREATE_VP), input) });
    h.check(
        "CreateVp creates VP 0 in its reset state, with its run page",
        created == Status::SUCCESS,
    );
    let rx = Access::READ.0 | Access::EXECUTE.0;
    let mapped = map(child, RESET_PAGE, frame(RESET), rx) == Status::SUCCESS;
    h.check("MapGpaPages maps the child's reset page", mapped);
    let finalized = status(fast(CallCode::FINALIZE_PARTITION, child, 0));
    h.check(
        "FinalizePartition ends the child's setup",
        finalized == Status::SUCCESS,
    );
    let built = deposited == Status::SUCCESS
        && offset == Status::SUCCESS
        && created == Status::SUCCESS
        && mapped
        && finalized == Status::SUCCESS;
    (Some(child), built)
}

/// The VP's RDTSC, in the first dispatch, returns the host's TSC plus [`OFFSET`], modulo 2^64,
/// between the root's reads of the TSC around that dispatch; the second dispatch only writes out
/// the high half.
fn read(h: &mut Harness, child: u64) {
    let what = "a VP's RDTSC returns the host's TSC plus its partition's TSC_OFFSET, modulo 2^64, \
                between the root's reads around the dispatch that ran it";
    let before = x86::rdtsc();
    let low = out(child);
    let after = x86::rdtsc();
    let Some((low, high)) = low.zip(out(child)) else {
        h.check(what, false);
        return;
    };
    h.check(what, offset_applied(low | high << 32, before, after));
}

/// Whether `sample`, a read of the child's TSC between the host's reads `before` and `after`, is
/// the host's TSC plus [`OFFSET`] then, modulo 2^64. Every sample that 0 would explain lies in
/// `[before, after]`, and every sample that [`OFFSET`] would explain lies [`OFFSET`] past that:
/// unless the window is shorter than [`OFFSET`] both ways, the two overlap, and the sample shows
/// nothing, so the check fails.
fn offset_applied(sample: u64, before: u64, after: u64) -> bool {
    let window = after.wrapping_sub(before);
    let tells_from_0 = before <= after && window < OFFSET.min(OFFSET.wrapping_neg());
    tells_from_0 && sample.wrapping_sub(OFFSET).wrapping_sub(before) <= window
}

/// Deletes the VP, unmaps the child's page, deletes the child, and withdraws the pool's pages.
fn teardown(h: &mut Harness, child: u64) {
    let deleted = status(fast(CallCode::DELETE_VP, child, 0));
    h.check("DeleteVp deletes the idle VP", deleted == Status::SUCCESS);
    h.check(
        "UnmapGpaPages unmaps the child's page",
        unmap(child, RESET_PAGE) == Status::SUCCESS,
    );
    let gone = status(fast(CallCode::DELETE_PARTITION, child, 0));
    h.check("DeletePartition deletes the child", gone == Status::SUCCESS);
    withdraw(h);
}

/// Withdraws the pool's pages, which must be exactly the case's.
fn withdraw(h: &mut Harness) {
    let (status, exact) = withdraw_all();
    h.check(
        "WithdrawMemory gives back exactly the pages that the case deposited",
        status == Status::NO_RESOURCES && exact,
    );
}

/// Withdraws hv's pool until it's empty: the status that ended it, NO_RESOURCES unless a call
/// failed otherwise, and whether the pages that came back are exactly [`POOL`]'s, each once.
fn withdraw_all() -> (Status, bool) {
    let mut back = [false; POOL_PAGES];
    let mut exact = true;
    for _ in 0..=POOL_PAGES / usize::from(WITHDRAW_MAX_REPS) + 1 {
        let (status, reps) = hypercall::withdraw(WITHDRAW_MAX_REPS);
        for i in 0..usize::from(reps) {
            let frame = hypercall::output(i);
            match (0..POOL_PAGES).find(|&k| POOL.frame(k) == frame) {
                Some(k) if !back[k] => back[k] = true,
                _ => exact = false,
            }
        }
        if status != Status::SUCCESS {
            return (status, exact && back.iter().all(|&back| back));
        }
    }
    (Status::SUCCESS, false)
}

/// The value that the VP writes to [`PORT`] with its next OUT, which the VMM completes, or `None`
/// if the dispatch ends otherwise.
fn out(child: u64) -> Option<u64> {
    if dispatch(child) != Ok(DispatchOutcome::EXIT) {
        return None;
    }
    let (rip, rax, len) = port_write()?;
    // Only the code's `out e9h, eax` has three bytes.
    if len != 3 {
        return None;
    }
    set_rip(rip + len);
    Some(rax & 0xffff_ffff)
}

/// The last dispatch's exit, if it's a write to [`PORT`]: the OUT's IP, RAX, and length.
fn port_write() -> Option<(u64, u64, u64)> {
    let message = control().message;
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

/// MapGpaPages of root frame `frame` at guest page `page` of `child`, with rights `rights`.
fn map(child: u64, page: u64, frame: u64, rights: u64) -> Status {
    let Some(control) = Control::rep(CallCode::MAP_GPA_PAGES, 1) else {
        return hypercall::RAISED;
    };
    // SAFETY: the case gives the child its own page, which it writes only before it maps it.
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

/// Writes `bytes` at `offset` in page `i` of [`SHARED`].
fn write<const N: usize>(i: usize, (offset, bytes): (usize, [u8; N])) {
    assert!(offset + N <= PAGE_SIZE);
    for (k, byte) in bytes.into_iter().enumerate() {
        // SAFETY: the page is the case's, and the child doesn't run yet.
        unsafe { shared(i).add(offset + k).write_volatile(byte) };
    }
}

/// The run page's control page, as hv left it.
fn control() -> ControlPage {
    // SAFETY: the page is the VP's control page, which hv writes only while a dispatch runs.
    unsafe { shared(CONTROL).cast::<ControlPage>().read_volatile() }
}

/// Sets the VP's RIP through its register page, as a VMM that completes an instruction does.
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
