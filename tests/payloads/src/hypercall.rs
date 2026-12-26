// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's hypercalls, which the root makes at CPL 0 with VMCALL, or with VMMCALL on AMD's and Hygon's
//! processors (hv-abi's `hypercall` module and docs/abi.md): the control word in RCX, the physical
//! addresses of the input and output pages, or a fast call's inputs, in RDX and R8, and the result
//! value in RAX. When hv continues a rep call, it moves RCX's rep start index on and returns to the
//! same instruction, which runs again, so [`call`] returns once the call completes, with the RCX
//! that hv left.
//!
//! Only the BSP's cases make calls, one at a time, so they share one input page and one output
//! page. Every v0 input and output is made of 64-bit words. The world case also has an AP make a
//! fast call, which uses neither page, while the BSP waits for it.

use core::cell::UnsafeCell;

use hv_abi::discovery::{LEAF_PRIVILEGES, LEAF_VENDOR, Privileges, SIGNATURE};
use hv_abi::hypercall::{CallCode, CallResult, Control, PAGE_SIZE, Status};
use hv_abi::memory::WITHDRAW_MAX_REPS;

use crate::boot;
use crate::catch::{self, Exception};
use crate::cmdline::Env;
use crate::harness::Harness;
use crate::x86;

/// The 64-bit words of a page.
pub const WORDS: usize = PAGE_SIZE / size_of::<u64>();
/// The status of a hypercall whose instruction raised an exception, which hv never returns.
pub const RAISED: Status = Status(0xffff);
/// The most WithdrawMemory calls that [`drain`] makes: hv's pool holds 1/64 of the root's RAM by
/// default, so 512 pages a call empty the pool of a root with 1 TiB of RAM.
const DRAIN_CALLS: usize = 8192;

#[repr(C, align(4096))]
struct Page([u64; WORDS]);

/// What a hypercall leaves in the registers: the result value in RAX, the control word in RCX, whose
/// rep start index hv moves on when it continues a rep call, and RDX and R8, of which hv changes only
/// RDX, for a DispatchVp that succeeds.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Regs {
    pub result: CallResult,
    pub control: Control,
    pub rdx: u64,
    pub r8: u64,
}

/// The input and output pages.
struct Pages {
    input: UnsafeCell<Page>,
    output: UnsafeCell<Page>,
}

// SAFETY: only the BSP's cases use the pages, one call at a time.
unsafe impl Sync for Pages {}

static PAGES: Pages = Pages {
    input: UnsafeCell::new(Page([0; WORDS])),
    output: UnsafeCell::new(Page([0; WORDS])),
};

/// `N` pages that the payload never reads or writes: it only names their frames in calls, which
/// give them to hv's pool or map them into a child.
pub struct Frames<const N: usize>(UnsafeCell<[Page; N]>);

// SAFETY: the payload never reads or writes the pages.
unsafe impl<const N: usize> Sync for Frames<N> {}

impl<const N: usize> Frames<N> {
    pub const fn new() -> Self {
        Self(UnsafeCell::new([const { Page([0; WORDS]) }; N]))
    }

    /// The frame number of page `i`.
    pub fn frame(&self, i: usize) -> u64 {
        assert!(i < N);
        physical(self.0.get().cast::<Page>().wrapping_add(i)) >> 12
    }
}

/// The physical address of `object`, which the image holds.
pub fn physical<T>(object: *const T) -> u64 {
    boot::physical(object as u64)
}

/// Whether hv takes the root's calls: its discovery leaves give the root every v0 call class, and
/// the hypercall instruction doesn't raise #UD, as it does while hv's run loop has no hypercall
/// dispatcher.
pub fn available() -> bool {
    let vendor = x86::cpuid(LEAF_VENDOR, 0);
    let privileges = x86::cpuid(LEAF_PRIVILEGES, 0).eax;
    if [vendor.ebx, vendor.ecx, vendor.edx] != SIGNATURE
        || privileges & Privileges::ROOT.0 != Privileges::ROOT.0
    {
        return false;
    }
    // SAFETY: call code 0 names no call, so hv fails it without touching memory.
    unsafe { call(Control(0), 0, 0) }.is_ok()
}

/// Whether the case can make calls. If it can't, reports `what` as skipped, with the reason.
pub fn ready(h: &mut Harness, what: &str) -> bool {
    match h.env() {
        Env::Native => h.skip(what, "only under hv"),
        Env::Hv if !available() => h.skip(what, "hv doesn't take the root's calls"),
        Env::Hv => return true,
    }
    false
}

/// Makes the call `control` with `rdx` and `r8`, and returns the registers that it leaves, or the
/// exception that the hypercall instruction raises.
///
/// # Safety
///
/// The call must not break the payload's memory safety: hv may write the page that R8 names, and a
/// deposit or a map gives the frames that it names to hv or to a child, so the payload must leave
/// them alone.
pub unsafe fn call(control: Control, rdx: u64, r8: u64) -> Result<Regs, Exception> {
    // SAFETY: the caller guarantees that the call is harmless.
    let [rax, rcx, rdx, r8] = unsafe { catch::vmcall(control.0, rdx, r8) }?;
    Ok(Regs {
        result: CallResult(rax),
        control: Control(rcx),
        rdx,
        r8,
    })
}

/// Copies `words` to the start of the input page, and returns the page's physical address.
pub fn write_input(words: impl IntoIterator<Item = u64>) -> u64 {
    let page = PAGES.input.get();
    for (i, word) in words.into_iter().enumerate() {
        assert!(i < WORDS);
        // SAFETY: the page holds `WORDS` words, and only the BSP's cases use it, one call at a time.
        unsafe { page.cast::<u64>().add(i).write_volatile(word) };
    }
    physical(page)
}

/// The physical address of the output page.
pub fn output_page() -> u64 {
    physical(PAGES.output.get())
}

/// Word `i` of the output page.
pub fn output(i: usize) -> u64 {
    assert!(i < WORDS);
    // SAFETY: as in `write_input`.
    unsafe { PAGES.output.get().cast::<u64>().add(i).read_volatile() }
}

/// Makes the call `control` with `input` at the start of the input page, and the output page; read
/// its output with [`output`].
///
/// # Safety
///
/// As for [`call`]: the call writes only the output page, but a deposit or a map gives away the
/// frames that `input` names.
pub unsafe fn paged(
    control: Control,
    input: impl IntoIterator<Item = u64>,
) -> Result<Regs, Exception> {
    let input = write_input(input);
    // SAFETY: the caller guarantees that the call is harmless, and R8 names the output page.
    unsafe { call(control, input, output_page()) }
}

/// A call's status and reps completed, from the registers that it left, or [`RAISED`].
pub fn outcome(regs: Result<Regs, Exception>) -> (Status, u16) {
    regs.map_or((RAISED, 0), |regs| {
        (regs.result.status(), regs.result.reps_completed())
    })
}

/// CreatePartition with `flags`: the new child, or the status.
pub fn create(flags: u64) -> Result<u64, Status> {
    let control = Control::simple(CallCode::CREATE_PARTITION);
    // SAFETY: CreatePartition writes only the output page.
    match outcome(unsafe { paged(control, [flags]) }) {
        (Status::SUCCESS, _) => Ok(output(0)),
        (status, _) => Err(status),
    }
}

/// DepositMemory of `frames`, one per rep, with `flags`: the status and the reps completed.
///
/// # Safety
///
/// The payload must leave the frames alone until it withdraws them.
pub unsafe fn deposit(flags: u64, frames: &[u64]) -> (Status, u16) {
    let control = u16::try_from(frames.len())
        .ok()
        .and_then(|count| Control::rep(CallCode::DEPOSIT_MEMORY, count));
    let Some(control) = control else {
        return (RAISED, 0);
    };
    // SAFETY: the caller guarantees that the payload leaves the frames alone.
    outcome(unsafe { paged(control, [flags].into_iter().chain(frames.iter().copied())) })
}

/// WithdrawMemory of `count` pages: the status and the reps completed. Output word `i` holds rep
/// `i`'s frame.
pub fn withdraw(count: u16) -> (Status, u16) {
    let Some(control) = Control::rep(CallCode::WITHDRAW_MEMORY, count) else {
        return (RAISED, 0);
    };
    // SAFETY: WithdrawMemory writes only the output page, and gives the root back its own pages.
    outcome(unsafe { paged(control, [0]) })
}

/// Withdraws pages until hv's pool is empty, and returns the status that ended it: NO_RESOURCES,
/// unless a call fails otherwise or the pool doesn't empty. An earlier case's pages go back to the
/// root, which owns them.
pub fn drain() -> Status {
    for _ in 0..DRAIN_CALLS {
        match withdraw(WITHDRAW_MAX_REPS) {
            (Status::SUCCESS, _) => {}
            (status, _) => return status,
        }
    }
    Status::SUCCESS
}
