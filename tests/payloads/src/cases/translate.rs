// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! TranslateGva (docs/abi.md, "Translation and events"; `hypercall-core`): hv walks an idle VP's
//! page tables in its child's memory, as an access with the given checks would, and returns the
//! TLFS result code and the guest-physical page. The case builds a child in setup with one VP,
//! which never runs, maps two pages that hold 32-bit page tables, turns the VP's paging on through
//! them with SetVpRegisters, and checks that:
//! - a page that the tables map translates to its guest-physical page, which the child needn't
//!   map;
//! - a page that they leave out isn't present;
//! - with CR0.WP set, a supervisor write to a read-only page is a privilege violation;
//! - the TLFS's flag that would set the accessed and dirty bits fails the call;
//! - with CR3 at a guest page that the child doesn't map, the walk ends with GPA_UNMAPPED.

use core::cell::UnsafeCell;

use hv_abi::event::{TranslateFlags, TranslateResult};
use hv_abi::hypercall::{CallCode, Control, PAGE_SIZE, Status};
use hv_abi::memory::Access;
use hv_abi::register::RegisterName;

use crate::catch;
use crate::harness::Harness;
use crate::hypercall::{self, Frames, Regs};

/// The pages that the case deposits in hv's pool, for the child's metadata: its EPT tables, and
/// its VP's record, control block, XSAVE area, and CPUID table.
static POOL: Frames<16> = Frames::new();

#[repr(C, align(4096))]
struct Page([u8; PAGE_SIZE]);

/// The root pages that the case shares with hv and the child: the VP's run page, then the child's
/// page directory and page table.
struct Shared(UnsafeCell<[Page; 4]>);

// SAFETY: only the BSP's cases use the pages, one call at a time.
unsafe impl Sync for Shared {}

static SHARED: Shared = Shared(UnsafeCell::new([const { Page([0; PAGE_SIZE]) }; 4]));

/// The pages of [`SHARED`].
const CONTROL: usize = 0;
const REGISTERS: usize = 1;
const DIRECTORY: usize = 2;
const TABLE: usize = 3;

/// The guest pages of the page directory and the page table, and one that the child doesn't map.
const DIRECTORY_PAGE: u64 = 0x20;
const TABLE_PAGE: u64 = 0x21;
const UNMAPPED_PAGE: u64 = 0x30;
/// The guest-virtual page that the tables map, at 4012_3000h (directory entry 100h, table entry
/// 123h), and the guest-physical page that they map it to, which the child doesn't map.
const VIRTUAL_PAGE: u64 = 0x4_0123;
const PHYSICAL_PAGE: u64 = 0xabc;
/// The present, writable, and user flags of 32-bit paging's entries.
const P: u32 = 1;
const RW: u32 = 1 << 1;
const US: u32 = 1 << 2;
/// CR0 with paging, write protection, and protection on (PG, WP, ET, and PE), which with CR4.PAE
/// clear is 32-bit paging.
const PAGED_CR0: u64 = 0x8001_0011;
/// The TLFS's flag that sets the accessed and dirty bits as the access would, which v0 refuses.
const SET_ACCESSED_DIRTY: TranslateFlags = TranslateFlags(1 << 4);

pub fn run(h: &mut Harness) {
    if !hypercall::ready(h, "TranslateGva") {
        return;
    }
    let (child, built) = setup(h);
    if let Some(child) = child.filter(|_| built) {
        walks(h, child);
    }
    if let Some(child) = child {
        teardown(h, child);
    }
}

/// Builds the child: deposits [`POOL`], creates the child and its VP 0, writes and maps its page
/// directory and page table, and turns the VP's paging on. Returns the child, if it exists, and
/// whether every step succeeded.
fn setup(h: &mut Harness) -> (Option<u64>, bool) {
    let frames: [u64; 16] = core::array::from_fn(|i| POOL.frame(i));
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
    write_entry(
        DIRECTORY,
        VIRTUAL_PAGE >> 10,
        (TABLE_PAGE << 12) as u32 | P | RW | US,
    );
    write_entry(
        TABLE,
        VIRTUAL_PAGE & 0x3ff,
        (PHYSICAL_PAGE << 12) as u32 | P | US,
    );
    let input = [child, 0, frame(CONTROL), frame(REGISTERS)];
    // SAFETY: CreateVp makes the run page's frames the VP's, which the case only names.
    let created = status(unsafe { hypercall::paged(Control::simple(CallCode::CREATE_VP), input) });
    h.check(
        "CreateVp creates VP 0, with its run page",
        created == Status::SUCCESS,
    );
    let rw = Access::READ.0 | Access::WRITE.0;
    let mapped = [(DIRECTORY_PAGE, DIRECTORY), (TABLE_PAGE, TABLE)]
        .into_iter()
        .all(|(page, i)| map(child, page, frame(i), rw) == Status::SUCCESS);
    h.check(
        "MapGpaPages maps the child's page directory and page table",
        mapped,
    );
    let paged = [
        (RegisterName::CR0, PAGED_CR0),
        (RegisterName::CR3, DIRECTORY_PAGE << 12),
    ]
    .into_iter()
    .all(|(name, value)| set_register(child, name, value) == Status::SUCCESS);
    h.check(
        "SetVpRegisters turns the VP's 32-bit paging on, through the page directory",
        paged,
    );
    let built = deposited == Status::SUCCESS && created == Status::SUCCESS && mapped && paged;
    (Some(child), built)
}

/// The walks, of the VP that never ran, through the tables in the child's memory.
fn walks(h: &mut Harness, child: u64) {
    let read = TranslateFlags::VALIDATE_READ;
    h.check(
        "a page that the tables map translates to its guest-physical page, which the child needn't map",
        translate(child, VIRTUAL_PAGE, read) == Ok((TranslateResult::SUCCESS, PHYSICAL_PAGE)),
    );
    h.check(
        "a page that the tables leave out isn't present",
        result(translate(child, VIRTUAL_PAGE + 1, read)) == Ok(TranslateResult::PAGE_NOT_PRESENT),
    );
    let write = translate(child, VIRTUAL_PAGE, TranslateFlags::VALIDATE_WRITE);
    h.check(
        "with CR0.WP set, a supervisor write to a read-only page is a privilege violation",
        result(write) == Ok(TranslateResult::PRIVILEGE_VIOLATION),
    );
    h.check(
        "the flag that would set the accessed and dirty bits fails with INVALID_PARAMETER",
        translate(child, VIRTUAL_PAGE, SET_ACCESSED_DIRTY) == Err(Status::INVALID_PARAMETER),
    );
    let moved = set_register(child, RegisterName::CR3, UNMAPPED_PAGE << 12);
    h.check(
        "with CR3 at a guest page that the child doesn't map, the walk ends with GPA_UNMAPPED",
        moved == Status::SUCCESS
            && result(translate(child, VIRTUAL_PAGE, read)) == Ok(TranslateResult::GPA_UNMAPPED),
    );
}

/// Deletes the VP, unmaps the child's pages, deletes the child, and withdraws the pool's pages.
fn teardown(h: &mut Harness, child: u64) {
    let deleted = status(fast(CallCode::DELETE_VP, child, 0));
    h.check("DeleteVp deletes the VP", deleted == Status::SUCCESS);
    let unmapped = [DIRECTORY_PAGE, TABLE_PAGE]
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

/// TranslateGva of guest-virtual page `page` of VP 0 of `child`, with `flags`: the walk's result
/// code and guest-physical page, or the status that the call failed with.
fn translate(
    child: u64,
    page: u64,
    flags: TranslateFlags,
) -> Result<(TranslateResult, u64), Status> {
    let input = [child, 0, flags.0, page];
    // SAFETY: TranslateGva writes only the output page.
    match status(unsafe { hypercall::paged(Control::simple(CallCode::TRANSLATE_GVA), input) }) {
        Status::SUCCESS => Ok((
            TranslateResult(hypercall::output(0) as u32),
            hypercall::output(1),
        )),
        status => Err(status),
    }
}

/// A translation's result code, without its page, which only a success sets.
fn result(translation: Result<(TranslateResult, u64), Status>) -> Result<TranslateResult, Status> {
    translation.map(|(result, _)| result)
}

/// SetVpRegisters of one register of VP 0 of `child`.
fn set_register(child: u64, name: RegisterName, value: u64) -> Status {
    let input = [child, 1 << 32, u64::from(name.0), 0, value, 0];
    // SAFETY: SetVpRegisters writes none of the root's memory but the VP's register page.
    status(unsafe { hypercall::paged(Control::simple(CallCode::SET_VP_REGISTERS), input) })
}

/// The fast call `code` with `rdx` and `r8`.
fn fast(code: CallCode, rdx: u64, r8: u64) -> Result<Regs, catch::Exception> {
    // SAFETY: the fast VP and partition calls that the case makes touch none of the root's memory.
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
    // SAFETY: the case gives the child its own pages, which it writes only before it maps them.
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

/// Writes 32-bit paging's 4-byte entry `value` at index `index` of page `i` of [`SHARED`].
fn write_entry(i: usize, index: u64, value: u32) {
    let offset = 4 * index as usize;
    assert!(offset + 4 <= PAGE_SIZE);
    // SAFETY: the page is the case's, 4 KiB aligned, and the child never runs, so nothing else
    // writes it.
    unsafe { page(i).add(offset).cast::<u32>().write_volatile(value) };
}
