// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! TranslateGva in 4-level paging, through a PML4E with bit 8 set (docs/abi.md, "Translation and
//! events"; `child-tests`): Intel's processors ignore that bit, while AMD's and Hygon's reserve it
//! (APM Vol. 2 §5.4.1), and hv's walk follows the vendor of CPUID leaf 0, which its glue records
//! at boot. The `translate` case's 32-bit paging has no PML4E. This case builds a child in setup
//! with one VP, which never runs, gives it long mode in its CPUID table, maps three pages that hold
//! its PML4, PDPT, and page directory, puts the VP in 4-level paging through them with
//! SetVpRegisters, and checks that:
//! - through a PML4E without bit 8, a page of a 2 MB page translates to its guest-physical page;
//! - through a PML4E with bit 8 set, to the same tables, the same page translates as well on
//!   Intel's processors, and the walk ends with INVALID_PAGE_TABLE_FLAGS, a reserved-bit fault,
//!   on AMD's and Hygon's;
//! - where the CPUs have protection keys, the walk honours the VP's PKRU (`pkru`).

mod pkru;

use core::cell::UnsafeCell;

use hv_abi::event::{TranslateFlags, TranslateResult};
use hv_abi::hypercall::{CallCode, Control, PAGE_SIZE, Status};
use hv_abi::memory::Access;
use hv_abi::register::RegisterName;

use crate::harness::Harness;
use crate::hypercall::{self, Frames, Regs};
use crate::{catch, x86};

/// The pages that the case deposits in hv's pool, for the child's metadata: its EPT or NPT tables,
/// and its VP's record, control block, XSAVE area, and CPUID table.
static POOL: Frames<16> = Frames::new();

#[repr(C, align(4096))]
struct Page([u8; PAGE_SIZE]);

/// The root pages that the case shares with hv and the child: the VP's run page, then the child's
/// PML4, PDPT, and page directory, and the VP's XSAVE state, which `pkru` gets and sets.
struct Shared(UnsafeCell<[Page; 6]>);

// SAFETY: only the BSP's cases use the pages, one call at a time.
unsafe impl Sync for Shared {}

static SHARED: Shared = Shared(UnsafeCell::new([const { Page([0; PAGE_SIZE]) }; 6]));

/// The pages of [`SHARED`].
const CONTROL: usize = 0;
const REGISTERS: usize = 1;
const PML4: usize = 2;
const PDPT: usize = 3;
const PD: usize = 4;
const XSAVE_STATE: usize = 5;

/// The guest pages of the PML4, the PDPT, and the page directory, each with its page of
/// [`SHARED`].
const PML4_PAGE: u64 = 0x20;
const PDPT_PAGE: u64 = 0x21;
const PD_PAGE: u64 = 0x22;
const TABLES: [(u64, usize); 3] = [(PML4_PAGE, PML4), (PDPT_PAGE, PDPT), (PD_PAGE, PD)];
/// The 2 MB page at 4020_0000h that the page directory's entry 0 maps, which the child doesn't map,
/// and the guest-virtual pages that the case translates: page 5 of the first 2 MB, through PML4E 0,
/// and the same page 512 GB higher, through PML4E 1, which sets bit 8.
const LARGE_PAGE: u64 = 0x4_0200;
const OFFSET: u64 = 5;
const CLEAR_PAGE: u64 = OFFSET;
const BIT8_PAGE: u64 = 1 << 27 | OFFSET;
/// The present and writable flags of a paging-structure entry, PS of a page directory entry that
/// maps a 2 MB page, and bit 8 of a PML4E.
const P: u64 = 1;
const RW: u64 = 1 << 1;
const PS: u64 = 1 << 7;
const BIT8: u64 = 1 << 8;
/// CR0 with paging, write protection, and protection on (PG, WP, ET, and PE), CR4.PAE, and EFER's
/// LME and LMA: 4-level paging.
const LONG_CR0: u64 = 0x8001_0011;
const LONG_CR4: u64 = 1 << 5;
const LONG_EFER: u64 = 0x500;
/// CPUID.80000001H:EDX.LM, which the VP's table reports so that its EFER may set LME and LMA.
const LONG_MODE: u32 = 1 << 29;

pub fn run(h: &mut Harness) {
    if !hypercall::ready(h, "TranslateGva in 4-level paging") {
        return;
    }
    let (child, built) = setup(h);
    if let Some(child) = child.filter(|_| built) {
        walks(h, child);
        pkru::run(h, child);
    }
    if let Some(child) = child {
        teardown(h, child);
    }
}

/// Builds the child: deposits [`POOL`], creates the child and its VP 0, gives the VP long mode,
/// writes and maps its paging structures, and puts the VP in 4-level paging. Returns the child, if
/// it exists, and whether every step succeeded.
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
    write_entry(PML4, 0, PDPT_PAGE << 12 | P | RW);
    write_entry(PML4, 1, PDPT_PAGE << 12 | P | RW | BIT8);
    write_entry(PDPT, 0, PD_PAGE << 12 | P | RW);
    write_entry(PD, 0, LARGE_PAGE << 12 | P | RW | PS);
    pkru::write_entries();
    let input = [child, 0, frame(CONTROL), frame(REGISTERS)];
    // SAFETY: CreateVp makes the run page's frames the VP's, which the case only names.
    let created = status(unsafe { hypercall::paged(Control::simple(CallCode::CREATE_VP), input) });
    h.check(
        "CreateVp creates VP 0, with its run page",
        created == Status::SUCCESS,
    );
    let entry = [0x8000_0001, 0, 0, u64::from(LONG_MODE)];
    // SAFETY: SetVpCpuid writes none of the root's memory.
    let cpuid = status(unsafe {
        hypercall::paged(
            Control::simple(CallCode::SET_VP_CPUID),
            [child, 1 << 32].into_iter().chain(entry),
        )
    });
    h.check("SetVpCpuid gives VP 0 long mode", cpuid == Status::SUCCESS);
    let rw = Access::READ.0 | Access::WRITE.0;
    let mapped = TABLES
        .into_iter()
        .all(|(page, i)| map(child, page, frame(i), rw) == Status::SUCCESS);
    h.check(
        "MapGpaPages maps the child's PML4, PDPT, and page directory",
        mapped,
    );
    let paged = set_registers(
        child,
        &[
            (RegisterName::CR0, LONG_CR0, 0),
            (RegisterName::CR3, PML4_PAGE << 12, 0),
            (RegisterName::CR4, LONG_CR4, 0),
            (RegisterName::EFER, LONG_EFER, 0),
        ],
    );
    h.check(
        "SetVpRegisters puts the VP in 4-level paging, through the PML4",
        paged == Status::SUCCESS,
    );
    let built = deposited == Status::SUCCESS
        && created == Status::SUCCESS
        && cpuid == Status::SUCCESS
        && mapped
        && paged == Status::SUCCESS;
    (Some(child), built)
}

/// The walks, of the VP that never ran, through each PML4E to the same 2 MB page. The expectation
/// for bit 8 follows the vendor that the root sees in CPUID leaf 0, which hypercalls take too.
fn walks(h: &mut Harness, child: u64) {
    let read = TranslateFlags::VALIDATE_READ;
    let mapped = Ok((TranslateResult::SUCCESS, LARGE_PAGE | OFFSET));
    h.check(
        "through a PML4E without bit 8, a page of a 2 MB page translates to its guest-physical page",
        translate(child, CLEAR_PAGE, read) == mapped,
    );
    let through_bit8 = translate(child, BIT8_PAGE, read);
    if x86::vmmcall() {
        h.check(
            "through a PML4E with bit 8 set, the walk ends with INVALID_PAGE_TABLE_FLAGS: AMD's \
             and Hygon's processors reserve the bit",
            through_bit8.map(|(result, _)| result) == Ok(TranslateResult::INVALID_PAGE_TABLE_FLAGS),
        );
    } else {
        h.check(
            "through a PML4E with bit 8 set, the page translates as well: Intel's processors \
             ignore the bit",
            through_bit8 == mapped,
        );
    }
}

/// Deletes the VP, unmaps the child's pages, deletes the child, and withdraws the pool's pages.
fn teardown(h: &mut Harness, child: u64) {
    let deleted = status(fast(CallCode::DELETE_VP, child, 0));
    h.check("DeleteVp deletes the VP", deleted == Status::SUCCESS);
    let unmapped = TABLES
        .into_iter()
        .all(|(page, _)| unmap(child, page) == Status::SUCCESS);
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

/// SetVpRegisters of VP 0 of `child`, with each register's name and the low and high quadwords of
/// its value: the call's status.
fn set_registers(child: u64, registers: &[(RegisterName, u64, u64)]) -> Status {
    let header = [child, (registers.len() as u64) << 32];
    let words = registers
        .iter()
        .flat_map(|&(name, low, high)| [u64::from(name.0), 0, low, high]);
    let set = Control::simple(CallCode::SET_VP_REGISTERS);
    // SAFETY: SetVpRegisters writes none of the root's memory but the VP's register page.
    status(unsafe { hypercall::paged(set, header.into_iter().chain(words)) })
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

/// Writes 4-level paging's 8-byte entry `value` at index `index` of page `i` of [`SHARED`].
fn write_entry(i: usize, index: usize, value: u64) {
    assert!(index < PAGE_SIZE / 8);
    // SAFETY: the page is the case's, 4 KiB aligned, and the child never runs, so nothing else
    // writes it.
    unsafe { page(i).cast::<u64>().add(index).write_volatile(value) };
}
