// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Isolation (docs/PLAN.md section 9.4, `child-tests`; docs/abi.md): hv refuses the root's calls
//! that name a partition, a VP, or a page that the call may not use, and stays healthy. The other
//! cases check each call's own refusals; this one checks what keeps the partitions apart:
//! - the VP calls refuse the root, a child that doesn't exist, a VP that doesn't exist, an index
//!   above the VP limit, and a VP that exists already;
//! - SetVpRegisters refuses a value that is invalid on its own, and then sets none of the call's
//!   registers (`registers`);
//! - CreateVp refuses a run page that isn't root RAM that it may use: a page in hv's pool, a frame
//!   above RAM, a page that a child maps, another VP's run page, and one page as both of a run
//!   page's pages; and a VP's run page can't be mapped into a child or deposited;
//! - a page that one child maps can't be mapped into another, which doesn't see it;
//! - a map that names one root page in two reps maps it once, and keeps the first rep;
//! - after all of that, a new child gets a VP and a mapping, and once the children are gone hv's
//!   pool gives back exactly the pages that the case deposited, each once.

mod registers;

use hv_abi::hypercall::{CallCode, Control, Status};
use hv_abi::memory::{Access, WITHDRAW_MAX_REPS};
use hv_abi::register::RegisterName;

use crate::catch::Exception;
use crate::harness::Harness;
use crate::hypercall::{self, Frames, Regs};

/// The pages that the case deposits in hv's pool, for its children's metadata: their EPT tables,
/// and their VPs' blocks.
const POOL_PAGES: usize = 64;
static POOL: Frames<POOL_PAGES> = Frames::new();
/// The root pages that the case names in calls: two run pages, a page that a child maps, a page
/// that a map names twice, and the new child's page. hv writes the run pages, and the children may
/// write the others: the payload never reads or writes them.
static PAGES: Frames<7> = Frames::new();
const RUN_CONTROL: usize = 0;
const RUN_REGISTERS: usize = 1;
const SPARE_CONTROL: usize = 2;
const SPARE_REGISTERS: usize = 3;
const SHARED: usize = 4;
const TWICE: usize = 5;
const FRESH: usize = 6;

/// A partition ID that names no partition: above any that hv's cap allows.
const NOBODY: u64 = 0x3fff;
/// A VP index above any VP limit.
const NO_VP: u64 = 0xffff_ffff;
/// A frame above the root's RAM.
const ABOVE_RAM: u64 = 1 << 30;
/// The guest pages that the case maps.
const SHARED_PAGE: u64 = 0x10;
const TWICE_PAGE: u64 = 0x20;
const FRESH_PAGE: u64 = 0x30;
const RW: u64 = Access::READ.0 | Access::WRITE.0;

pub fn run(h: &mut Harness) {
    if !hypercall::ready(h, "the isolation checks") {
        return;
    }
    h.check(
        "WithdrawMemory empties hv's pool",
        hypercall::drain() == Status::NO_RESOURCES,
    );
    let pool: [u64; POOL_PAGES] = core::array::from_fn(|i| POOL.frame(i));
    // SAFETY: the payload never touches POOL's pages.
    let deposited = unsafe { hypercall::deposit(0, &pool) };
    h.check(
        "DepositMemory gives hv's pool the pages for the children",
        deposited == (Status::SUCCESS, POOL_PAGES as u16),
    );
    let (Ok(first), Ok(second)) = (hypercall::create(0), hypercall::create(0)) else {
        h.check("CreatePartition creates two children", false);
        hypercall::drain();
        return;
    };
    vp_ids(h, first);
    registers::check(h, first);
    run_pages(h, first, second);
    pages(h, first, second);
    let unmapped = unmap(first, SHARED_PAGE) == Status::SUCCESS
        && unmap(second, TWICE_PAGE) == Status::SUCCESS;
    h.check("UnmapGpaPages unmaps the children's pages", unmapped);
    h.check(
        "DeleteVp deletes the first child's VP",
        fast(CallCode::DELETE_VP, first, 0) == Status::SUCCESS,
    );
    let deleted = fast(CallCode::DELETE_PARTITION, first, 0) == Status::SUCCESS
        && fast(CallCode::DELETE_PARTITION, second, 0) == Status::SUCCESS;
    h.check("DeletePartition deletes both children", deleted);
    fresh(h);
    let (status, withdrawn, exact) = withdraw_all();
    h.check(
        format_args!(
            "WithdrawMemory gives back exactly the pages that the case deposited ({withdrawn} of \
             {POOL_PAGES}, then {status:?})"
        ),
        status == Status::NO_RESOURCES && exact,
    );
}

/// The VP calls refuse partitions and VPs that they may not name. `child` is a child in setup,
/// without VPs; the check leaves it VP 0, with the run page of [`RUN_CONTROL`] and
/// [`RUN_REGISTERS`].
fn vp_ids(h: &mut Harness, child: u64) {
    let (control, registers) = (PAGES.frame(SPARE_CONTROL), PAGES.frame(SPARE_REGISTERS));
    h.check(
        "CreateVp on the root fails with INVALID_PARTITION_ID",
        create_vp(0, 0, control, registers) == Status::INVALID_PARTITION_ID,
    );
    h.check(
        "CreateVp on a child that doesn't exist fails with INVALID_PARTITION_ID",
        create_vp(NOBODY, 0, control, registers) == Status::INVALID_PARTITION_ID,
    );
    h.check(
        "CreateVp at an index above the VP limit fails with INVALID_VP_INDEX",
        create_vp(child, NO_VP, control, registers) == Status::INVALID_VP_INDEX,
    );
    let created = create_vp(
        child,
        0,
        PAGES.frame(RUN_CONTROL),
        PAGES.frame(RUN_REGISTERS),
    );
    h.check("CreateVp creates VP 0", created == Status::SUCCESS);
    h.check(
        "CreateVp of a VP that exists fails with OBJECT_IN_USE",
        create_vp(child, 0, control, registers) == Status::OBJECT_IN_USE,
    );
    // VP 1 doesn't exist, and the root's VPs aren't the root's to name in these calls.
    let missing = [
        ("DeleteVp", fast(CallCode::DELETE_VP, child, 1)),
        ("GetVpRegisters", get_register(child, 1)),
        ("SetVpRegisters", set_register(child, 1)),
    ];
    for (call, status) in missing {
        h.check(
            format_args!("{call} of a VP that doesn't exist fails with INVALID_VP_INDEX"),
            status == Status::INVALID_VP_INDEX,
        );
    }
    let root = [
        ("DeleteVp", fast(CallCode::DELETE_VP, 0, 0)),
        ("DispatchVp", fast(CallCode::DISPATCH_VP, 0, 0)),
        ("GetVpRegisters", get_register(0, 0)),
        ("SetVpRegisters", set_register(0, 0)),
    ];
    for (call, status) in root {
        h.check(
            format_args!("{call} of the root's VP fails with INVALID_PARTITION_ID"),
            status == Status::INVALID_PARTITION_ID,
        );
    }
    h.check(
        "DispatchVp of a child that doesn't exist fails with INVALID_PARTITION_ID",
        fast(CallCode::DISPATCH_VP, NOBODY, 0) == Status::INVALID_PARTITION_ID,
    );
}

/// CreateVp takes only run pages that are root RAM that it may use, and a run page stays the VP's.
/// `first` has VP 0, whose run page is [`RUN_CONTROL`] and [`RUN_REGISTERS`]; the check maps
/// [`SHARED`] into it at [`SHARED_PAGE`]. `second` is a child in setup.
fn run_pages(h: &mut Harness, first: u64, second: u64) {
    let spare = PAGES.frame(SPARE_REGISTERS);
    h.check(
        "a run page in hv's pool fails with ACCESS_DENIED",
        create_vp(first, 1, POOL.frame(0), spare) == Status::ACCESS_DENIED,
    );
    h.check(
        "a run page above the root's RAM fails with ACCESS_DENIED",
        create_vp(first, 1, ABOVE_RAM, spare) == Status::ACCESS_DENIED,
    );
    let mapped = map(first, SHARED_PAGE, &[PAGES.frame(SHARED)]);
    h.check(
        "MapGpaPages maps a page into the first child",
        mapped == (Status::SUCCESS, 1),
    );
    h.check(
        "a run page that a child maps fails with OBJECT_IN_USE",
        create_vp(first, 1, PAGES.frame(SHARED), spare) == Status::OBJECT_IN_USE,
    );
    h.check(
        "another VP's run page fails with OBJECT_IN_USE",
        create_vp(first, 1, PAGES.frame(RUN_CONTROL), spare) == Status::OBJECT_IN_USE,
    );
    h.check(
        "one page as both of a run page's pages fails with INVALID_PARAMETER",
        create_vp(first, 1, spare, spare) == Status::INVALID_PARAMETER,
    );
    for (what, page) in [("control", RUN_CONTROL), ("registers", RUN_REGISTERS)] {
        h.check(
            format_args!("a VP's run page ({what}) can't be mapped into a child: OBJECT_IN_USE"),
            map(second, FRESH_PAGE, &[PAGES.frame(page)]) == (Status::OBJECT_IN_USE, 0),
        );
        // SAFETY: hv refuses the deposit, so the page stays the VP's run page.
        let deposit = unsafe { hypercall::deposit(0, &[PAGES.frame(page)]) };
        h.check(
            format_args!("a VP's run page ({what}) can't be deposited: OBJECT_IN_USE"),
            deposit == (Status::OBJECT_IN_USE, 0),
        );
    }
}

/// A page that one child maps stays out of the other, and a map that names one page twice maps it
/// once. `first` maps [`SHARED`] at [`SHARED_PAGE`]; the check maps [`TWICE`] into `second` at
/// [`TWICE_PAGE`].
fn pages(h: &mut Harness, first: u64, second: u64) {
    h.check(
        "a page that the first child maps can't be mapped into the second: OBJECT_IN_USE",
        map(second, SHARED_PAGE, &[PAGES.frame(SHARED)]) == (Status::OBJECT_IN_USE, 0),
    );
    h.check(
        "the second child doesn't see the first child's page, which the first child maps",
        query(second, SHARED_PAGE) == Ok(0) && query(first, SHARED_PAGE) == Ok(mapping(SHARED)),
    );
    let twice = [PAGES.frame(TWICE); 2];
    h.check(
        "a map that names one page in two reps fails at the second with OBJECT_IN_USE",
        map(second, TWICE_PAGE, &twice) == (Status::OBJECT_IN_USE, 1),
    );
    h.check(
        "the map keeps its first rep, and maps the page once",
        query(second, TWICE_PAGE) == Ok(mapping(TWICE)) && query(second, TWICE_PAGE + 1) == Ok(0),
    );
}

/// After the refusals, a new child still gets a VP and a mapping, which the case then takes down.
/// The VP takes the run page that the deleted VP gave back.
fn fresh(h: &mut Harness) {
    let Ok(child) = hypercall::create(0) else {
        h.check("CreatePartition creates a new child", false);
        return;
    };
    let built = create_vp(
        child,
        0,
        PAGES.frame(RUN_CONTROL),
        PAGES.frame(RUN_REGISTERS),
    ) == Status::SUCCESS
        && map(child, FRESH_PAGE, &[PAGES.frame(FRESH)]) == (Status::SUCCESS, 1)
        && fast(CallCode::FINALIZE_PARTITION, child, 0) == Status::SUCCESS;
    h.check(
        "a new child gets a VP, with the deleted VP's run page, a mapping, and its finalization",
        built,
    );
    let gone = unmap(child, FRESH_PAGE) == Status::SUCCESS
        && fast(CallCode::DELETE_VP, child, 0) == Status::SUCCESS
        && fast(CallCode::DELETE_PARTITION, child, 0) == Status::SUCCESS;
    h.check("the new child goes, as it came", gone);
}

/// CreateVp of VP `vp` of `partition`, with the run page of frames `control` and `registers`.
fn create_vp(partition: u64, vp: u64, control: u64, registers: u64) -> Status {
    // SAFETY: CreateVp makes the run page's frames the VP's, and the payload never touches them.
    status(unsafe {
        hypercall::paged(
            Control::simple(CallCode::CREATE_VP),
            [partition, vp, control, registers],
        )
    })
}

/// GetVpRegisters of one register of VP `vp` of `partition`.
fn get_register(partition: u64, vp: u64) -> Status {
    let input = [partition, vp | 1 << 32, u64::from(RegisterName::RIP.0)];
    // SAFETY: GetVpRegisters writes only the output page.
    status(unsafe { hypercall::paged(Control::simple(CallCode::GET_VP_REGISTERS), input) })
}

/// SetVpRegisters of one register of VP `vp` of `partition`.
fn set_register(partition: u64, vp: u64) -> Status {
    let input = [
        partition,
        vp | 1 << 32,
        u64::from(RegisterName::RIP.0),
        0,
        0xfff0,
        0,
    ];
    // SAFETY: SetVpRegisters writes none of the root's memory but a VP's run page.
    status(unsafe { hypercall::paged(Control::simple(CallCode::SET_VP_REGISTERS), input) })
}

/// MapGpaPages of `frames` from guest page `first` of `partition`, readable and writable.
fn map(partition: u64, first: u64, frames: &[u64]) -> (Status, u16) {
    let Some(control) = u16::try_from(frames.len())
        .ok()
        .and_then(|count| Control::rep(CallCode::MAP_GPA_PAGES, count))
    else {
        return (hypercall::RAISED, 0);
    };
    let input = [partition, first, RW]
        .into_iter()
        .chain(frames.iter().copied());
    // SAFETY: a map names PAGES' pages, which the payload never touches, or pages that hv refuses.
    hypercall::outcome(unsafe { hypercall::paged(control, input) })
}

/// UnmapGpaPages of guest page `page` of `partition`.
fn unmap(partition: u64, page: u64) -> Status {
    let Some(control) = Control::rep(CallCode::UNMAP_GPA_PAGES, 1) else {
        return hypercall::RAISED;
    };
    // SAFETY: UnmapGpaPages names none of the root's pages.
    status(unsafe { hypercall::paged(control, [partition, page, 0]) })
}

/// QueryGpaPages of guest page `page` of `partition`: its mapping, or the status.
fn query(partition: u64, page: u64) -> Result<u64, Status> {
    let Some(control) = Control::rep(CallCode::QUERY_GPA_PAGES, 1) else {
        return Err(hypercall::RAISED);
    };
    // SAFETY: QueryGpaPages writes only the output page.
    match status(unsafe { hypercall::paged(control, [partition, page, 0]) }) {
        Status::SUCCESS => Ok(hypercall::output(0)),
        status => Err(status),
    }
}

/// What QueryGpaPages shows for page `i` of [`PAGES`], mapped readable and writable.
fn mapping(i: usize) -> u64 {
    PAGES.frame(i) << 12 | RW
}

/// The fast call `code` with `rdx` and `r8`.
fn fast(code: CallCode, rdx: u64, r8: u64) -> Status {
    // SAFETY: the case's fast calls name partitions and VPs, none of the root's memory.
    status(unsafe { hypercall::call(Control::fast(code), rdx, r8) })
}

/// A call's status, or [`hypercall::RAISED`].
fn status(regs: Result<Regs, Exception>) -> Status {
    hypercall::outcome(regs).0
}

/// Withdraws hv's pool until it's empty: the status that ended it, NO_RESOURCES unless a call
/// failed otherwise, how many pages came back, and whether they're exactly [`POOL`]'s pages, each
/// once, the last call's included.
fn withdraw_all() -> (Status, usize, bool) {
    let mut back = [false; POOL_PAGES];
    let mut exact = true;
    let mut withdrawn = 0;
    // The pool holds the case's pages, in calls of up to 512.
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
