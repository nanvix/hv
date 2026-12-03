// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The memory calls (docs/abi.md, `hypercall-core`). DepositMemory moves the root's pages to hv's
//! pool, out of the root's reach, and WithdrawMemory returns them. MapGpaPages, QueryGpaPages,
//! ProtectGpaPages, and UnmapGpaPages work on a child's guest pages, 4 KiB or 2 MiB at a time. A
//! page that a child maps stays the root's too, but can't be deposited or mapped again, and hv
//! refuses frames that aren't the root's RAM. A map takes the tables that it needs from hv's pool,
//! so it fails with INSUFFICIENT_MEMORY until the root deposits them. A rep call that the root
//! executes again from a rep start index, as after hv returns early, does what one execution does,
//! and a failing rep keeps the reps before it.

use hv_abi::hypercall::{CallCode, Control, Status};
use hv_abi::memory::{Access, GpaPagesHeader, LARGE_PAGE_PAGES, MAP_GPA_MAX_REPS};
use hv_abi::partition::PartitionId;

use crate::harness::Harness;
use crate::hypercall::{self, Frames};

/// The pages of a large page.
const LARGE: usize = LARGE_PAGE_PAGES as usize;
/// The pages that the case may deposit.
const DEPOSITS: usize = 64;

/// The case's pages: twice a large page's, so that a 2 MiB-aligned run of 512 lies among them
/// wherever the loader put the image, then the pages to deposit.
static PAGES: Frames<{ 2 * LARGE + DEPOSITS }> = Frames::new();

/// The guest pages where the case maps 4 KiB pages, and its large page.
const SMALL_GPA: u64 = 0;
const LARGE_GPA: u64 = 2 * LARGE_PAGE_PAGES;
/// The first guest page beyond a child's 48-bit guest-physical addresses.
const BEYOND: u64 = 1 << 36;
/// A frame above the root's RAM, past hv's frame table, which ends at 4 GiB or the end of RAM.
const ABOVE: u64 = 1 << 30;
/// A partition ID above the most partitions that hv can hold, 16,384.
const NOBODY: u64 = 0xffff_ffff;
const ROOT: u64 = PartitionId::ROOT.0;
const R: u64 = Access::READ.0;
const W: u64 = Access::WRITE.0;
const RW: u64 = R | W;
const RWX: u64 = RW | Access::EXECUTE.0;
const LARGE_FLAG: u64 = GpaPagesHeader::LARGE_PAGE;
/// The most reps of UnmapGpaPages, and of a query of a large page.
const MAX_REPS: u16 = Control::MAX_REPS;
const LARGE_REPS: u16 = LARGE_PAGE_PAGES as u16;

pub fn run(h: &mut Harness) {
    if !hypercall::ready(h, "the memory calls") {
        return;
    }
    h.check(
        "WithdrawMemory empties hv's pool",
        hypercall::drain() == Status::NO_RESOURCES,
    );
    let mut case = Case::new();
    let deposited = case.deposit(1);
    let child = match hypercall::create(0) {
        Ok(child) if deposited == (Status::SUCCESS, 1) => child,
        created => {
            h.check(
                format_args!("a child from a deposited page ({deposited:?}, {created:?})"),
                false,
            );
            hypercall::drain();
            return;
        }
    };
    case.tables(h, child);
    case.deposits(h);
    case.mappings(h, child);
    case.large_page(h, child);
    case.continuation(h, child);
    case.teardown(h, child);
}

/// Where the case's frames are, and how many of the pages to deposit it has deposited.
struct Case {
    /// The first frame of `PAGES`.
    base: u64,
    /// The first frame of the 2 MiB-aligned run.
    large: u64,
    deposited: usize,
}

impl Case {
    fn new() -> Self {
        let base = PAGES.frame(0);
        Self {
            base,
            large: base.next_multiple_of(LARGE_PAGE_PAGES),
            deposited: 0,
        }
    }

    /// The frame of 4 KiB page `i`, below 512, outside the large run.
    fn small(&self, i: u64) -> u64 {
        let frame = self.base + i;
        if frame < self.large {
            frame
        } else {
            frame + LARGE_PAGE_PAGES
        }
    }

    /// The frame of page `i` to deposit, below `DEPOSITS`.
    fn page(&self, i: usize) -> u64 {
        self.base + 2 * LARGE_PAGE_PAGES + i as u64
    }

    /// Deposits the next `count` pages to deposit.
    fn deposit(&mut self, count: usize) -> (Status, u16) {
        let pages: [u64; DEPOSITS] = core::array::from_fn(|i| self.page(i));
        let Some(frames) = pages.get(self.deposited..self.deposited + count) else {
            return (hypercall::RAISED, 0);
        };
        // SAFETY: the pages are `PAGES`', which the payload never touches.
        let result = unsafe { hypercall::deposit(0, frames) };
        self.deposited += usize::from(result.1);
        result
    }

    /// The child's first map needs tables besides its EPT root, which the pool doesn't have: it
    /// fails with INSUFFICIENT_MEMORY until the root deposits them, as hvdrv does, a page at a
    /// time here. Leaves guest page `SMALL_GPA` mapped to small page 0.
    fn tables(&mut self, h: &mut Harness, child: u64) {
        let frame = self.small(0);
        let mut result = map(child, SMALL_GPA, RW, (0, 1), |_| frame);
        h.check(
            "a map fails with INSUFFICIENT_MEMORY while hv's pool has no page for its tables",
            result == (Status::INSUFFICIENT_MEMORY, 0),
        );
        let mut pages = 0;
        while result.0 == Status::INSUFFICIENT_MEMORY && pages < 4 {
            if self.deposit(1) != (Status::SUCCESS, 1) {
                break;
            }
            pages += 1;
            result = map(child, SMALL_GPA, RW, (0, 1), |_| frame);
        }
        h.check(
            "the map succeeds once the root deposits the pages for its tables, at most 3",
            result == (Status::SUCCESS, 1) && (1..=3).contains(&pages),
        );
    }

    /// Deposits, and the root's view of its pages.
    fn deposits(&mut self, h: &mut Harness) {
        h.check(
            "DepositMemory moves 40 pages to hv's pool in one call",
            self.deposit(40) == (Status::SUCCESS, 40),
        );
        h.check(
            "the root no longer reaches a deposited page, as QueryGpaPages shows",
            queried(ROOT, self.page(0), 1, |_| 0),
        );
        let own = self.small(1);
        h.check(
            "QueryGpaPages shows the root's own page as itself, with every right",
            queried(ROOT, own, 1, |_| mapping(own, RWX)),
        );
        let frames = [self.page(self.deposited), self.page(0)];
        // SAFETY: the pages are `PAGES`', which the payload never touches.
        let refused = unsafe { hypercall::deposit(0, &frames) };
        self.deposited += usize::from(refused.1);
        h.check(
            "a deposit of a page in hv's pool fails with ACCESS_DENIED, after the reps before it",
            refused == (Status::ACCESS_DENIED, 1),
        );
        // SAFETY: hv refuses the frame, which isn't RAM.
        let above = unsafe { hypercall::deposit(0, &[ABOVE]) };
        h.check(
            "a deposit of a frame above RAM fails with ACCESS_DENIED",
            above == (Status::ACCESS_DENIED, 0),
        );
        // SAFETY: hv refuses the call before its reps.
        let flagged = unsafe { hypercall::deposit(1, &[ABOVE]) };
        h.check(
            "a deposit with a flag set fails with INVALID_PARAMETER",
            flagged == (Status::INVALID_PARAMETER, 0),
        );
    }

    /// 4 KiB mappings, with guest page `SMALL_GPA` mapped to small page 0.
    fn mappings(&self, h: &mut Harness, child: u64) {
        let (mapped, other, next) = (self.small(0), self.small(1), SMALL_GPA + 1);
        h.check(
            "QueryGpaPages shows a child's mapping, and 0 for a page that it doesn't map",
            queried(child, SMALL_GPA, 2, |i| {
                [mapping(mapped, RW), 0][i as usize]
            }),
        );
        let refusals = [
            (child, SMALL_GPA, RW, other, Status::OBJECT_IN_USE),
            (child, next, RW, mapped, Status::OBJECT_IN_USE),
            (child, next, RW, self.page(0), Status::ACCESS_DENIED),
            (child, next, RW, ABOVE, Status::ACCESS_DENIED),
            (child, next, W, other, Status::INVALID_PARAMETER),
            (child, BEYOND, RW, other, Status::INVALID_PARAMETER),
            (ROOT, next, RW, other, Status::INVALID_PARTITION_ID),
            (NOBODY, next, RW, other, Status::INVALID_PARTITION_ID),
        ];
        let checks = [
            "mapping a mapped guest page again fails with OBJECT_IN_USE",
            "mapping a page that a child maps fails with OBJECT_IN_USE",
            "mapping a page in hv's pool fails with ACCESS_DENIED",
            "mapping a frame above RAM fails with ACCESS_DENIED",
            "rights without read fail with INVALID_PARAMETER",
            "a guest page beyond the child's 48 bits fails with INVALID_PARAMETER",
            "a map into the root fails with INVALID_PARTITION_ID",
            "a map into a partition that doesn't exist fails with INVALID_PARTITION_ID",
        ];
        for (what, (partition, gpa, flags, frame, status)) in checks.into_iter().zip(refusals) {
            h.check(
                what,
                map(partition, gpa, flags, (0, 1), |_| frame) == (status, 0),
            );
        }
        // SAFETY: hv refuses the page, which a child maps.
        let shared = unsafe { hypercall::deposit(0, &[mapped]) };
        h.check(
            "a deposit of a page that a child maps fails with OBJECT_IN_USE",
            shared == (Status::OBJECT_IN_USE, 0),
        );
        h.check(
            "the root keeps its access to a page that a child maps",
            queried(ROOT, mapped, 1, |_| mapping(mapped, RWX)),
        );
        h.check(
            "ProtectGpaPages sets a page's rights",
            protect(child, SMALL_GPA, R, 1) == (Status::SUCCESS, 1)
                && queried(child, SMALL_GPA, 1, |_| mapping(mapped, R)),
        );
        h.check(
            "protecting an unmapped page fails with INVALID_PARAMETER",
            protect(child, next, R, 1) == (Status::INVALID_PARAMETER, 0),
        );
        h.check(
            "DeletePartition fails with OBJECT_IN_USE while the child maps a page",
            delete(child) == Status::OBJECT_IN_USE,
        );
        h.check(
            "UnmapGpaPages unmaps the page, which the root keeps",
            unmap(child, SMALL_GPA, 0, (0, 1)).0 == (Status::SUCCESS, 1)
                && queried(child, SMALL_GPA, 1, |_| 0)
                && queried(ROOT, mapped, 1, |_| mapping(mapped, RWX)),
        );
        h.check(
            "UnmapGpaPages skips a page that isn't mapped",
            unmap(child, SMALL_GPA, 0, (0, 1)).0 == (Status::SUCCESS, 1),
        );
    }

    /// A large page at guest page `LARGE_GPA`, mapped to the large run.
    fn large_page(&self, h: &mut Harness, child: u64) {
        let (run, other, inside) = (self.large, self.small(2), LARGE_GPA + 100);
        let large = |gpa: u64, flags: u64, frame: u64| {
            map(child, gpa, flags | LARGE_FLAG, (0, 1), |_| frame)
        };
        let shared = map(child, SMALL_GPA + 5, RW, (0, 1), |_| run + 7) == (Status::SUCCESS, 1);
        h.check(
            "a large page with a page that a child maps fails with OBJECT_IN_USE",
            shared && large(LARGE_GPA, RWX, run) == (Status::OBJECT_IN_USE, 0),
        );
        unmap(child, SMALL_GPA + 5, 0, (0, 1));
        h.check(
            "a large page at a guest page or frame that isn't a multiple of 512 fails with INVALID_PARAMETER",
            large(LARGE_GPA + 1, RWX, run) == (Status::INVALID_PARAMETER, 0)
                && large(LARGE_GPA, RWX, run + 1) == (Status::INVALID_PARAMETER, 0),
        );
        h.check(
            "MapGpaPages maps a 2 MiB large page, which QueryGpaPages shows page by page",
            large(LARGE_GPA, RWX, run) == (Status::SUCCESS, 1)
                && queried(child, LARGE_GPA, LARGE_REPS, |i| mapping(run + i, RWX)),
        );
        h.check(
            "a 4 KiB map inside a large mapping fails with OBJECT_IN_USE",
            map(child, inside, RW, (0, 1), |_| other) == (Status::OBJECT_IN_USE, 0),
        );
        h.check(
            "a 4 KiB unmap or protect inside a large mapping fails with INVALID_PARAMETER",
            unmap(child, inside, 0, (0, 1)).0 == (Status::INVALID_PARAMETER, 0)
                && protect(child, inside, R, 1) == (Status::INVALID_PARAMETER, 0),
        );
        h.check(
            "ProtectGpaPages sets a large page's rights whole",
            protect(child, LARGE_GPA, R | LARGE_FLAG, 1) == (Status::SUCCESS, 1)
                && queried(child, LARGE_GPA, LARGE_REPS, |i| mapping(run + i, R)),
        );
        h.check(
            "a large unmap at a guest page that isn't a multiple of 512 fails with INVALID_PARAMETER",
            unmap(child, LARGE_GPA + 1, LARGE_FLAG, (0, 1)).0 == (Status::INVALID_PARAMETER, 0),
        );
        h.check(
            "UnmapGpaPages unmaps the large page whole",
            unmap(child, LARGE_GPA, LARGE_FLAG, (0, 1)).0 == (Status::SUCCESS, 1)
                && queried(child, LARGE_GPA, LARGE_REPS, |_| 0),
        );
        let pages = [(LARGE_GPA + 3, run + 3), (inside, other)];
        let mapped = pages
            .iter()
            .all(|&(gpa, frame)| map(child, gpa, RW, (0, 1), |_| frame) == (Status::SUCCESS, 1));
        h.check(
            "a large unmap clears the 4 KiB pages in its 2 MiB",
            mapped
                && unmap(child, LARGE_GPA, LARGE_FLAG, (0, 1)).0 == (Status::SUCCESS, 1)
                && queried(child, LARGE_GPA, LARGE_REPS, |_| 0),
        );
    }

    /// Rep calls from a rep start index do what one call does, and a failing rep keeps the reps
    /// before it.
    fn continuation(&self, h: &mut Harness, child: u64) {
        let count = MAP_GPA_MAX_REPS;
        let frame = |i: u64| self.small(i);
        let all = |i: u64| {
            if i < u64::from(count) {
                mapping(self.small(i), RW)
            } else {
                0
            }
        };
        h.check(
            "MapGpaPages maps 509 pages in one call",
            map(child, SMALL_GPA, RW, (0, count), frame) == (Status::SUCCESS, count)
                && queried(child, SMALL_GPA, 512, all),
        );
        let (result, start) = unmap(child, SMALL_GPA, 0, (0, MAX_REPS));
        h.check(
            "UnmapGpaPages unmaps 4095 guest pages, holes included, in one call",
            result == (Status::SUCCESS, MAX_REPS) && queried(child, SMALL_GPA, 512, |_| 0),
        );
        let continued = "hv continues a long unmap from its rep start index";
        if start == 0 {
            h.skip(continued, "it completed the call at once");
        } else {
            h.check(continued, true);
        }
        let first = map(child, SMALL_GPA, RW, (0, 200), frame) == (Status::SUCCESS, 200)
            && queried(child, SMALL_GPA, 512, |i| if i < 200 { all(i) } else { 0 });
        h.check(
            "a map from rep start index 200 maps what one call maps",
            first
                && map(child, SMALL_GPA, RW, (200, count), frame) == (Status::SUCCESS, count)
                && queried(child, SMALL_GPA, 512, all),
        );
        let first = unmap(child, SMALL_GPA, 0, (0, 300)).0 == (Status::SUCCESS, 300)
            && queried(child, SMALL_GPA, 512, |i| if i < 300 { 0 } else { all(i) });
        // A page below rep 300, which the unmap from there must leave mapped.
        let sentinel = map(child, SMALL_GPA, RW, (0, 1), frame) == (Status::SUCCESS, 1);
        h.check(
            "an unmap from rep start index 300 unmaps what one call unmaps, and nothing before it",
            first
                && sentinel
                && unmap(child, SMALL_GPA, 0, (300, MAX_REPS)).0 == (Status::SUCCESS, MAX_REPS)
                && queried(child, SMALL_GPA, 512, |i| if i == 0 { all(0) } else { 0 }),
        );
        unmap(child, SMALL_GPA, 0, (0, 1));
        let frames = [self.small(0), self.small(1), self.page(0)];
        h.check(
            "a map whose third rep fails keeps the first two",
            map(child, SMALL_GPA, RW, (0, 3), |i| frames[i as usize]) == (Status::ACCESS_DENIED, 2)
                && queried(child, SMALL_GPA, 3, |i| if i < 2 { all(i) } else { 0 }),
        );
        unmap(child, SMALL_GPA, 0, (0, 2));
    }

    /// Deletes the child, and withdraws every page: exactly the deposited ones come back.
    fn teardown(&self, h: &mut Harness, child: u64) {
        h.check(
            "DeletePartition deletes the child once it maps nothing",
            delete(child) == Status::SUCCESS,
        );
        let mut back = [false; DEPOSITS];
        let mut exact = true;
        let mut status = Status::SUCCESS;
        while status == Status::SUCCESS {
            let reps;
            (status, reps) = hypercall::withdraw(DEPOSITS as u16);
            for i in 0..usize::from(reps) {
                let frame = hypercall::output(i);
                match (0..DEPOSITS).find(|&k| self.page(k) == frame) {
                    Some(k) if !back[k] => back[k] = true,
                    _ => exact = false,
                }
            }
        }
        h.check(
            "WithdrawMemory returns exactly the deposited pages, then fails with NO_RESOURCES",
            status == Status::NO_RESOURCES
                && exact
                && back
                    .iter()
                    .enumerate()
                    .all(|(k, &back)| back == (k < self.deposited)),
        );
        let page = self.page(0);
        h.check(
            "the root reaches a withdrawn page again",
            queried(ROOT, page, 1, |_| mapping(page, RWX)),
        );
    }
}

/// A query's output for `frame` mapped with rights `flags`.
fn mapping(frame: u64, flags: u64) -> u64 {
    frame << 12 | flags
}

/// The memory call `code` on guest pages, of reps `(start, count)`: the reps from rep `start` up
/// to the rep count, with the header of `partition`, `first`, and `flags`, then `elements`.
/// Returns the status and the reps completed, and the rep start index that RCX holds after it.
fn gpa_call(
    code: CallCode,
    (start, count): (u16, u16),
    header: [u64; 3],
    elements: impl Iterator<Item = u64>,
) -> ((Status, u16), u16) {
    let Some(control) = Control::rep(code, count).and_then(|control| control.with_rep_start(start))
    else {
        return ((hypercall::RAISED, 0), 0);
    };
    // SAFETY: a map names `PAGES`' pages, which the payload never touches, or frames that hv
    // refuses; the other calls name none of the root's pages.
    let regs = unsafe { hypercall::paged(control, header.into_iter().chain(elements)) };
    let start = regs.map_or(0, |regs| regs.control.rep_start());
    (hypercall::outcome(regs), start)
}

/// MapGpaPages from guest page `first` of `partition` with `flags`, of reps `(start, count)`, rep
/// `i` mapping `frame(i)`.
fn map(
    partition: u64,
    first: u64,
    flags: u64,
    reps: (u16, u16),
    frame: impl Fn(u64) -> u64,
) -> (Status, u16) {
    let frames = (0..u64::from(reps.1)).map(frame);
    gpa_call(
        CallCode::MAP_GPA_PAGES,
        reps,
        [partition, first, flags],
        frames,
    )
    .0
}

/// UnmapGpaPages from guest page `first` of `partition` with `flags`, of reps `(start, count)`.
fn unmap(partition: u64, first: u64, flags: u64, reps: (u16, u16)) -> ((Status, u16), u16) {
    gpa_call(
        CallCode::UNMAP_GPA_PAGES,
        reps,
        [partition, first, flags],
        [].into_iter(),
    )
}

/// ProtectGpaPages of `count` guest pages from `first` of `partition` with `flags`.
fn protect(partition: u64, first: u64, flags: u64, count: u16) -> (Status, u16) {
    let header = [partition, first, flags];
    gpa_call(
        CallCode::PROTECT_GPA_PAGES,
        (0, count),
        header,
        [].into_iter(),
    )
    .0
}

/// Whether QueryGpaPages of `count` guest pages from `first` of `partition` succeeds, with
/// `expected(i)` for page `first + i`.
fn queried(partition: u64, first: u64, count: u16, expected: impl Fn(u64) -> u64) -> bool {
    let header = [partition, first, 0];
    gpa_call(
        CallCode::QUERY_GPA_PAGES,
        (0, count),
        header,
        [].into_iter(),
    )
    .0 == (Status::SUCCESS, count)
        && (0..count).all(|i| hypercall::output(usize::from(i)) == expected(u64::from(i)))
}

/// DeletePartition of `partition`.
fn delete(partition: u64) -> Status {
    let control = Control::fast(CallCode::DELETE_PARTITION);
    // SAFETY: DeletePartition touches none of the root's memory.
    hypercall::outcome(unsafe { hypercall::call(control, partition, 0) }).0
}
