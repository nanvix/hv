// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! WithdrawMemory returns only zeroed pages (docs/abi.md): hv zeroes every page that returns to
//! its pool before it uses the page again or the root withdraws it, whether the page held a
//! child's tables or hv never used it. The case fills pages with a pattern, deposits them into an
//! empty pool, has a child take some of them for its tables and give them back, then withdraws
//! every page and reads it.

use core::cell::UnsafeCell;

use hv_abi::hypercall::{CallCode, Control, Status};
use hv_abi::memory::Access;

use crate::harness::Harness;
use crate::hypercall::{self, Frames, WORDS};

/// The pages that the case deposits: enough for a child's EPT root and the 3 tables below it that
/// a 4 KiB mapping needs, and as many again that hv never uses.
const COUNT: usize = 8;
/// What the case fills the pages with before it deposits them.
const PATTERN: u64 = 0xa5a5_a5a5_a5a5_a5a5;
const RW: u64 = Access::READ.0 | Access::WRITE.0;

#[repr(C, align(4096))]
struct Page([u64; WORDS]);

/// Pages that the case writes, gives to hv's pool, and reads once it has them back.
struct Pages(UnsafeCell<[Page; COUNT]>);

// SAFETY: only the BSP runs the case, and it touches the pages only while they're the root's.
unsafe impl Sync for Pages {}

static PAGES: Pages = Pages(UnsafeCell::new([const { Page([0; WORDS]) }; COUNT]));
/// The page that the child maps, which stays the root's.
static MAPPED: Frames<1> = Frames::new();

impl Pages {
    /// Word `i` of page `page`.
    fn word(&self, page: usize, i: usize) -> *mut u64 {
        assert!(page < COUNT && i < WORDS);
        self.0.get().cast::<u64>().wrapping_add(page * WORDS + i)
    }

    /// The frame number of page `page`.
    fn frame(&self, page: usize) -> u64 {
        hypercall::physical(self.word(page, 0)) >> 12
    }

    /// Writes `PATTERN` over every page.
    fn fill(&self) {
        for page in 0..COUNT {
            for i in 0..WORDS {
                // SAFETY: the page is the root's until the case deposits it.
                unsafe { self.word(page, i).write_volatile(PATTERN) };
            }
        }
    }

    /// Whether page `page`, which the case withdrew, holds only zeros.
    fn zeroed(&self, page: usize) -> bool {
        // SAFETY: the root has the page back.
        (0..WORDS).all(|i| unsafe { self.word(page, i).read_volatile() } == 0)
    }
}

pub fn run(h: &mut Harness) {
    if !hypercall::ready(h, "zeroed withdrawals") {
        return;
    }
    h.check(
        "WithdrawMemory empties hv's pool",
        hypercall::drain() == Status::NO_RESOURCES,
    );
    PAGES.fill();
    let frames: [u64; COUNT] = core::array::from_fn(|page| PAGES.frame(page));
    // SAFETY: the case leaves the pages alone until it withdraws them.
    let deposited = unsafe { hypercall::deposit(0, &frames) };
    h.check(
        "DepositMemory takes the filled pages",
        deposited == (Status::SUCCESS, COUNT as u16),
    );
    h.check(
        "a child takes pool pages for its tables and gives them back",
        hypercall::create(0).is_ok_and(|child| {
            let mapped = map(child, MAPPED.frame(0)) == (Status::SUCCESS, 1);
            let unmapped = unmap(child) == (Status::SUCCESS, 1);
            delete(child) == Status::SUCCESS && mapped && unmapped
        }),
    );
    let mut back = [false; COUNT];
    let mut exact = true;
    let mut status = Status::SUCCESS;
    while status == Status::SUCCESS {
        let reps;
        (status, reps) = hypercall::withdraw(COUNT as u16);
        for i in 0..usize::from(reps) {
            match frames
                .iter()
                .position(|&frame| frame == hypercall::output(i))
            {
                Some(page) if !back[page] => back[page] = true,
                _ => exact = false,
            }
        }
    }
    h.check(
        "WithdrawMemory returns every deposited page, then fails with NO_RESOURCES",
        status == Status::NO_RESOURCES && exact && back.iter().all(|&back| back),
    );
    // A page that didn't come back is hv's still: reading it would fault.
    h.check(
        "every withdrawn page reads back as zeros",
        (0..COUNT).all(|page| back[page] && PAGES.zeroed(page)),
    );
}

/// MapGpaPages of guest page 0 of `child` to `frame`, readable and writable.
fn map(child: u64, frame: u64) -> (Status, u16) {
    let Some(control) = Control::rep(CallCode::MAP_GPA_PAGES, 1) else {
        return (hypercall::RAISED, 0);
    };
    // SAFETY: the map names `MAPPED`'s page, which the payload never touches.
    hypercall::outcome(unsafe { hypercall::paged(control, [child, 0, RW, frame]) })
}

/// UnmapGpaPages of guest page 0 of `child`.
fn unmap(child: u64) -> (Status, u16) {
    let Some(control) = Control::rep(CallCode::UNMAP_GPA_PAGES, 1) else {
        return (hypercall::RAISED, 0);
    };
    // SAFETY: UnmapGpaPages names none of the root's pages.
    hypercall::outcome(unsafe { hypercall::paged(control, [child, 0, 0]) })
}

/// DeletePartition of `child`.
fn delete(child: u64) -> Status {
    let control = Control::fast(CallCode::DELETE_PARTITION);
    // SAFETY: DeletePartition touches none of the root's memory.
    hypercall::outcome(unsafe { hypercall::call(control, child, 0) }).0
}
