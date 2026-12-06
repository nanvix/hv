// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's boot memory: the heap, which hands out the boot pool that hvloader reserved for hv, and
//! the addresses through which hv reaches physical memory.
//!
//! The heap never frees: hv allocates its long-lived structures at boot, such as the frame table
//! and the IOMMU's units, and keeps them for good. A ticket lock lets every CPU allocate. hv's own
//! page tables keep the pool at its identity addresses, so the heap's blocks and the frames taken
//! from the pool are valid at their physical addresses for good.

use core::alloc::{GlobalAlloc, Layout};
use core::ptr;
use core::sync::atomic::{AtomicU64, Ordering};

use hv_abi::boot::PAGE_SIZE;
use hv_boot::bump::Bump;
use hv_boot::info::Frames;
use hv_paging::hv::DIRECT_BASE;
use hv_smp::lock::{TicketLock, Unconstrained};

/// The allocator over the boot pool; `None` until [`init`] hands it the pool.
static POOL: TicketLock<Option<Bump>, Unconstrained> = TicketLock::new(None);

/// The boot pool's frames that the heap hands out, the first one and the one past the last; both 0
/// until [`init`].
static SPAN: [AtomicU64; 2] = [AtomicU64::new(0), AtomicU64::new(0)];

/// The boot pool's last frame, which the heap keeps out of what it hands out, for the frame of all
/// ones ([`ones_frame`]); 0 until [`init`].
static ONES: AtomicU64 = AtomicU64::new(0);

/// What [`virt`] adds to a physical address: 0 while hv runs on the entry page tables, and the
/// direct map's base once it runs on its own ([`use_direct_map`]).
static OFFSET: AtomicU64 = AtomicU64::new(0);

/// hv's heap, over [`POOL`].
struct Heap;

#[global_allocator]
static HEAP: Heap = Heap;

/// Hands the boot pool, the frames `pool` that validation located, to the heap, but its last frame,
/// which it keeps for the frame of all ones ([`ones_frame`]).
pub fn init(pool: Frames) {
    let end = pool.end.saturating_sub(1).max(pool.start);
    SPAN[0].store(pool.start, Ordering::Relaxed);
    SPAN[1].store(end, Ordering::Relaxed);
    ONES.store(end, Ordering::Relaxed);
    let mut guard = POOL.lock();
    *guard.get_mut() = Some(Bump::new(pool.start * PAGE_SIZE, end * PAGE_SIZE));
    guard.unlock();
}

/// The frame of all ones, by number: the boot pool's last frame, which the heap and
/// [`alloc_frames`] never hand out, and which the boot pool's span ([`pool_span`]), where the root's
/// tables come from, leaves out. It stays hv's unless hv hides PCI functions (`frames::ones`).
pub fn ones_frame() -> u64 {
    ONES.load(Ordering::Relaxed)
}

/// The boot pool's frames that the heap hands out, `r.0` up to `r.1`: every frame that the heap and
/// [`alloc_frames`] hand out lies among them, and the frame of all ones doesn't ([`ones_frame`]).
pub fn pool_span() -> (u64, u64) {
    (
        SPAN[0].load(Ordering::Relaxed),
        SPAN[1].load(Ordering::Relaxed),
    )
}

/// Takes `pages` contiguous frames from the boot pool for good, and returns the first one's
/// physical address, or `None` if the pool can't spare them. The frames hold whatever hvloader
/// left there.
pub fn alloc_frames(pages: u64) -> Option<u64> {
    take(pages.checked_mul(PAGE_SIZE)?, PAGE_SIZE)
}

/// Takes `size` bytes at a multiple of `align`, which is nonzero, from the boot pool for good,
/// ending at or below the physical address `limit`, and returns their physical address, or `None`,
/// taking nothing, if the pool has no such block left. They hold whatever hvloader left there.
#[cfg_attr(
    feature = "test-root",
    allow(
        dead_code,
        reason = "only the hv-ctl device's frames come from below a limit, and test-root boots no \
                  root kernel to present it to"
    )
)]
pub fn take_below(size: u64, align: u64, limit: u64) -> Option<u64> {
    let mut guard = POOL.lock();
    let start = guard
        .get_mut()
        .as_mut()
        .and_then(|pool| pool.alloc_below(size, align, limit));
    guard.unlock();
    start
}

/// The bytes of the boot pool that hv hasn't taken yet, before any alignment.
pub fn available() -> u64 {
    let guard = POOL.lock();
    let left = guard.get().as_ref().map_or(0, Bump::left);
    guard.unlock();
    left
}

/// The address through which hv reaches the physical address `phys` of RAM: its identity address
/// on the entry page tables, whose identity map covers RAM, and its address in the direct map on
/// hv's own.
pub fn virt(phys: u64) -> *mut u8 {
    phys.wrapping_add(OFFSET.load(Ordering::Relaxed)) as *mut u8
}

/// Makes [`virt`] use hv's direct map: the CPU that calls it runs on hv's page tables.
pub fn use_direct_map() {
    OFFSET.store(DIRECT_BASE, Ordering::Relaxed);
}

/// Takes `size` bytes at a multiple of `align` from the boot pool, and returns their physical
/// address.
fn take(size: u64, align: u64) -> Option<u64> {
    let mut guard = POOL.lock();
    let start = guard
        .get_mut()
        .as_mut()
        .and_then(|pool| pool.alloc(size, align));
    guard.unlock();
    start
}

// SAFETY: `alloc` hands out each byte of the boot pool at most once, at a multiple of the
// requested alignment, and the pool is memory that only hv uses, mapped at its identity addresses
// on the entry page tables and on hv's own. Allocations live for good, so `dealloc` has nothing to
// do.
unsafe impl GlobalAlloc for Heap {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        take(layout.size() as u64, layout.align() as u64)
            .map_or(ptr::null_mut(), |start| start as *mut u8)
    }

    unsafe fn dealloc(&self, _block: *mut u8, _layout: Layout) {}
}
