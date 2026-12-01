//! Probe-wide state: a page pool carved out of UEFI memory up front (so every CPU can allocate
//! without firmware calls) and a `Sync` cell for data shared across CPUs.

use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicU64, Ordering};

use uefi::boot::{self, AllocateType, MemoryType};

pub const PAGE: u64 = 4096;

pub struct Global<T>(UnsafeCell<T>);

// SAFETY: each Global is written by one CPU per probe phase and read by others only after the
// writer hands over (MP Services calls or atomics order the accesses).
unsafe impl<T> Sync for Global<T> {}

impl<T> Global<T> {
    pub const fn new(value: T) -> Self {
        Self(UnsafeCell::new(value))
    }

    pub fn get(&self) -> *mut T {
        self.0.get()
    }
}

static NEXT: AtomicU64 = AtomicU64::new(0);
static END: AtomicU64 = AtomicU64::new(0);

/// Reserves `pages` pages below 4 GiB (inside the probe's identity EPT and the edu DMA range).
pub fn init(pages: usize) {
    let base = boot::allocate_pages(
        AllocateType::MaxAddress(0xffff_ffff),
        MemoryType::LOADER_DATA,
        pages,
    )
    .expect("page pool allocation failed")
    .as_ptr() as u64;
    NEXT.store(base, Ordering::Relaxed);
    END.store(base + pages as u64 * PAGE, Ordering::Relaxed);
}

/// Returns `n` zeroed, physically contiguous pages (UEFI identity-maps memory, so VA = PA).
pub fn alloc(n: u64) -> u64 {
    let p = NEXT.fetch_add(n * PAGE, Ordering::Relaxed);
    assert!(
        p + n * PAGE <= END.load(Ordering::Relaxed),
        "page pool exhausted"
    );
    // SAFETY: the range lies inside the pool, which only this allocator hands out.
    unsafe { core::ptr::write_bytes(p as *mut u8, 0, (n * PAGE) as usize) };
    p
}

/// Returns one zeroed page below 1 MiB (real-mode and SIPI code must live there).
pub fn alloc_low() -> u64 {
    let p = boot::allocate_pages(
        AllocateType::MaxAddress(0x9_ffff),
        MemoryType::LOADER_DATA,
        1,
    )
    .expect("low page allocation failed")
    .as_ptr() as u64;
    // SAFETY: the page was just allocated for the probe.
    unsafe { core::ptr::write_bytes(p as *mut u8, 0, PAGE as usize) };
    p
}

pub fn fill(page: u64, byte: u8) {
    // SAFETY: callers pass pages obtained from this module.
    unsafe { core::ptr::write_bytes(page as *mut u8, byte, PAGE as usize) };
}
