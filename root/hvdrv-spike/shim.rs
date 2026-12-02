// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The C shim (`hv_spike_shim.c`), and word accesses to pages that user space shares.

use kernel::{bindings, prelude::*};

// `struct page` holds an empty `struct lockdep_map` without lockdep, as `kernel::bindings` allows.
#[allow(improper_ctypes)]
unsafe extern "C" {
    /// `page_to_pfn`.
    pub(crate) fn hv_spike_page_to_pfn(page: *mut bindings::page) -> c_ulong;
    /// `folio_order(page_folio(page))`.
    pub(crate) fn hv_spike_folio_order(page: *mut bindings::page) -> c_uint;
    /// `preempt_disable`.
    pub(crate) fn hv_spike_preempt_disable();
    /// `preempt_enable`.
    pub(crate) fn hv_spike_preempt_enable();
    /// `local_irq_save`: disables interrupts, and returns the flags to restore.
    pub(crate) fn hv_spike_irq_save() -> c_ulong;
    /// `local_irq_restore`.
    pub(crate) fn hv_spike_irq_restore(flags: c_ulong);
}

/// Reads the word at `offset` in `page`. User space may write it at any time, so this is one
/// volatile access, like C's `READ_ONCE`.
///
/// # Safety
///
/// `page` must stay valid during the call, and `offset` must be a multiple of 8 below the page
/// size.
pub(crate) unsafe fn read_word(page: *mut bindings::page, offset: usize) -> u64 {
    // SAFETY: The caller guarantees that `page` is valid.
    let base = unsafe { bindings::kmap_local_page(page) };
    // SAFETY: The caller guarantees that the word is aligned and within the page that `base` maps.
    let value = unsafe { base.cast::<u8>().add(offset).cast::<u64>().read_volatile() };
    // SAFETY: `base` is the last local mapping that this task made.
    unsafe { bindings::kunmap_local(base) };
    value
}

/// Writes the word at `offset` in `page`, with one volatile access, like C's `WRITE_ONCE`.
///
/// # Safety
///
/// As for [`read_word`].
pub(crate) unsafe fn write_word(page: *mut bindings::page, offset: usize, value: u64) {
    // SAFETY: The caller guarantees that `page` is valid.
    let base = unsafe { bindings::kmap_local_page(page) };
    // SAFETY: The caller guarantees that the word is aligned and within the page that `base` maps.
    unsafe {
        base.cast::<u8>()
            .add(offset)
            .cast::<u64>()
            .write_volatile(value)
    };
    // SAFETY: `base` is the last local mapping that this task made.
    unsafe { bindings::kunmap_local(base) };
}
