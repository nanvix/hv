// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The C helpers (`hvdrv_helpers.c`): kernel functions that are macros or inlines in C.

use kernel::{bindings, prelude::*};

// `struct page` holds an empty `struct lockdep_map` without lockdep, as `kernel::bindings` allows.
#[allow(improper_ctypes)]
unsafe extern "C" {
    /// `page_to_pfn`.
    pub(crate) fn hvdrv_page_to_pfn(page: *mut bindings::page) -> c_ulong;
    /// `fatal_signal_pending(current)`.
    pub(crate) fn hvdrv_fatal_signal_pending() -> bool;
}
