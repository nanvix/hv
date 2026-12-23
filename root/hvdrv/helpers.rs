// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The C helpers (`hvdrv_helpers.c`): kernel functions that are macros or inlines in C. The
//! kernel's exported functions that its Rust bindings lack are declared here too.

use kernel::{bindings, prelude::*};

// `struct page` and `struct vm_area_struct` hold empty structs without lockdep (`struct
// lockdep_map`, `struct lock_class_key`), as `kernel::bindings` allows.
#[allow(improper_ctypes)]
unsafe extern "C" {
    /// `page_to_pfn`.
    pub(crate) fn hvdrv_page_to_pfn(page: *mut bindings::page) -> c_ulong;
    /// `page_address`.
    pub(crate) fn hvdrv_page_address(page: *mut bindings::page) -> *mut c_void;
    /// `vma_is_anonymous`.
    pub(crate) fn hvdrv_vma_is_anonymous(vma: *mut bindings::vm_area_struct) -> bool;
    /// `shmem_file` of the VMA's file.
    pub(crate) fn hvdrv_vma_is_shmem(vma: *mut bindings::vm_area_struct) -> bool;
    /// The VMA's `VM_SEALED` flag.
    pub(crate) fn hvdrv_vma_is_sealed(vma: *mut bindings::vm_area_struct) -> bool;
    /// `init_waitqueue_head`.
    pub(crate) fn hvdrv_init_waitqueue_head(wq_head: *mut bindings::wait_queue_head);
    /// `init_waitqueue_head`, with a lock class of its own, for the CPUs' sleepers.
    pub(crate) fn hvdrv_init_sleepers(wq_head: *mut bindings::wait_queue_head);
}

unsafe extern "C" {
    /// `fatal_signal_pending(current)`.
    pub(crate) fn hvdrv_fatal_signal_pending() -> bool;
    /// `cond_resched()`.
    pub(crate) fn hvdrv_cond_resched();
    pub(crate) fn hvdrv_preempt_disable();
    pub(crate) fn hvdrv_preempt_enable();
    pub(crate) fn hvdrv_local_irq_disable();
    pub(crate) fn hvdrv_local_irq_enable();
    pub(crate) fn hvdrv_xfer_to_guest_mode_prepare();
    pub(crate) fn hvdrv_xfer_to_guest_mode_work_pending() -> bool;
    /// `cpu_online`.
    pub(crate) fn hvdrv_cpu_online(cpu: c_uint) -> bool;
    /// The CPU's core: its x2APIC ID above the bits that number a core's threads.
    pub(crate) fn hvdrv_core(cpu: c_uint) -> c_uint;
    /// Whether the CPU's sibling mask, by which the kernel's core scheduling goes, has the other.
    pub(crate) fn hvdrv_sibling(cpu: c_uint, other: c_uint) -> bool;
    /// The calling thread's core-scheduling cookie, or 0 if it has none.
    pub(crate) fn hvdrv_core_cookie() -> c_ulong;
    /// The kernel's: runs the work that's pending before a move to guest mode, with interrupts
    /// enabled, and returns `-EINTR` if a signal is pending.
    pub(crate) fn xfer_to_guest_mode_handle_work() -> c_int;
}
