// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Halted VPs (docs/hvdrv.md, "VPs and the run loop"): in a stage B partition, hv keeps the VPs'
//! APICs and reports a VP with nothing to take as halted, and its thread sleeps in hvdrv until a
//! wake (docs/abi.md, "Stage B").

use core::{
    ptr,
    sync::atomic::{AtomicBool, Ordering},
};

use kernel::{bindings, prelude::*, task, types::Opaque};

use crate::{
    helpers,
    hv_abi::vp::{VpIndex, WakeSet},
    partition::Partition,
};

/// A VP's wake flag, and the queue on which its thread sleeps while the VP is halted.
#[pin_data]
pub(crate) struct Halt {
    #[pin]
    queue: Opaque<bindings::wait_queue_head>,
    /// A wake came since the VP's last dispatch began.
    woken: AtomicBool,
}

// SAFETY: The queue is the kernel's, which any thread may use; the flag is atomic.
unsafe impl Send for Halt {}
// SAFETY: As for `Send`.
unsafe impl Sync for Halt {}

impl Halt {
    pub(crate) fn new() -> impl PinInit<Self> {
        pin_init!(Self {
            // SAFETY: `slot` is valid, and stays in place, while the closure runs.
            queue <- Opaque::ffi_init(|slot| unsafe { helpers::hvdrv_init_waitqueue_head(slot) }),
            woken: AtomicBool::new(false),
        })
    }

    /// Wakes the VP's thread if it sleeps, or else ends its next sleep at once. Any context may
    /// wake a VP.
    pub(crate) fn wake(&self) {
        self.woken.store(true, Ordering::Release);
        // SAFETY: The queue is initialized.
        unsafe { bindings::__wake_up(self.queue.get(), task::TASK_NORMAL, 1, ptr::null_mut()) };
    }

    /// Forgets the wakes so far, as a dispatch begins: it sees their events, and a wake from then
    /// on ends the sleep that may follow it. The store is sequentially consistent, a locked `xchg`
    /// on x86, so hv's reads of the VP's events come after it, whatever hv's own locking does.
    pub(crate) fn clear(&self) {
        self.woken.store(false, Ordering::SeqCst);
    }

    /// Sleeps until a wake or a signal, unless a wake came since [`Self::clear`] or `stop` already
    /// holds. `stop` is checked again only after a wake: like KVM's `immediate_exit`, the run
    /// page's doesn't wake a sleeping thread, so a VMM's kick signals the thread (docs/abi.md, "The
    /// run loop"). A wake that comes while the thread runs only costs a dispatch.
    pub(crate) fn sleep(&self, stop: impl Fn() -> bool) {
        let entry = Opaque::<bindings::wait_queue_entry>::uninit();
        // SAFETY: `entry` is valid, and stays in place until `finish_wait` takes it off the queue.
        unsafe { bindings::init_wait_entry(entry.get(), 0) };
        loop {
            // The thread is on the queue, and marked as sleeping, before it checks the flag, so a
            // wake from then on wakes it. A pending signal leaves it running, and returns nonzero.
            // SAFETY: The queue and the entry are initialized.
            let signal = unsafe {
                bindings::prepare_to_wait_event(
                    self.queue.get(),
                    entry.get(),
                    task::TASK_INTERRUPTIBLE,
                )
            };
            if signal != 0 || self.woken.load(Ordering::Acquire) || stop() {
                break;
            }
            // SAFETY: The thread runs in process context, with interrupts and preemption enabled.
            unsafe { bindings::schedule() };
        }
        // SAFETY: As above.
        unsafe { bindings::finish_wait(self.queue.get(), entry.get()) };
    }
}

impl Partition {
    /// Wakes the VPs in `set`. hv names only the partition's VPs there, but the VMM can write the
    /// run page's set too, so hvdrv takes only the indexes of VPs that the partition has.
    pub(crate) fn wake(&self, set: &WakeSet) {
        if set.0 == [0; 32] {
            return;
        }
        let in_set = |index: usize| {
            let byte = set.0.get(index / 8).copied().unwrap_or(0);
            (byte >> (index % 8)) & 1 != 0
        };
        for vp in self.vps.lock().iter() {
            if in_set(vp.index.0 as usize) {
                vp.halt.wake();
            }
        }
    }

    /// Wakes VP `index`, if the partition has it.
    pub(crate) fn wake_vp(&self, index: VpIndex) {
        if let Some(vp) = self.vp(index) {
            vp.halt.wake();
        }
    }
}
