// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Halted VPs (docs/hvdrv.md, "VPs and the run loop"): in a stage B partition, hv keeps the VPs'
//! APICs and reports a VP with nothing to take as halted, and its thread sleeps in hvdrv until a
//! wake (docs/abi.md, "Stage B"). Each VP's timer wakes it at its APIC timer's deadline, and its
//! interrupt ends the VP's run on the CPU that dispatches the VP.

use core::{
    mem::offset_of,
    ptr,
    sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering},
};

use kernel::{bindings, container_of, cpu, prelude::*, task, types::Opaque};

use crate::{
    beat::Beat,
    helpers,
    hv_abi::{
        hypercall::CallCode,
        register::{RegisterAssoc, RegisterName},
        vp::{SET_REGISTERS_MAX, VpIndex, VpRegistersHeader, WakeSet},
    },
    hypercall::Pages,
    partition::Partition,
    passthrough,
};

/// The run page's deadline for one beyond the reach of the root's TSC, for which hvdrv arms
/// nothing; hv takes it as armed when the run page's `armed` holds it too.
const NEVER: u64 = u64::MAX;
/// The run page's deadline for one that has passed: hv's next dispatch expires the timer before it
/// enters the VP, so a timer that fired at once would only cost the VP an entry and an exit. hvdrv
/// arms its timer for the deadline that it expects next (`beat.rs`), or, if it expects none, arms
/// nothing and tells hv 0: hv then returns first if the VP's deadline is set again.
const PASSED: u64 = 1;
/// How long before the deadline that it expects hvdrv arms the timer, in microseconds. A guest's own
/// deadlines stray from their pace by less (docs/perf.md), and hv would return first for one before
/// the timer. hvdrv waits out what's left once the timer has fired.
const LEAD: u64 = 1;
/// The furthest ahead that hvdrv arms the timer, in nanoseconds (about 18 minutes): one that
/// fires before the deadline is armed again.
const FURTHEST: u64 = 1 << 40;

/// A VP's wake flag, the queue on which its thread sleeps while the VP is halted, and the timer at
/// its deadline.
#[pin_data(PinnedDrop)]
pub(crate) struct Halt {
    #[pin]
    queue: Opaque<bindings::wait_queue_head>,
    /// A wake came since the VP's last dispatch began.
    woken: AtomicBool,
    #[pin]
    timer: Opaque<bindings::hrtimer>,
    /// The deadline that hv reported as the VP's last dispatch returned, in the root's TSC: 0 for
    /// none, and [`PASSED`] once `arm` found that it has passed.
    deadline: AtomicU64,
    /// The deadline at which the timer is armed, or 0 for none.
    armed: AtomicU64,
    /// The pace of the VP's deadlines.
    beat: Beat,
    /// The CPU whose hrtimers hold the timer, while it's armed, and how many times that CPU had gone
    /// offline when hvdrv armed it.
    cpu: AtomicU32,
    offlined: AtomicU64,
    /// The timer fired since it was armed.
    fired: AtomicBool,
}

// SAFETY: The queue and the timer are the kernel's, which any thread may use; the rest is atomic.
unsafe impl Send for Halt {}
// SAFETY: As for `Send`.
unsafe impl Sync for Halt {}

impl Halt {
    pub(crate) fn new() -> impl PinInit<Self> {
        pin_init!(Self {
            // SAFETY: `slot` is valid, and stays in place, while the closure runs.
            queue <- Opaque::ffi_init(|slot| unsafe { helpers::hvdrv_init_waitqueue_head(slot) }),
            woken: AtomicBool::new(false),
            // SAFETY: As above. The callback runs only while the timer is armed, and dropping the
            // `Halt` cancels it first.
            timer <- Opaque::ffi_init(|slot| unsafe {
                bindings::hrtimer_setup(
                    slot,
                    Some(expired),
                    bindings::CLOCK_MONOTONIC as bindings::clockid_t,
                    bindings::hrtimer_mode_HRTIMER_MODE_ABS_PINNED_HARD,
                )
            }),
            deadline: AtomicU64::new(0),
            armed: AtomicU64::new(0),
            beat: Beat::new(),
            cpu: AtomicU32::new(0),
            offlined: AtomicU64::new(0),
            fired: AtomicBool::new(false),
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

    /// Sleeps until a wake or a signal, unless a wake came since [`Self::clear`], the VP's deadline
    /// has passed, for which no timer wakes it ([`PASSED`]), or `stop` already holds. `stop` is
    /// checked again only after a wake: like KVM's `immediate_exit`, the run page's doesn't wake a
    /// sleeping thread, so a VMM's kick signals the thread (docs/abi.md, "The run loop"). A wake
    /// that comes while the thread runs only costs a dispatch. While it sleeps, the VP is among
    /// `sleepers`, its CPU's, so that waking them wakes it too (`run::wake_sleepers`).
    pub(crate) fn sleep(
        &self,
        sleepers: &Opaque<bindings::wait_queue_head>,
        stop: impl Fn() -> bool,
    ) {
        if self.deadline.load(Ordering::Relaxed) == PASSED {
            return;
        }
        // Among the sleepers before the thread checks the flag, as on the VP's queue below.
        let sleeper = Opaque::new(bindings::wait_queue_entry {
            flags: 0,
            private: ptr::from_ref(self).cast_mut().cast(),
            func: Some(sleeper_woken),
            entry: bindings::list_head {
                next: ptr::null_mut(),
                prev: ptr::null_mut(),
            },
        });
        // SAFETY: The sleepers are initialized, and `sleeper` is valid, and stays in place until
        // `remove_wait_queue` takes it off them.
        unsafe { bindings::add_wait_queue(sleepers.get(), sleeper.get()) };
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
        // Under the sleepers' lock, so no wake runs `sleeper_woken` for this `Halt` from then on.
        // SAFETY: `add_wait_queue` put `sleeper` on the sleepers above.
        unsafe { bindings::remove_wait_queue(sleepers.get(), sleeper.get()) };
    }

    /// Takes the deadline that the run page reports as a dispatch of the VP returns.
    pub(crate) fn set_deadline(&self, deadline: u64, tsc_khz: u64) {
        match deadline {
            0 | NEVER => {}
            PASSED => self.beat.passed(tsc(), lead(tsc_khz)),
            _ => self.beat.reported(deadline, lead(tsc_khz)),
        }
        self.deadline.store(deadline, Ordering::Relaxed);
    }

    /// Arms the timer at the VP's deadline, on the current CPU, unless it's armed there already, or
    /// a little before; returns where it's armed, for the run page's `armed`. A deadline beyond the
    /// TSC's reach ([`NEVER`]) counts as armed with no timer. Once a deadline has passed
    /// ([`PASSED`]), when hv reported it or since, the timer goes to the one that hvdrv expects
    /// next, if any. The VP's thread calls this with interrupts disabled, so the CPU stays the same,
    /// and the timer's callback can't run on it. `offlined` counts the times that the CPU went
    /// offline, when Linux moved its hrtimers, pinned ones too, so a timer that was armed on it
    /// before then is armed again.
    pub(crate) fn arm(&self, tsc_khz: u64, offlined: u64) -> u64 {
        let lead = lead(tsc_khz);
        let mut now = tsc();
        let mut deadline = self.deadline.load(Ordering::Relaxed);
        if !matches!(deadline, 0 | PASSED | NEVER) && deadline.saturating_sub(now) <= 2 * lead {
            // It's so close that a timer would only cost the VP an entry and an exit. The wait has
            // no PAUSE, which can exit to hv where hv is nested.
            while now < deadline {
                now = tsc();
            }
            // No timer wakes the VP's thread for it, so `sleep` mustn't wait for one.
            self.deadline.store(PASSED, Ordering::Relaxed);
            self.beat.passed(now, lead);
            deadline = PASSED;
        }
        // Without a deadline too: the guest's handler of the last tick may not have set the next one
        // yet. If the guest has stopped its timer, that costs one interrupt at most.
        if matches!(deadline, 0 | PASSED) {
            deadline = self.beat.target(now, lead);
        }
        let cpu = (cpu::CpuId::current().as_u32(), offlined);
        let timed = deadline != 0 && deadline != NEVER;
        let armed = self.armed.load(Ordering::Relaxed);
        let early = timed && armed != 0 && deadline.wrapping_sub(armed) <= 2 * lead;
        let placed = (
            self.cpu.load(Ordering::Relaxed),
            self.offlined.load(Ordering::Relaxed),
        );
        let here = placed == cpu && !self.fired.load(Ordering::Acquire);
        if armed == deadline && !timed || early && here {
            return armed;
        }
        // Cancelling waits for a callback that runs on another CPU, so a pinned timer can move.
        // SAFETY: The timer is set up.
        unsafe { bindings::hrtimer_cancel(self.timer.get()) };
        self.fired.store(false, Ordering::Relaxed);
        if timed {
            // SAFETY: As above; the mode pins the timer to the current CPU.
            unsafe {
                bindings::hrtimer_start_range_ns(
                    self.timer.get(),
                    expiry(deadline, tsc_khz),
                    0,
                    bindings::hrtimer_mode_HRTIMER_MODE_ABS_PINNED_HARD,
                )
            };
            self.cpu.store(cpu.0, Ordering::Relaxed);
            self.offlined.store(cpu.1, Ordering::Relaxed);
        }
        self.armed.store(deadline, Ordering::Relaxed);
        deadline
    }
}

#[pinned_drop]
impl PinnedDrop for Halt {
    fn drop(self: Pin<&mut Self>) {
        // SAFETY: The timer is set up; once cancelled, its callback doesn't run until it's armed
        // again, which nothing does anymore.
        unsafe { bindings::hrtimer_cancel(self.timer.get()) };
    }
}

/// The timer's callback, in hard interrupt context on the CPU that armed it: the interrupt has
/// already ended a run of the VP there, and the callback wakes the VP's thread if it sleeps.
unsafe extern "C" fn expired(timer: *mut bindings::hrtimer) -> bindings::hrtimer_restart {
    let timer = Opaque::cast_from(timer).cast_mut();
    // SAFETY: Only a `Halt`'s timer has this callback, and the `Halt` stays until its timer is
    // cancelled.
    let halt = unsafe { &*container_of!(timer, Halt, timer) };
    halt.fired.store(true, Ordering::Release);
    halt.wake();
    bindings::hrtimer_restart::HRTIMER_NORESTART
}

/// The wake function of a sleeping VP's entry among its CPU's sleepers: wakes the VP, under the
/// sleepers' lock, which nests the VP's queue's lock in it.
unsafe extern "C" fn sleeper_woken(
    entry: *mut bindings::wait_queue_entry,
    _mode: c_uint,
    _flags: c_int,
    _key: *mut c_void,
) -> c_int {
    // SAFETY: Only `Halt::sleep` puts an entry with this function on the sleepers, with its `Halt`
    // as `private`, and takes it off, under their lock, which the caller holds, before it returns.
    let halt = unsafe { &*(*entry).private.cast::<Halt>() };
    halt.wake();
    1
}

/// [`LEAD`] in cycles of the root's TSC.
fn lead(tsc_khz: u64) -> u64 {
    LEAD * tsc_khz / 1_000
}

/// The root's TSC.
fn tsc() -> u64 {
    let (low, high): (u32, u32);
    // SAFETY: RDTSC only reads the TSC, which the root's kernel reads too.
    unsafe {
        core::arch::asm!("rdtsc", out("eax") low, out("edx") high, options(nomem, nostack, preserves_flags));
    }
    (u64::from(high) << 32) | u64::from(low)
}

/// The monotonic time at which the root's TSC reaches `deadline`, rounded up, at a TSC frequency
/// of `tsc_khz`, and at most [`FURTHEST`] from now.
fn expiry(deadline: u64, tsc_khz: u64) -> bindings::ktime_t {
    let cycles = deadline.saturating_sub(tsc());
    let nanoseconds = cycles
        .checked_mul(1_000_000)
        .map_or(FURTHEST, |product| product.div_ceil(tsc_khz.max(1)))
        .min(FURTHEST);
    // SAFETY: `ktime_get` has no preconditions.
    let now = unsafe { bindings::ktime_get() };
    now.saturating_add(nanoseconds as bindings::ktime_t)
}

impl Partition {
    /// Wakes the VPs in `set`: a run page's, or a call's output. hv names only the partition's VPs
    /// there, but the VMM can write the run page's set too, so hvdrv takes only the indexes of VPs
    /// that the partition has.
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

    /// Wakes the VPs that a successful call woke ([`woken_by`]), whose output is in `pages`.
    pub(crate) fn wake_after(&self, wake: Wake, pages: &Pages) -> Result {
        match wake {
            Wake::Nobody => {}
            Wake::Vp(index) => {
                if let Some(vp) = self.vp(index) {
                    vp.halt.wake();
                }
            }
            Wake::All => self.vps.lock().iter().for_each(|vp| vp.halt.wake()),
            Wake::Output => self.wake(&WakeSet(pages.read(0)?)),
        }
        Ok(())
    }
}

/// The VPs of a stage B partition that a successful `HVCALL` wakes.
pub(crate) enum Wake {
    Nobody,
    Vp(VpIndex),
    All,
    /// Those in the wake set at the start of the call's output.
    Output,
}

/// The VPs that call `code`, whose input is in `pages`, wakes in a stage B partition if it
/// succeeds: `ASSERT_INTERRUPT` the VP that it names, `ASSERT_VIRTUAL_INTERRUPT` the halted VPs
/// that took its interrupt, which hv names in its output, and a `SET_VP_REGISTERS` that sets a VP's
/// TSC every VP, since a new TSC moves every deadline of the partition in the root's TSC.
pub(crate) fn woken_by(code: CallCode, pages: &Pages) -> Result<Wake> {
    Ok(match code {
        CallCode::ASSERT_INTERRUPT => Wake::Vp(VpIndex(pages.read_input(passthrough::VP_OFFSET)?)),
        CallCode::ASSERT_VIRTUAL_INTERRUPT => Wake::Output,
        CallCode::SET_VP_REGISTERS => {
            let count: u32 = pages.read_input(offset_of!(VpRegistersHeader, count))?;
            let mut tsc = false;
            for k in 0..count.min(SET_REGISTERS_MAX) as usize {
                let entry = size_of::<VpRegistersHeader>() + k * size_of::<RegisterAssoc>();
                let name: u32 = pages.read_input(entry + offset_of!(RegisterAssoc, name))?;
                tsc |= name == RegisterName::TSC.0;
            }
            if tsc { Wake::All } else { Wake::Nobody }
        }
        _ => Wake::Nobody,
    })
}
