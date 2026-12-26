// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The run loop (docs/hvdrv.md, "VPs and the run loop"; PLAN §4.4): `RUN_VP` dispatches a VP on
//! the calling thread until an exit needs the VMM, or `immediate_exit` or a signal stops it. In a
//! stage B partition, the thread sleeps between dispatches while hv reports the VP halted
//! (`halt.rs`).
//!
//! Each dispatch runs with preemption and then interrupts disabled. kernel-hv preempts only
//! voluntarily and keeps no preemption count, so disabling interrupts is the real guard: the
//! thread can't migrate, the CPU can't go offline, and the interrupt that ends the dispatch is
//! taken when interrupts are enabled again.

use core::{
    ptr,
    sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, Ordering},
};

use kernel::{bindings, c_str, cpu, prelude::*, task, types::Opaque};

use crate::{
    helpers,
    hv_abi::{
        hypercall::{CallCode, Status},
        vp::{DispatchOutcome, VpIndex},
    },
    hypercall,
    partition::Partition,
    smt,
};

/// Each CPU's mark, which a CPU holds while a VP runs on it, and its sleepers.
#[repr(align(64))]
struct Mark {
    running: AtomicBool,
    /// How many times the CPU went offline. Linux moves a CPU's hrtimers elsewhere then, pinned
    /// ones too, so a VP's timer that was armed on it before isn't on it anymore (`halt.rs`).
    offlined: AtomicU64,
    /// The halted VPs whose threads went to sleep on the CPU, which hv-ctl's entry for the CPU
    /// wakes ([`wake_sleepers`]).
    sleepers: Opaque<bindings::wait_queue_head>,
}

// SAFETY: The queue is the kernel's, which any thread may use; the rest is atomic.
unsafe impl Send for Mark {}
// SAFETY: As for `Send`.
unsafe impl Sync for Mark {}

/// The marks of `cpu::nr_cpu_ids()` CPUs, for the CPU hotplug callback and hv-ctl's handlers.
static MARKS: AtomicPtr<Mark> = AtomicPtr::new(ptr::null_mut());

/// The CPUs' marks, and the CPU hotplug state that refuses to take a marked CPU offline, and finds
/// out whether a core has two threads online.
pub(crate) struct Marks {
    marks: KVec<Mark>,
    state: c_int,
}

impl Marks {
    pub(crate) fn new() -> Result<Self> {
        let count = cpu::nr_cpu_ids() as usize;
        let mut marks = KVec::with_capacity(count, GFP_KERNEL)?;
        for _ in 0..count {
            let mark = Mark {
                running: AtomicBool::new(false),
                offlined: AtomicU64::new(0),
                sleepers: Opaque::uninit(),
            };
            marks.push(mark, GFP_KERNEL)?;
        }
        for mark in marks.iter() {
            // SAFETY: The queue stays in place: `marks` is full, so it never moves its marks, and
            // frees them only when it's dropped.
            unsafe { helpers::hvdrv_init_sleepers(mark.sleepers.get()) };
        }
        MARKS.store(marks.as_mut_ptr(), Ordering::Release);
        // `online` runs on each CPU that's online already, too.
        // SAFETY: The name is static, and `offline` runs only while the state is set up, during
        // which `MARKS` points at the marks.
        let state = unsafe {
            bindings::__cpuhp_setup_state(
                bindings::cpuhp_state_CPUHP_AP_ONLINE_DYN,
                c_str!("hvdrv:online").as_char_ptr(),
                true,
                Some(online),
                Some(offline),
                false,
            )
        };
        if state < 0 {
            MARKS.store(ptr::null_mut(), Ordering::Release);
            return Err(Error::from_errno(state));
        }
        Ok(Self { marks, state })
    }

    /// The current CPU's mark. The caller must keep the thread on the CPU while it uses it.
    fn current(&self) -> &Mark {
        let cpu = cpu::CpuId::current().as_u32() as usize;
        &self.marks[cpu]
    }

    /// The current CPU's sleepers. The thread may move to another CPU afterwards.
    fn sleepers(&self) -> &Opaque<bindings::wait_queue_head> {
        &self.current().sleepers
    }
}

impl Drop for Marks {
    fn drop(&mut self) {
        // SAFETY: `new` set the state up; removing it waits for its callbacks.
        unsafe { bindings::__cpuhp_remove_state(self.state as bindings::cpuhp_state, false) };
        MARKS.store(ptr::null_mut(), Ordering::Release);
    }
}

/// The CPU hotplug startup callback, which a CPU runs as it comes online, before it runs user
/// tasks. The dispatches that are under way passed their check (`Partition::may_run`) without this
/// CPU, so the callback also interrupts every other CPU, and waits until each has taken the
/// interrupt: that ends them, and each VP's next check counts this CPU.
unsafe extern "C" fn online(_cpu: c_uint) -> c_int {
    smt::refresh();
    // SAFETY: The callback runs in the CPU's hotplug thread, with interrupts enabled.
    unsafe { bindings::kick_all_cpus_sync() };
    0
}

/// The CPU hotplug teardown callback, which `cpu` runs before it goes offline: a VP can't run on
/// it then, since hvdrv dispatches with interrupts disabled, so a mark means a broken invariant.
unsafe extern "C" fn offline(cpu: c_uint) -> c_int {
    let marks = MARKS.load(Ordering::Acquire);
    if marks.is_null() {
        return 0;
    }
    // SAFETY: `MARKS` points at a mark for each of the `nr_cpu_ids` CPUs while the state is set
    // up, and `cpu` is one of them.
    let mark = unsafe { &*marks.add(cpu as usize) };
    if mark.running.load(Ordering::Acquire) {
        pr_err!("CPU {cpu} can't go offline: a VP runs on it\n");
        return -(bindings::EBUSY as c_int);
    }
    mark.offlined.fetch_add(1, Ordering::Relaxed);
    0
}

/// Wakes the halted VPs whose threads went to sleep on `cpu`, for hv-ctl's entry for it, in any
/// context, on any CPU (hv-ctl.md, "Delivery").
pub(crate) fn wake_sleepers(cpu: u32) {
    let marks = MARKS.load(Ordering::Acquire);
    if marks.is_null() || cpu >= cpu::nr_cpu_ids() {
        return;
    }
    // SAFETY: `MARKS` points at a mark for each of the `nr_cpu_ids` CPUs, with its sleepers
    // initialized, while the marks live, and hv-ctl's handlers, the only callers, are freed before
    // them (`HvDrv` in hvdrv_main.rs).
    let mark = unsafe { &*marks.add(cpu as usize) };
    // SAFETY: The queue is initialized. Its entries are all `Halt::sleep`'s, which wake their VPs.
    unsafe { bindings::__wake_up(mark.sleepers.get(), task::TASK_NORMAL, 0, ptr::null_mut()) };
}

impl Partition {
    /// `RUN_VP`: runs VP `index` on the calling thread, with PLAN §4.4's protocol, until an exit
    /// needs the VMM (its message is in the run page), or `immediate_exit` or a signal stops it
    /// (`EINTR`), or the thread mustn't run it (`EPERM`, [`Self::may_run`]). Returns the status of
    /// `DispatchVp`.
    pub(crate) fn run_vp(&self, index: VpIndex, marks: &Marks) -> Result<Status> {
        let vp = self.vp(index).ok_or(ENOENT)?;
        let _claim = vp.claim()?;
        loop {
            if vp.immediate_exit() {
                return Err(EINTR);
            }
            // Signals stop the run, and the rest of the pending work runs here, with interrupts
            // enabled: rescheduling, and the work for the return to user space.
            // SAFETY: The thread runs in process context, with interrupts enabled.
            let work = unsafe { helpers::xfer_to_guest_mode_handle_work() };
            if work != 0 {
                return Err(Error::from_errno(work));
            }
            // SAFETY: Each is undone below, in the reverse order.
            unsafe {
                helpers::hvdrv_preempt_disable();
                helpers::hvdrv_local_irq_disable();
            }
            // Work that became pending meanwhile, or a kick, sends the thread around again.
            // SAFETY: Interrupts are disabled.
            let pending = unsafe {
                helpers::hvdrv_xfer_to_guest_mode_prepare();
                helpers::hvdrv_xfer_to_guest_mode_work_pending()
            };
            let may_run = self.may_run();
            let outcome = (may_run && !pending && !vp.immediate_exit()).then(|| {
                let mark = marks.current();
                mark.running.store(true, Ordering::Relaxed);
                vp.halt.clear();
                let offlined = mark.offlined.load(Ordering::Relaxed);
                // The VP's timer moves to this CPU, whose interrupt then ends the run, or is armed
                // again if it fired before the deadline.
                if self.stage_b {
                    vp.arm(self.tsc_khz, offlined);
                }
                let call = hypercall::fast(CallCode::DISPATCH_VP, self.id.0, index.0.into());
                mark.running.store(false, Ordering::Relaxed);
                // At the deadline that the dispatch left, before a halted VP's thread sleeps.
                if self.stage_b {
                    vp.halt.set_deadline(vp.deadline(), self.tsc_khz);
                    vp.arm(self.tsc_khz, offlined);
                }
                call
            });
            // Enabling interrupts takes the one that ended the dispatch.
            // SAFETY: Undoes the above.
            unsafe {
                helpers::hvdrv_local_irq_enable();
                helpers::hvdrv_preempt_enable();
            }
            if !may_run {
                return Err(EPERM);
            }
            match outcome {
                Some((Status::SUCCESS, rdx)) => match DispatchOutcome(rdx) {
                    DispatchOutcome::EXIT => {
                        if self.stage_b && vp.shutdown_exit() {
                            self.wake(&vp.wake_set());
                        }
                        return Ok(Status::SUCCESS);
                    }
                    // The VP sleeps until a wake, its timer's and its CPU's hv-ctl entry's among
                    // them, and the loop's checks then end the run for a signal or
                    // `immediate_exit`.
                    DispatchOutcome::HALTED => {
                        vp.halt.sleep(marks.sleepers(), || vp.immediate_exit())
                    }
                    // The VPs that the VP's events woke wake before anything ends the run.
                    DispatchOutcome::INTERRUPTED if self.stage_b => self.wake(&vp.wake_set()),
                    // hv returns `INTERRUPTED` for a physical interrupt, and to bound its time.
                    _ => {}
                },
                None => {}
                Some((status, _)) => return Ok(status),
            }
        }
    }
}
