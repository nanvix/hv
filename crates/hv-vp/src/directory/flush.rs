// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The kick of a remote TLB flush (hv-spec's `exit::flush`): a flushing VP marks its targets stale,
//! kicks the CPUs that run them, and waits until each kicked target has left that run, as an unmap
//! waits for the CPUs that it kicks (`hv_shootdown::partition::Slot::wait`).
//!
//! The atomics are sequentially consistent, which the arguments below rely on:
//!
//! - A flush marks a target before it reads the target's runner, and a dispatch publishes its run
//!   before it takes the VP's mark (`Directory::mark_stale`), so a run that the flush doesn't see
//!   takes the mark, and drops the VP's translations before the VP runs.
//! - A target that no longer runs where the flush saw it, or whose mark a take cleared, drops its
//!   translations before it runs again: a dispatch takes the mark before its first entry, and a
//!   flushing VP takes its own when its flush ends (`finish_flush`).
//! - Two VPs that flush each other would each wait in hv for the other to leave its run. A flush
//!   therefore sets its VP's flushing bit before it marks, and stops waiting for a target whose bit
//!   is set, as hv-spec's `flushed` passes over a target whose own flush is in progress. That
//!   target clears its bit before it takes its own mark (`finish_flush`), so a flush that saw the
//!   bit marked the target before its take, which then sees the mark.

use hv_intrinsics::cpu::pause;
use hv_shootdown::partition::Kick;
use vstd::prelude::*;

use super::{Directory, MAX_VPS, Records, VP_WORDS};

#[cfg(test)]
mod tests;

verus! {

impl<R, M: Records<R>> Directory<R, M> {
    /// Flushes the VPs of `targets` in partition `p`, for its VP `caller`, which CPU `cpu` runs:
    /// sets the caller's flushing bit, marks every target stale (`mark_stale`), the caller
    /// included, as hv-spec's `fast_call` adds the targets to the partition's `stale` set, then
    /// kicks each other target that another CPU runs out of that run (`kick_out`). The caller
    /// ends its flush with `finish_flush`. The run calls it for a flush call that the partition's
    /// hypercall policy lists (`child::fast`), which no policy does yet (#2346).
    pub fn flush(&self, p: u64, caller: u64, cpu: u64, targets: &[u64; VP_WORDS], kicks: &impl Kick)
        requires
            self.wf(),
            p < self.len(),
            caller < MAX_VPS,
    {
        let entry = self.entry(p);
        entry.flushing[(caller / 64) as usize].set(1u64 << (caller % 64));
        let mut w: usize = 0;
        while w < VP_WORDS
            decreases VP_WORDS - w,
        {
            entry.stale[w].set(targets[w]);
            w += 1;
        }
        let mut t: u64 = 0;
        while t < MAX_VPS
            invariant
                self.wf(),
                p < self.len(),
            decreases MAX_VPS - t,
        {
            if t != caller && targets[(t / 64) as usize] & (1u64 << (t % 64)) != 0 {
                self.kick_out(p, t, cpu, kicks);
            }
            t += 1;
        }
    }

    /// Ends the flush of VP `i` of partition `p` (`flush`): clears its flushing bit, then takes
    /// its stale mark (`take_stale`), in that order (the module's note): whether the VP drops its
    /// translations before it resumes, as hv-spec's `flush_done` applies `fresh` to it.
    pub fn finish_flush(&self, p: u64, i: u64) -> bool
        requires
            p < self.len(),
            i < MAX_VPS,
    {
        self.entry(p).flushing[(i / 64) as usize].take(1u64 << (i % 64));
        self.take_stale(p, i)
    }

    /// If a CPU other than `cpu` runs VP `t` of partition `p`, kicks that CPU, once, and waits
    /// until the VP has left that run, a take has cleared its mark, or its own flush is in progress
    /// (the module's note). The kick ends the run (`Kick`'s implementation in hv). The waiting CPU
    /// takes its NMIs, through which it acks other CPUs' kicks.
    #[verifier::exec_allows_no_decreases_clause]
    fn kick_out(&self, p: u64, t: u64, cpu: u64, kicks: &impl Kick)
        requires
            self.wf(),
            p < self.len(),
            t < MAX_VPS,
    {
        let slot = self.slot(p, t);
        let c = match slot.runner() {
            Some(c) if c != cpu => c,
            _ => return,
        };
        kicks.kick(c as usize);
        let (w, bit) = ((t / 64) as usize, 1u64 << (t % 64));
        let entry = self.entry(p);
        loop
            invariant
                w < VP_WORDS,
        {
            let running = match slot.runner() {
                Some(r) => r == c,
                None => false,
            };
            if !running || entry.stale[w].get() & bit == 0 || entry.flushing[w].get() & bit != 0 {
                break;
            }
            pause();
        }
    }
}

} // verus!
