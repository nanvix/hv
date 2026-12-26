// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The deadline that a VP's timer likely has next (docs/hvdrv.md, "VPs and the run loop"). Once a
//! deadline has passed, hv knows the next one only after a dispatch expires the timer: a periodic
//! count's then, and any other as soon as the guest sets it. If hvdrv has no timer armed by then,
//! hv returns first, so that hvdrv arms it, at the cost of a dispatch for each tick. But ticks come
//! at a steady pace. So once a VP's deadlines do, hvdrv arms its timer for the next one right as
//! one passes. A wrong guess costs time and nothing else: hv returns for a deadline before it, as
//! without one, and a timer that fires before the deadline finds nothing due.

use core::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};

/// The pace of a VP's deadlines, in the root's TSC. Only the VP's thread uses it.
pub(crate) struct Beat {
    /// The last deadline, as hv reported it or as hvdrv expected it.
    last: AtomicU64,
    /// How far the deadlines are apart, and how far the last two that hv reported were.
    period: AtomicU64,
    gap: AtomicU64,
    /// The last deadline that hv reported kept the pace.
    steady: AtomicBool,
    /// The deadline that hvdrv expects next, once the last one has passed, or 0.
    expected: AtomicU64,
}

impl Beat {
    pub(crate) const fn new() -> Self {
        Self {
            last: AtomicU64::new(0),
            period: AtomicU64::new(0),
            gap: AtomicU64::new(0),
            steady: AtomicBool::new(false),
            expected: AtomicU64::new(0),
        }
    }

    /// Takes a deadline that hv reported. It keeps the pace if it's as far after the last one as that
    /// one was after the one before, give or take `lead`, which then is the period, or a whole number
    /// of periods after it, as where ticks were missed. A guest that keeps missing them, and takes
    /// every third one, say, has a slower pace, which this follows for as long as it lasts.
    pub(crate) fn reported(&self, deadline: u64, lead: u64) {
        let last = self.last.swap(deadline, Relaxed);
        if last == 0 || deadline == last {
            return;
        }
        let gap = deadline.wrapping_sub(last);
        let period = self.period.load(Relaxed);
        let mut steady = false;
        if deadline > last {
            if gap.abs_diff(self.gap.load(Relaxed)) <= lead {
                self.period.store(gap, Relaxed);
                steady = true;
            } else if period != 0 && gap.saturating_add(lead) >= period {
                let rest = gap % period;
                steady = rest.min(period - rest) <= lead;
            }
        }
        self.gap.store(gap, Relaxed);
        self.steady.store(steady, Relaxed);
        self.expected.store(0, Relaxed);
    }

    /// Takes that the last deadline has passed, at `now`: the one that hvdrv expected, if it did and
    /// hv reported none before. The next one is a period later. None is expected where less than
    /// half a period is left until then: hv may keep a periodic count's next interrupt back for its
    /// floor, and a timer that fires long before the deadline costs more than hv's return.
    pub(crate) fn passed(&self, now: u64, lead: u64) {
        let expected = self.expected.swap(0, Relaxed);
        if expected != 0 && expected <= now.saturating_add(2 * lead) {
            self.last.store(expected, Relaxed);
        }
        let period = self.period.load(Relaxed);
        let next = self.last.load(Relaxed).saturating_add(period);
        if self.steady.load(Relaxed) && next.saturating_sub(now) >= period.div_ceil(2) {
            self.expected.store(next, Relaxed);
        }
    }

    /// Where to arm the timer for the deadline that hvdrv expects, `lead` before it, or 0 for none,
    /// or for one that's no longer ahead of `now`.
    pub(crate) fn target(&self, now: u64, lead: u64) -> u64 {
        let target = self.expected.load(Relaxed).saturating_sub(lead);
        if target > now { target } else { 0 }
    }
}

#[cfg(test)]
mod tests;
