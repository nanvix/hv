// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The vLAPIC timer's deadline as a stage B VP's run page reports it, in the root's TSC
//! (docs/abi.md, the run page's deadline and `armed`): what a dispatch writes there as it returns,
//! and when a run ends before an entry, as hv's own return, so that hvdrv re-arms its timer for the
//! VP at a deadline that moved earlier, or that it hasn't armed. And the clock that the timer
//! counts on in its one-shot and periodic modes, which follows the root's TSC (`Local::clock`).

use vstd::prelude::*;
use vstd::rwlock::RwLock;

use super::{Local, LocalCell, LocalPred};
use crate::time::scaled;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

impl Local {
    /// The value of the timer's clock when the root's TSC is `tsc`, or `None` for a timer without
    /// one (`spec::clock_of`).
    pub fn clock(&self, tsc: u64) -> (now: Option<u64>)
        ensures
            spec::clock_view(now) == spec::clock_of(self.rate, tsc),
    {
        if self.rate == 0 {
            None
        } else {
            Some(scaled(tsc, self.rate))
        }
    }
}

/// The run page's deadline for the vLAPIC's armed deadline `armed`, in the guest's TSC, when the
/// root's TSC is `tsc` and the partition's TSC offset `offset` (`spec::reported`).
pub fn reported(armed: Option<u64>, tsc: u64, offset: u64) -> (r: u64)
    ensures
        r == spec::reported(armed, tsc, offset),
{
    match armed {
        None => 0,
        Some(d) => {
            let guest = tsc.wrapping_add(offset);
            if d <= guest {
                1
            } else {
                tsc.saturating_add(d - guest)
            }
        },
    }
}

/// Whether a run ends before an entry, as hv's own return, so that hvdrv re-arms its timer for the
/// VP: the deadline that the run page would report, `reported`, is set, and hvdrv's timer, armed at
/// `armed`, isn't armed, or is armed later (`spec::rearms`). The return doesn't repeat: within the
/// TSC's reach, the deadline reported is the guest's less the partition's offset, whatever the
/// root's TSC, so once hvdrv arms its timer there, this no longer holds; beyond it, both are
/// `u64::MAX`.
pub fn rearms(reported: u64, armed: u64) -> (r: bool)
    ensures
        r == spec::rearms(reported, armed),
{
    reported != 0 && (armed == 0 || reported < armed)
}

/// The vLAPIC's armed deadline in the APIC side that `lock` holds (`Vlapic::armed_deadline`), in
/// the guest's TSC, read in one hold of the lock, or `None` for a slot that holds no APIC side.
pub fn armed_deadline(lock: &RwLock<LocalCell, LocalPred>) -> Option<u64> {
    let handle = lock.acquire_read();
    let r = match &handle.borrow().local {
        Some(l) => l.vlapic.armed_deadline(),
        None => None,
    };
    handle.release_read();
    r
}

} // verus!
