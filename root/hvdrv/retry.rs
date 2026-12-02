// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! When hvdrv deposits pages for a call that hv refuses for lack of memory, and when it gives up.
//! hv's ABI lets any call that needs metadata fail with `INSUFFICIENT_MEMORY`, and not every such
//! failure ends with more pages: `CreatePartition` fails so while every partition slot is taken.
//! So hvdrv deposits only as long as its deposits let the call move on.

use crate::hv_abi::hypercall::{CallResult, Status};

/// How many deposits in a row may leave a call where it was before hvdrv gives up on it. One
/// deposit holds far more metadata than a call or a rep needs, so a few of them leave room for
/// other calls that take frames from hv's pool meanwhile.
pub(crate) const STALLED_DEPOSITS: u32 = 4;

/// Makes `call` until it doesn't fail with `INSUFFICIENT_MEMORY`, with a `deposit` before each
/// retry, and gives up after [`STALLED_DEPOSITS`] deposits in a row that didn't let it complete a
/// rep. Returns the call's last status, or the status of a deposit that hv refused. `deposit`
/// returns `None` when hvdrv has no memory to deposit.
pub(crate) fn retry(
    mut call: impl FnMut() -> CallResult,
    mut deposit: impl FnMut() -> Option<Status>,
) -> Status {
    let (mut reps, mut stalled) = (0, 0);
    loop {
        let result = call();
        let status = result.status();
        if status != Status::INSUFFICIENT_MEMORY {
            return status;
        }
        if result.reps_completed() > reps {
            (reps, stalled) = (result.reps_completed(), 0);
        } else if stalled == STALLED_DEPOSITS {
            // More deposits would only fill hv's pool.
            return status;
        }
        stalled += 1;
        match deposit() {
            Some(Status::SUCCESS) => {}
            // A deposit that hv refuses can't succeed by depositing more.
            Some(refused) => return refused,
            // Without kernel memory to deposit, the call fails as it did.
            None => return status,
        }
    }
}

#[cfg(test)]
mod tests;
