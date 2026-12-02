// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::cell::Cell;

use super::*;

/// Retries a call of `reps` reps that completes its next rep only after `per_rep` more deposits,
/// and returns its last status and how many deposits it took.
fn run(reps: u16, per_rep: u32) -> (Status, u32) {
    let deposits = Cell::new(0);
    let status = retry(
        || {
            let done = (deposits.get() / per_rep).min(reps.into()) as u16;
            let status = if done == reps {
                Status::SUCCESS
            } else {
                Status::INSUFFICIENT_MEMORY
            };
            CallResult::new(status, done).unwrap()
        },
        || {
            deposits.set(deposits.get() + 1);
            Some(Status::SUCCESS)
        },
    );
    (status, deposits.get())
}

#[test]
fn deposits_while_the_call_moves_on() {
    let reps = 3 * STALLED_DEPOSITS;
    assert_eq!(run(reps as u16, 1), (Status::SUCCESS, reps));
    assert_eq!(
        run(2, STALLED_DEPOSITS),
        (Status::SUCCESS, 2 * STALLED_DEPOSITS)
    );
}

#[test]
fn gives_up_when_deposits_leave_the_call_where_it_was() {
    // A call that no deposit helps, such as CreatePartition with every partition slot taken.
    assert_eq!(
        run(1, u32::MAX),
        (Status::INSUFFICIENT_MEMORY, STALLED_DEPOSITS)
    );
    assert_eq!(
        run(2, STALLED_DEPOSITS + 1),
        (Status::INSUFFICIENT_MEMORY, STALLED_DEPOSITS)
    );
}
