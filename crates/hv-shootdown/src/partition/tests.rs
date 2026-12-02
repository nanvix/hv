// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use core::cell::Cell;

use super::*;
use crate::Parts;

/// Counts its kicks.
struct Kicks(Cell<usize>);

impl Kick for Kicks {
    fn kick(&self, _cpu: usize) {
        self.0.set(self.0.get() + 1);
    }
}

#[test]
fn free_identifiers_are_closed_until_created() {
    let Parts {
        mut counter,
        mut slots,
        generations,
        ..
    } = crate::new(2, 4);
    assert_eq!(generations[1].load(), (0, true));
    assert_eq!(counter.create(&mut slots[1], &generations[1]), Ok(1));
    assert_eq!(counter.create(&mut slots[3], &generations[3]), Ok(2));
    assert_eq!(generations[1].load(), (1, false));
    assert_eq!(generations[3].load(), (2, false));
    assert_eq!(generations[2].load(), (0, true));
}

#[test]
fn bumps_renew_the_generation_while_an_unmap_waits() {
    let Parts {
        mut counter,
        mut slots,
        generations,
        ..
    } = crate::new(3, 2);
    counter.create(&mut slots[0], &generations[0]).unwrap();
    assert_eq!(counter.bump(&mut slots[0], &generations[0]), Ok(2));
    assert_eq!(counter.bump(&mut slots[0], &generations[0]), Ok(3));
    assert_eq!(generations[0].load(), (3, false));
}

#[test]
fn a_wait_kicks_no_cpu_that_dispatches_nothing() {
    let Parts {
        mut counter,
        words,
        mut slots,
        generations,
        ..
    } = crate::new(3, 2);
    counter.create(&mut slots[0], &generations[0]).unwrap();
    counter.bump(&mut slots[0], &generations[0]).unwrap();
    let kicks = Kicks(Cell::new(0));
    slots[0].wait(&words, &kicks);
    assert_eq!(kicks.0.get(), 0);
    assert_eq!(counter.bump(&mut slots[0], &generations[0]), Ok(3));
}

#[test]
fn the_counter_stops_at_the_last_generation() {
    let Parts {
        mut counter,
        mut slots,
        generations,
        ..
    } = crate::new(1, 2);
    counter.create(&mut slots[0], &generations[0]).unwrap();
    // Issuing every generation takes 2^48 bumps, so the test sets the counter's last one. That
    // leaves `wf`, which relates it to ghost state that plain builds erase, but the code that
    // runs is the code that a real exhaustion runs.
    counter.last = MAX_GENERATION;
    assert_eq!(counter.bump(&mut slots[0], &generations[0]), Err(Exhausted));
    assert_eq!(
        counter.create(&mut slots[1], &generations[1]),
        Err(Exhausted)
    );
    assert_eq!(generations[0].load(), (1, false));
    assert_eq!(generations[1].load(), (0, true));
}
