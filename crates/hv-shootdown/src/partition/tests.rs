// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use core::cell::Cell;

use super::*;

/// Counts its kicks.
struct Kicks(Cell<usize>);

impl Kick for Kicks {
    fn kick(&self, _cpu: usize) {
        self.0.set(self.0.get() + 1);
    }
}

#[test]
fn new_partitions_take_the_next_generations() {
    let (mut counter, _words, _dispatchers, mut slots) = crate::new(2, 4);
    let first = counter.create(&mut slots[1]).unwrap();
    let second = counter.create(&mut slots[3]).unwrap();
    assert_eq!(first.load(), (1, false));
    assert_eq!(second.load(), (2, false));
}

#[test]
fn bumps_renew_the_generation_while_an_unmap_waits() {
    let (mut counter, _words, _dispatchers, mut slots) = crate::new(3, 2);
    let generation = counter.create(&mut slots[0]).unwrap();
    assert_eq!(counter.bump(&mut slots[0], &generation), Ok(2));
    assert_eq!(counter.bump(&mut slots[0], &generation), Ok(3));
    assert_eq!(generation.load(), (3, false));
}

#[test]
fn a_wait_kicks_no_cpu_that_dispatches_nothing() {
    let (mut counter, words, _dispatchers, mut slots) = crate::new(3, 2);
    let generation = counter.create(&mut slots[0]).unwrap();
    counter.bump(&mut slots[0], &generation).unwrap();
    let kicks = Kicks(Cell::new(0));
    slots[0].wait(&words, &kicks);
    assert_eq!(kicks.0.get(), 0);
    assert_eq!(counter.bump(&mut slots[0], &generation), Ok(3));
}

#[test]
fn the_counter_stops_at_the_last_generation() {
    let (mut counter, _words, _dispatchers, mut slots) = crate::new(1, 2);
    let generation = counter.create(&mut slots[0]).unwrap();
    // Issuing every generation takes 2^48 bumps, so the test sets the counter's last one. That
    // leaves `wf`, which relates it to ghost state that plain builds erase, but the code that
    // runs is the code that a real exhaustion runs.
    counter.last = MAX_GENERATION;
    assert_eq!(counter.bump(&mut slots[0], &generation), Err(Exhausted));
    assert!(counter.create(&mut slots[1]).is_err());
    assert_eq!(generation.load(), (1, false));
}
