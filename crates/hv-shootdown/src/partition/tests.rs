// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use core::cell::{Cell, RefCell};

use super::*;
use crate::Parts;
use crate::cpu::{Closed, Dispatcher, Tlb};

/// Counts its kicks.
struct Kicks(Cell<usize>);

impl Kick for Kicks {
    fn kick(&self, _cpu: usize) {
        self.0.set(self.0.get() + 1);
    }
}

/// A TLB whose flushes have nothing to do.
struct Empty;

impl Tlb for Empty {
    fn flush(&mut self, _root: u64) {}

    fn flush_all(&mut self) {}
}

/// A purge round in which each CPU purges at once, as its mailbox's service would.
struct Purges<'a> {
    shootdown: &'a Shootdown,
    words: &'a [Words],
    dispatchers: RefCell<&'a mut [Dispatcher]>,
    requests: Cell<usize>,
}

impl Purge for Purges<'_> {
    fn purge(&self, cpu: usize) {
        self.requests.set(self.requests.get() + 1);
        self.dispatchers.borrow_mut()[cpu].purge(self.shootdown, &self.words[cpu], &mut Empty);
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

#[test]
fn a_retired_identifier_is_closed_until_created_again() {
    let Parts {
        shootdown,
        mut counter,
        words,
        mut dispatchers,
        mut slots,
        generations,
    } = crate::new(2, 2);
    counter.create(&mut slots[0], &generations[0]).unwrap();
    counter.create(&mut slots[1], &generations[1]).unwrap();
    let cpu = &mut dispatchers[0];
    assert_eq!(
        cpu.dispatch(&words[0], 1, &generations[1], &mut Empty),
        Ok(())
    );
    assert_eq!(
        cpu.dispatch(&words[0], 0, &generations[0], &mut Empty),
        Ok(())
    );
    let kicks = Kicks(Cell::new(0));
    let requests = {
        let purges = Purges {
            shootdown: &shootdown,
            words: &words,
            dispatchers: RefCell::new(&mut dispatchers),
            requests: Cell::new(0),
        };
        slots[1].retire(&generations[1], &shootdown, &words, &kicks, &purges);
        purges.requests.get()
    };
    assert_eq!(kicks.0.get(), 0);
    assert_eq!(requests, 2);
    assert_eq!(generations[1].load(), (2, true));
    let refused = dispatchers[1].dispatch(&words[1], 1, &generations[1], &mut Empty);
    assert_eq!(refused, Err(Closed));
    assert_eq!(counter.create(&mut slots[1], &generations[1]), Ok(3));
    assert_eq!(generations[1].load(), (3, false));
}
