// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use core::cell::{Cell, RefCell};
use std::boxed::Box;
use std::vec::Vec;

use hv_shootdown::cpu::Tlb;

use super::*;

/// A TLB that caches nothing.
struct NoTlb;

impl Tlb for NoTlb {
    fn flush(&mut self, _: u16) {}

    fn flush_all(&mut self) {}
}

/// The CPUs of a test: each purge runs at once on the CPU's dispatcher, and a stop panics.
struct Mock {
    shared: &'static Shared,
    dispatchers: RefCell<Vec<Dispatcher>>,
    kicks: Cell<usize>,
}

impl Kick for Mock {
    fn kick(&self, _: usize) {
        self.kicks.set(self.kicks.get() + 1);
    }
}

impl Purge for Mock {
    fn purge(&self, cpu: usize) {
        let words = self.shared.words(cpu);
        self.dispatchers.borrow_mut()[cpu].purge(self.shared.shootdown(), words, &mut NoTlb);
    }
}

impl Cpus for Mock {
    fn stop(&self) -> ! {
        panic!("hv stops");
    }
}

/// The table of a protocol on `cpus` CPUs, with `ids` identifiers.
fn table(cpus: usize, ids: u16) -> Table<'static, Mock> {
    let (shared, owned, dispatchers) = start(cpus, ids);
    let shared: &'static Shared = Box::leak(Box::new(shared));
    let mock = Mock {
        shared,
        dispatchers: RefCell::new(dispatchers),
        kicks: Cell::new(0),
    };
    Table::new(owned, shared, mock)
}

#[test]
fn each_new_partition_and_each_unmap_takes_the_next_generation() {
    let mut t = table(2, 4);
    assert_eq!(t.create(1), 2, "the root has the first generation");
    assert_eq!(t.create(3), 3);
    assert_eq!(t.bump(1), 4);
    assert_eq!(t.bump(0), 5);
    t.wait(1);
    t.wait(0);
    assert_eq!(t.cpus.kicks.get(), 0, "no CPU runs a partition");
}

#[test]
fn a_retired_identifier_can_hold_a_new_partition() {
    let mut t = table(3, 2);
    assert_eq!(t.create(1), 2);
    t.retire(1);
    assert_eq!(t.create(1), 3);
}

#[test]
#[should_panic(expected = "hv stops")]
fn hv_stops_for_an_identifier_beyond_the_protocols() {
    let mut t = table(1, 2);
    t.create(2);
}
