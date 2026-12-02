// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use core::cell::{Cell, RefCell};

use super::*;
use crate::partition::Kick;

/// Counts its flushes.
#[derive(Default)]
struct Flushes(usize);

impl Tlb for Flushes {
    fn flush(&mut self, _p: u16) {
        self.0 += 1;
    }
}

#[test]
fn a_dispatch_flushes_only_when_the_cpu_is_behind() {
    let (mut counter, words, mut dispatchers, mut slots) = crate::new(1, 2);
    let generation = counter.create(&mut slots[1]).unwrap();
    let mut tlb = Flushes::default();
    let cpu = &mut dispatchers[0];
    assert_eq!(cpu.dispatch(&words[0], 1, &generation, &mut tlb), Ok(()));
    assert_eq!(tlb.0, 1);
    assert_eq!(cpu.refresh(&words[0], 1, &generation, &mut tlb), Ok(()));
    assert_eq!(tlb.0, 1);
    counter.bump(&mut slots[1], &generation).unwrap();
    assert_eq!(cpu.refresh(&words[0], 1, &generation, &mut tlb), Ok(()));
    assert_eq!(tlb.0, 2);
}

/// A kick that has the CPU check its partition's generation again, as its exit to hv does.
struct Refresh<'a> {
    cpu: RefCell<&'a mut Dispatcher>,
    words: &'a Words,
    generation: &'a Generation,
    tlb: RefCell<Flushes>,
    kicks: Cell<usize>,
}

impl Kick for Refresh<'_> {
    fn kick(&self, _cpu: usize) {
        self.kicks.set(self.kicks.get() + 1);
        let mut tlb = self.tlb.borrow_mut();
        let refreshed = self
            .cpu
            .borrow_mut()
            .refresh(self.words, 0, self.generation, &mut *tlb);
        assert_eq!(refreshed, Ok(()));
    }
}

#[test]
fn a_wait_kicks_the_cpu_that_runs_the_partition() {
    let (mut counter, words, mut dispatchers, mut slots) = crate::new(2, 1);
    let generation = counter.create(&mut slots[0]).unwrap();
    let mut tlb = Flushes::default();
    assert_eq!(
        dispatchers[1].dispatch(&words[1], 0, &generation, &mut tlb),
        Ok(())
    );
    counter.bump(&mut slots[0], &generation).unwrap();
    let kick = Refresh {
        cpu: RefCell::new(&mut dispatchers[1]),
        words: &words[1],
        generation: &generation,
        tlb: RefCell::new(tlb),
        kicks: Cell::new(0),
    };
    slots[0].wait(&words, &kick);
    assert_eq!(kick.kicks.get(), 1);
    assert_eq!(kick.tlb.borrow().0, 2);
}
