// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use core::cell::{Cell, RefCell};

use super::*;
use crate::Parts;
use crate::partition::{Kick, Slot};

/// Counts its flushes of one partition, and of everything.
#[derive(Default)]
struct Flushes(usize, usize);

impl Tlb for Flushes {
    fn flush(&mut self, _p: u16) {
        self.0 += 1;
    }

    fn flush_all(&mut self) {
        self.1 += 1;
    }
}

#[test]
fn a_dispatch_flushes_only_when_the_cpu_is_behind() {
    let Parts {
        mut counter,
        words,
        mut dispatchers,
        mut slots,
        generations,
        ..
    } = crate::new(1, 2);
    counter.create(&mut slots[1], &generations[1]).unwrap();
    let mut tlb = Flushes::default();
    let cpu = &mut dispatchers[0];
    assert_eq!(
        cpu.dispatch(&words[0], 1, &generations[1], &mut tlb),
        Ok(())
    );
    assert_eq!(tlb.0, 1);
    assert_eq!(cpu.refresh(&words[0], 1, &generations[1], &mut tlb), Ok(()));
    assert_eq!(tlb.0, 1);
    counter.bump(&mut slots[1], &generations[1]).unwrap();
    assert_eq!(cpu.refresh(&words[0], 1, &generations[1], &mut tlb), Ok(()));
    assert_eq!(tlb.0, 2);
}

#[test]
fn a_dispatch_refuses_a_free_identifier() {
    let Parts {
        words,
        mut dispatchers,
        generations,
        ..
    } = crate::new(1, 2);
    let mut tlb = Flushes::default();
    let refused = dispatchers[0].dispatch(&words[0], 1, &generations[1], &mut tlb);
    assert_eq!(refused, Err(Closed));
    assert_eq!(tlb.0, 0);
}

#[test]
fn a_purge_flushes_everything() {
    let Parts {
        shootdown,
        words,
        mut dispatchers,
        ..
    } = crate::new(1, 1);
    let mut tlb = Flushes::default();
    dispatchers[0].purge(&shootdown, &words[0], &mut tlb);
    assert_eq!((tlb.0, tlb.1), (0, 1));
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
    let Parts {
        mut counter,
        words,
        mut dispatchers,
        mut slots,
        generations,
        ..
    } = crate::new(2, 1);
    counter.create(&mut slots[0], &generations[0]).unwrap();
    let mut tlb = Flushes::default();
    let dispatched = dispatchers[1].dispatch(&words[1], 0, &generations[0], &mut tlb);
    assert_eq!(dispatched, Ok(()));
    counter.bump(&mut slots[0], &generations[0]).unwrap();
    let kick = Refresh {
        cpu: RefCell::new(&mut dispatchers[1]),
        words: &words[1],
        generation: &generations[0],
        tlb: RefCell::new(tlb),
        kicks: Cell::new(0),
    };
    slots[0].wait(&words, &kick);
    assert_eq!(kick.kicks.get(), 1);
    assert_eq!(kick.tlb.borrow().0, 2);
}

/// hv's heap never frees, so a vector that grew while the protocol started would leave its
/// smaller buffers behind: each one starts with room for exactly what it holds.
#[test]
fn the_protocol_starts_with_vectors_of_their_final_size() {
    let Parts {
        words,
        dispatchers,
        slots,
        generations,
        ..
    } = crate::new(3, 5);
    assert_eq!((words.capacity(), dispatchers.capacity()), (3, 3));
    assert_eq!((slots.capacity(), generations.capacity()), (5, 5));
    for cpu in &dispatchers {
        assert_eq!(cpu.flushed.capacity(), 5);
    }
}

/// hv runs on at most 64 CPUs (hv's `MAX_CPUS`).
const MAX_CPUS: usize = 64;

/// Each partition identifier costs hv's heap a slot, a generation word, and a flushed generation
/// on each CPU: at most 768 bytes on hv's most CPUs. That fits the 1 KiB of each partition's
/// boot-pool bytes (hv-abi's `PARTITION_BYTES`) that hv-vp's tests leave beside the VP directory
/// and port, for this protocol and the partition table.
#[test]
fn an_identifier_takes_at_most_768_bytes_on_hvs_most_cpus() {
    let ids = 5;
    let Parts {
        dispatchers,
        slots,
        generations,
        ..
    } = crate::new(MAX_CPUS, ids as u16);
    let flushed: usize = dispatchers
        .iter()
        .map(|cpu| cpu.flushed.capacity() * size_of::<u64>())
        .sum();
    let bytes = flushed
        + slots.capacity() * size_of::<Slot>()
        + generations.capacity() * size_of::<Generation>();
    assert!(bytes <= ids * 768, "{bytes} bytes for {ids} identifiers");
}
