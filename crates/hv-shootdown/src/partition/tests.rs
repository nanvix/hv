// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

/// The protocol with `ids` partition identifiers. Its CPU set is ghost, which plain builds erase,
/// so any value does here.
fn protocol(ids: u16) -> (Counter, alloc::vec::Vec<Slot>) {
    crate::new(Ghost::assume_new(), ids)
}

#[test]
fn new_partitions_take_the_next_generations() {
    let (mut counter, mut slots) = protocol(4);
    let first = counter.create(&mut slots[1]).unwrap();
    let second = counter.create(&mut slots[3]).unwrap();
    assert_eq!(first.load(), (1, false));
    assert_eq!(second.load(), (2, false));
}

#[test]
fn bumps_renew_the_generation_while_an_unmap_waits() {
    let (mut counter, mut slots) = protocol(2);
    let generation = counter.create(&mut slots[0]).unwrap();
    assert_eq!(counter.bump(&mut slots[0], &generation), Ok(2));
    assert_eq!(counter.bump(&mut slots[0], &generation), Ok(3));
    assert_eq!(generation.load(), (3, false));
}

#[test]
fn the_counter_stops_at_the_last_generation() {
    let (mut counter, mut slots) = protocol(2);
    let generation = counter.create(&mut slots[0]).unwrap();
    // Issuing every generation takes 2^48 bumps, so the test sets the counter's last one. That
    // leaves `wf`, which relates it to ghost state that plain builds erase, but the code that
    // runs is the code that a real exhaustion runs.
    counter.last = MAX_GENERATION;
    assert_eq!(counter.bump(&mut slots[0], &generation), Err(Exhausted));
    assert!(counter.create(&mut slots[1]).is_err());
    assert_eq!(generation.load(), (1, false));
}
