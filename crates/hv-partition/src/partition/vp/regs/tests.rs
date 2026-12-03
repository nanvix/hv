// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use alloc::vec::Vec;

use super::*;
use crate::partition::Phase;
use crate::ports::vps::mock::{Directory, INVALID};

const RAX: u32 = 0x0002_0000;
const RCX: u32 = 0x0002_0001;
const RDX: u32 = 0x0002_0002;

/// A directory with VP 0 of child 1, which is in setup.
fn directory() -> Directory {
    let mut d = Directory::default();
    d.phases.insert(1, Phase::Setup);
    d.run_pages.insert((1, 0), [0x30, 0x31]);
    d
}

/// The registers that VP 0 of child 1 holds, by name.
fn regs(d: &Directory) -> Vec<(u32, u128)> {
    match d.regs.get(&(1, 0)) {
        Some(regs) => regs.iter().map(|(&name, &value)| (name, value)).collect(),
        None => Vec::new(),
    }
}

#[test]
fn only_the_values_that_stay_are_checked_and_written() {
    let mut d = directory();
    // The double refuses to write INVALID.
    let pairs = [(RAX, INVALID), (RAX, 1), (RCX, 2)];
    let dirty = [(RCX, INVALID), (RDX, 3)];
    assert!(values_ok(&d, 1, 0, &pairs, &dirty, None));
    write(&mut d, 1, 0, &pairs, &dirty, None);
    assert_eq!(regs(&d), [(RAX, 1), (RCX, 2), (RDX, 3)]);
}

#[test]
fn each_value_that_stays_must_be_valid() {
    let d = directory();
    assert!(!values_ok(&d, 1, 0, &[(RAX, 1), (RAX, INVALID)], &[], None));
    assert!(!values_ok(&d, 1, 0, &[], &[(RDX, INVALID)], None));
    assert!(!values_ok(&d, 1, 0, &[], &[], Some(INVALID)));
    let pairs = [(INTERRUPT_STATE, 2)];
    assert!(values_ok(&d, 1, 0, &pairs, &[], Some(INVALID)));
}

#[test]
fn every_pair_must_be_valid_even_one_that_a_later_pair_replaces() {
    let d = directory();
    assert!(pairs_ok(&d, 1, 0, &[(RAX, 7), (RAX, 1)]));
    assert!(!pairs_ok(&d, 1, 0, &[(RAX, INVALID), (RAX, 1)]));
}

#[test]
fn every_taken_field_must_be_valid() {
    let d = directory();
    assert!(taken_ok(&d, 1, 0, &[(RAX, 1), (RDX, 3)], Some(2)));
    assert!(!taken_ok(&d, 1, 0, &[(RAX, 1), (RDX, INVALID)], None));
    assert!(!taken_ok(&d, 1, 0, &[(RAX, 1)], Some(INVALID)));
}

#[test]
fn the_interrupt_state_that_a_dirty_rip_takes_goes_below_the_input() {
    let mut d = directory();
    // The call handles the TSC itself.
    write(&mut d, 1, 0, &[(TSC, 5)], &[(RAX, 1)], Some(2));
    assert_eq!(regs(&d), [(INTERRUPT_STATE, 2), (RAX, 1)]);
    write(&mut d, 1, 0, &[(INTERRUPT_STATE, 1)], &[], Some(INVALID));
    assert_eq!(regs(&d), [(INTERRUPT_STATE, 1), (RAX, 1)]);
}
