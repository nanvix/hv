// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::caps::discover;
use crate::fixtures::NESTED;

/// A real-mode guest state with IA32_DEBUGCTL `debugctl` and activity state `activity`.
fn guest(debugctl: u64, activity: u32) -> hv_hwspec::vmx::guest::VmcsGuest {
    let caps = discover(&NESTED).unwrap();
    let mut g = vmcs::real_mode_guest(&caps, 0x8000, 0);
    g.debugctl = debugctl;
    g.activity = activity;
    g
}

#[test]
fn a_childs_run_that_sets_a_debugctl_bit_is_refused() {
    // LBR (bit 0) and BTF (bit 1).
    assert!(child_kept(&guest(0, 0), &guest(0, 0)));
    assert!(!child_kept(&guest(0, 0), &guest(2, 0)));
    assert!(!child_kept(&guest(1, 0), &guest(3, 0)));
    // Clearing a bit, or keeping one, is the child's own business.
    assert!(child_kept(&guest(3, 0), &guest(1, 0)));
    assert!(child_kept(&guest(3, 0), &guest(3, 0)));
}

#[test]
fn a_childs_run_that_halts_it_is_refused() {
    // Activity state 1 is HLT; 0 is active.
    assert!(!child_kept(&guest(0, 0), &guest(0, 1)));
    // A child that was halted may stay halted, or wake up.
    assert!(child_kept(&guest(0, 1), &guest(0, 1)));
    assert!(child_kept(&guest(0, 1), &guest(0, 0)));
}

#[test]
fn a_childs_run_that_shuts_it_down_is_refused() {
    // Activity state 2 is shutdown.
    assert!(!child_kept(&guest(0, 0), &guest(0, 2)));
    assert!(!child_kept(&guest(0, 1), &guest(0, 2)));
}

#[test]
fn a_childs_run_that_leaves_it_waiting_for_a_sipi_is_refused() {
    // Activity state 3 is wait-for-SIPI.
    assert!(!child_kept(&guest(0, 0), &guest(0, 3)));
    assert!(!child_kept(&guest(0, 1), &guest(0, 3)));
    // A child that was waiting may stay waiting, or start.
    assert!(child_kept(&guest(0, 3), &guest(0, 3)));
    assert!(child_kept(&guest(0, 3), &guest(0, 0)));
}
