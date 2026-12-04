// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

fn segment(base: u64, limit: u32, attributes: u16) -> u128 {
    base as u128 | (limit as u128) << 64 | (attributes as u128) << 112
}

#[test]
fn pending_interruptions_are_ones_that_vm_entry_can_inject() {
    let pending =
        |kind: u128, vector: u128, length: u128| 1 | kind << 1 | length << 5 | vector << 16;
    assert!(pending_interruption(0) && !pending_interruption(2));
    assert!(pending_interruption(pending(2, 2, 0)) && !pending_interruption(pending(2, 3, 0)));
    assert!(pending_interruption(pending(6, 3, 1)) && !pending_interruption(pending(6, 3, 0)));
    assert!(pending_interruption(pending(3, 14, 0) | 0x10 | 2 << 32));
    assert!(!pending_interruption(pending(3, 6, 0) | 0x10));
    assert!(!pending_interruption(pending(1, 32, 0)));
    assert!(!pending_interruption(pending(0, 32, 0) | 1 << 64));
}

#[test]
fn pending_exceptions_are_ones_that_hv_can_deliver() {
    let event = |vector: u128, parameter: u128| 1 | vector << 16 | parameter << 64;
    assert!(pending_exception(0));
    assert!(pending_exception(event(14, 0xdead_b000)) && pending_exception(event(1, 0x4000)));
    assert!(!pending_exception(event(6, 1)) && !pending_exception(event(2, 0)));
    assert!(pending_exception(event(13, 0) | 0x100 | 0x10 << 32));
    assert!(!pending_exception(event(6, 0) | 0x100));
}

#[test]
fn segments_are_checked_when_present() {
    let check = |value: u128, wide: bool| segment_register(value, wide, 48, Ghost::assume_new());
    assert!(check(segment(0, 0xffff_ffff, 0xa09b), false));
    assert!(!check(segment(0, 0xffff_ffff, 0x209b), false));
    assert!(!check(segment(0x1_0000_0000, 0xffff, 0x93), false));
    assert!(check(segment(0xffff_8000_0000_0000, 0xffff, 0x93), true));
    assert!(!check(segment(0x8000_0000_0000, 0xffff, 0x93), true));
    assert!(!check(segment(0, 0x67, 0x18b), true));
    assert!(check(segment(0x8000_0000_0000, 0x1234_5678, 0xf00), true));
    let gdtr = 0xffff_8000_0000_1000u128 << 64 | 0x7f << 48;
    assert!(table_register(gdtr, 48, Ghost::assume_new()));
    assert!(!table_register(gdtr | 1, 48, Ghost::assume_new()));
    assert!(!table_register(
        0x8000_0000_0000u128 << 64,
        48,
        Ghost::assume_new()
    ));
}

#[test]
fn addresses_are_canonical_for_their_width() {
    assert!(canonical(0x7fff_ffff_ffff, 48) && !canonical(0x8000_0000_0000, 48));
    assert!(canonical(0xffff_8000_0000_0000, 48));
    assert!(canonical(0xff_ffff_ffff_ffff, 57) && !canonical(0x100_0000_0000_0000, 57));
    assert!(canonical(u64::MAX, 1) && !canonical(1, 1));
    assert!(canonical(0x8000_0000_0000_0000, 65));
    assert!(below(0xf_ffff_ffff, 36) && !below(0x10_0000_0000, 36));
    assert!(below(u64::MAX, 64) && !below(1, 0));
}

#[test]
fn memory_types_are_checked_byte_by_byte() {
    assert!(memory_types(0x0007_0406_0007_0406, 8, true));
    assert!(!memory_types(0x0007_0406_0007_0406, 8, false));
    assert!(!memory_types(0x0007_0406_0007_0402, 8, true));
    assert!(memory_types(0x0206, 1, false));
}
