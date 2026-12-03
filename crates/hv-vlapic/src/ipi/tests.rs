// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::Ghost;

use super::{Delivery, Dest, delivery_mode, resolve};
use crate::vectors::VectorSet;

/// A VP with x2APIC and xAPIC ID `id`, flat logical ID `1 << id`, and software enable `enabled`.
fn vp(id: u32, enabled: bool) -> Option<Dest> {
    let ldr = 1 << (24 + id);
    Some(Dest {
        x2apic_id: id,
        xapic_id: id as u8,
        ldr,
        dfr: 0xffff_ffff,
        enabled,
    })
}

/// The VPs below 4 that receive the IPI, and those that it addresses, as bit masks.
fn run(vps: &[Option<Dest>], s: usize, icr: u64, x2apic: bool) -> (u8, u8) {
    let (addressed, received) = resolve(vps, s, icr, x2apic, Ghost::assume_new());
    let mask = |set: &VectorSet| {
        (0..4u8)
            .filter(|&v| set.contains(v))
            .fold(0, |m, v| m | 1 << v)
    };
    (mask(&received), mask(&addressed))
}

#[test]
fn x2apic_receivers() {
    assert_eq!(delivery_mode(0x100, true), None);
    assert_eq!(delivery_mode(0x4fe, true), Some(Delivery::Nmi));
    // VP 2 doesn't exist. Physical, broadcast, all but the sender, and logical IDs 1 and 3.
    let vps = [vp(0, true), vp(1, true), None, vp(3, true)];
    assert_eq!(run(&vps, 0, 3 << 32 | 0x40, true).0, 0b1000);
    assert_eq!(run(&vps, 0, 0xffff_ffff << 32 | 0x40, true).0, 0b1011);
    assert_eq!(run(&vps, 0, 3 << 18 | 0x40, true).0, 0b1010);
    assert_eq!(run(&vps, 0, 0b1010 << 32 | 0x840, true).0, 0b1010);
}

#[test]
fn xapic_lowest_priority() {
    assert_eq!(delivery_mode(0x100, false), Some(Delivery::LowestPriority));
    // Flat logical IDs 0 and 3: a fixed IPI reaches both, a lowest-priority one the
    // software-enabled one, or else the lowest-index one.
    let vps = [vp(0, false), vp(1, true), None, vp(3, true)];
    assert_eq!(run(&vps, 1, 0x09 << 56 | 0x840, false), (0b1001, 0b1001));
    assert_eq!(run(&vps, 1, 0x09 << 56 | 0x940, false), (0b1000, 0b1001));
    assert_eq!(run(&vps, 1, 0x01 << 56 | 0x940, false), (0b0001, 0b0001));
}
