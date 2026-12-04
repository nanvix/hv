// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::table::{INTEL, LOCKS, known};
use super::{Name, closed, config_address, first_open};

/// What a platform whose firmware closed every lock reads, in [`LOCKS`]'s order: MSR_BIOS_DONE
/// with IA_UNTRUSTED on every thread, SMRR valid over 8 MiB, then each lock bit set.
const LOCKED: [Option<u64>; 12] = [
    Some(0x3),
    Some(0xff80_0800),
    Some(0x01c1),
    Some(0x4),
    Some(0x0040_0001),
    Some(0x31),
    Some(0x0000_0001),
    Some(0x8000_0001),
    Some(0x7c00_0001),
    Some(0x7b80_0001),
    Some(0x7b00_0001),
    Some(0x7c00_0001),
];

/// [`LOCKED`], with the value at `index` replaced by `value`.
fn locked_but(index: usize, value: Option<u64>) -> [Option<u64>; 12] {
    let mut values = LOCKED;
    values[index] = value;
    values
}

/// The index of `name`'s lock in [`LOCKS`].
fn index(name: Name) -> usize {
    LOCKS.iter().position(|lock| lock.name == name).unwrap()
}

#[test]
fn addresses_the_host_bridges_doublewords() {
    assert_eq!(config_address(0), 0x8000_0000);
    assert_eq!(config_address(0xbc), 0x8000_00bc);
    assert_eq!(config_address(0x8a), 0x8000_0088);
}

#[test]
fn closes_a_lock_only_with_all_its_bits() {
    let (bios_done, tolud) = (&LOCKS[index(Name::BiosDone)], &LOCKS[index(Name::Tolud)]);
    assert!(closed(bios_done, Some(0x3)));
    // IA_UNTRUSTED on this thread, but not on every thread of the package.
    assert!(!closed(bios_done, Some(0x1)));
    assert!(closed(tolud, Some(0x7c00_0001)));
    assert!(!closed(tolud, Some(0x7c00_0000)));
}

#[test]
fn closes_a_lock_with_any_bits_only_with_one_of_them() {
    // SMRR's mask must be valid and cover some range.
    let smrr = &LOCKS[index(Name::SmrrPhysMask)];
    assert!(closed(smrr, Some(0xff80_0800)));
    assert!(!closed(smrr, Some(0xff80_0000)));
    assert!(!closed(smrr, Some(0x0000_0800)));
}

#[test]
fn a_register_that_reads_0_or_not_at_all_leaves_its_lock_open() {
    for lock in &LOCKS {
        assert!(!closed(lock, Some(0)), "{:?}", lock.name);
        assert!(!closed(lock, None), "{:?}", lock.name);
    }
}

#[test]
fn finds_the_first_open_lock() {
    assert_eq!(first_open(&LOCKS, &LOCKED), None);
    assert_eq!(first_open(&LOCKS, &[Some(0); 12]), Some(0));
    for (name, value) in [
        // MSR_BIOS_DONE on a processor that doesn't have it.
        (Name::BiosDone, None),
        (Name::BiosDone, Some(0x1)),
        (Name::SmrrPhysMask, Some(0xff80_0000)),
        // PAVP off, which the datasheets say needs no lock, but hv requires it all the same.
        (Name::Pavpc, Some(0x0)),
        (Name::Pam0, Some(0x30)),
        (Name::Tolud, Some(0x7c00_0000)),
    ] {
        let at = index(name);
        assert_eq!(
            first_open(&LOCKS, &locked_but(at, value)),
            Some(at),
            "{name:?}"
        );
    }
    assert_eq!(first_open(&[], &[]), None);
}

#[test]
fn knows_the_host_bridges_of_the_datasheets_families() {
    for device in [0x9a14, 0x4610, 0x4660, 0x4641, 0xa700, 0xa740] {
        assert!(known(INTEL, device), "{device:#x}");
    }
    // QEMU's q35; a 12th generation U line, whose volume 2 hv's table doesn't follow; and a listed
    // device ID of another vendor.
    assert!(!known(INTEL, 0x29c0));
    assert!(!known(INTEL, 0x4601));
    assert!(!known(0x1022, 0x4610));
}
