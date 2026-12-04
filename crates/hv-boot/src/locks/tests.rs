// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Lock, Name, Register, closed, config_address, family, first_open};

const TOLUD: Lock = Lock {
    name: Name::Tolud,
    register: Register::Config(0xbc),
    all: 1,
    any: 0,
    memory: true,
};

const SMRAMC: Lock = Lock {
    name: Name::Smramc,
    register: Register::Config(0x88),
    all: 1 << 4,
    any: 0,
    memory: false,
};

const SMRR: Lock = Lock {
    name: Name::SmrrPhysMask,
    register: Register::Msr(0x1f3),
    all: 1 << 11,
    any: 0xffff_f000,
    memory: false,
};

#[test]
fn addresses_the_host_bridges_doublewords() {
    assert_eq!(config_address(0), 0x8000_0000);
    assert_eq!(config_address(0xbc), 0x8000_00bc);
    assert_eq!(config_address(0x8a), 0x8000_0088);
}

#[test]
fn closes_a_lock_only_with_all_its_bits() {
    assert!(closed(&TOLUD, Some(0x7f80_0001), false));
    assert!(!closed(&TOLUD, Some(0x7f80_0000), false));
    assert!(closed(&SMRAMC, Some(0x1a), false));
    assert!(!closed(&SMRAMC, Some(0x0a), false));
}

#[test]
fn closes_a_lock_with_any_bits_only_with_one_of_them() {
    // SMRR's mask must be valid and cover some range.
    assert!(closed(&SMRR, Some(0xff80_0800), false));
    assert!(!closed(&SMRR, Some(0xff80_0000), false));
    assert!(!closed(&SMRR, Some(0x0000_0800), false));
}

#[test]
fn ia_untrusted_closes_only_the_memory_maps_locks() {
    assert!(closed(&TOLUD, Some(0), true));
    assert!(!closed(&SMRAMC, Some(0), true));
    assert!(!closed(&SMRR, Some(0), true));
}

#[test]
fn an_unreadable_register_leaves_its_lock_open() {
    assert!(!closed(&SMRR, None, false));
    assert!(!closed(&TOLUD, None, true));
    assert_eq!(first_open(&[TOLUD, SMRR], &[Some(1), None], false), Some(1));
}

#[test]
fn finds_the_first_open_lock() {
    let locks = [TOLUD, SMRAMC, SMRR];
    let all = [Some(1), Some(0x10), Some(0xff80_0800)];
    assert_eq!(first_open(&locks, &all, false), None);
    assert_eq!(first_open(&locks, &[Some(0); 3], false), Some(0));
    let smrr_open = [Some(1), Some(0x10), Some(0xff80_0000)];
    assert_eq!(first_open(&locks, &smrr_open, false), Some(2));
    let untrusted = [Some(0), Some(0x10), Some(0xff80_0800)];
    assert_eq!(first_open(&locks, &untrusted, true), None);
    let smramc_open = [Some(0), Some(0), Some(0xff80_0800)];
    assert_eq!(first_open(&locks, &smramc_open, true), Some(1));
    assert_eq!(first_open(&[], &[], false), None);
}

#[test]
fn knows_no_family_yet() {
    assert!(family(0x8086, 0x29c0).is_none());
}
