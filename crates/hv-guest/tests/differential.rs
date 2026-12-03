// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Differential tests of hv-guest against an independent reference model, on random guests.

mod reference;

use std::collections::BTreeMap;

use hv_guest::fetch::{MAX_INSTRUCTION_LEN, fetch};
use hv_guest::translate::translate;
use hv_guest::translation::Fault;
use reference::scenario::{SplitMix, scenario};
use reference::{Guest, Outcome};

const CASES: u64 = 500_000;

fn outcome(r: Result<u64, Fault>) -> Outcome {
    match r {
        Ok(gpa) => Outcome::Gpa(gpa),
        Err(Fault::NotPresent) => Outcome::NotPresent,
        Err(Fault::ReservedBit) => Outcome::Reserved,
        Err(Fault::NonCanonical) => Outcome::NonCanonical,
        Err(Fault::Denied) => Outcome::Denied,
        Err(Fault::Unreadable(gpa)) => Outcome::Unreadable(gpa),
    }
}

/// The name of an outcome's kind, to check that the random guests reach each kind.
fn kind(o: Outcome) -> &'static str {
    match o {
        Outcome::Gpa(_) => "translated",
        Outcome::NotPresent => "not present",
        Outcome::Reserved => "reserved bit",
        Outcome::NonCanonical => "non-canonical",
        Outcome::Denied => "denied",
        Outcome::Unreadable(_) => "unreadable",
    }
}

#[test]
fn translations_match_the_reference_model() {
    let mut rng = SplitMix(0x6875_6573_7400_0001);
    let mut kinds = BTreeMap::new();
    for case in 0..CASES {
        let s = scenario(&mut rng);
        let read = |gpa| s.world.word(gpa);
        let guest = Guest {
            read: &read,
            features: s.features,
            regs: s.regs,
        };
        let expected = guest.translate(s.la, s.access);
        let actual = outcome(translate(&s.world, &s.features, &s.regs, s.la, &s.access));
        assert_eq!(actual, expected, "case {case}: {s:?}");
        *kinds.entry(kind(expected)).or_insert(0) += 1;
    }
    assert_eq!(kinds.len(), 6, "every outcome occurs: {kinds:?}");
    assert!(
        kinds.values().all(|&n| n >= CASES / 200),
        "each outcome is common: {kinds:?}"
    );
}

#[test]
fn fetches_match_the_reference_model() {
    let mut rng = SplitMix(0x6875_6573_7400_0002);
    let mut lengths = [0u64; MAX_INSTRUCTION_LEN + 1];
    for case in 0..CASES {
        let s = scenario(&mut rng);
        let read = |gpa| s.world.word(gpa);
        let guest = Guest {
            read: &read,
            features: s.features,
            regs: s.regs,
        };
        let expected = guest.fetch(&s.cs, s.rip, s.cpl3);
        let actual = fetch(&s.world, &s.features, &s.regs, &s.cs, s.rip, s.cpl3);
        assert_eq!(
            &actual.bytes[..actual.len],
            &expected[..],
            "case {case}: {s:?}"
        );
        assert!(
            actual.bytes[actual.len..].iter().all(|&b| b == 0),
            "case {case}"
        );
        lengths[actual.len] += 1;
    }
    assert!(
        lengths[0] > 0 && lengths[MAX_INSTRUCTION_LEN] > 0,
        "{lengths:?}"
    );
    assert!(
        lengths[1..MAX_INSTRUCTION_LEN].iter().sum::<u64>() > 0,
        "{lengths:?}"
    );
}
