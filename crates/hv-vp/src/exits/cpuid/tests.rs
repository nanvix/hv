// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_partition::ports::vps::CpuidEntry;

use super::lookup;
use crate::record::{CPUID_ENTRIES, CpuidTable};

/// An entry for `leaf`, for `subleaf` if some, else for every subleaf, whose EAX is `eax`.
fn entry(leaf: u32, subleaf: Option<u32>, eax: u32) -> CpuidEntry {
    CpuidEntry {
        leaf,
        subleaf: subleaf.unwrap_or(0),
        significant: subleaf.is_some(),
        result: [eax, 0, 0, 0],
    }
}

/// A table that starts with `entries`.
fn table(entries: &[CpuidEntry]) -> CpuidTable {
    let mut t = [entry(0, None, 0x99); CPUID_ENTRIES];
    t[..entries.len()].copy_from_slice(entries);
    t
}

#[test]
fn the_entry_for_the_subleaf_wins_over_the_leaf_s() {
    let t = table(&[
        entry(7, None, 1),
        entry(7, Some(0), 2),
        entry(7, Some(1), 3),
    ]);
    assert_eq!(lookup(&t, 3, 7, 0)[0], 2);
    assert_eq!(lookup(&t, 3, 7, 1)[0], 3);
    assert_eq!(
        lookup(&t, 3, 7, 2)[0],
        1,
        "the leaf's entry covers its other subleaves"
    );
}

#[test]
fn a_later_entry_for_a_key_replaces_an_earlier_one() {
    let t = table(&[
        entry(1, None, 1),
        entry(0xd, Some(0), 3),
        entry(1, None, 2),
        entry(0xd, Some(0), 4),
    ]);
    assert_eq!(lookup(&t, 4, 1, 5)[0], 2);
    assert_eq!(lookup(&t, 4, 0xd, 0)[0], 4);
}

#[test]
fn a_silent_table_gives_zeros_and_entries_past_its_length_dont_count() {
    let t = table(&[entry(1, None, 1), entry(2, None, 2)]);
    assert_eq!(lookup(&t, 2, 3, 0), [0; 4]);
    assert_eq!(lookup(&t, 1, 2, 0), [0; 4]);
    assert_eq!(lookup(&t, 2, 2, 0)[0], 2);
    assert_eq!(lookup(&t, 2, 0, 0), [0; 4], "the filler past the length");
}
