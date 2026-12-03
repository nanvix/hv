// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

use hv_partition::ports::vps::CpuidEntry;

use crate::record::CPUID_ENTRIES;

fn entry(leaf: u32, subleaf: u32, significant: bool, eax: u32) -> CpuidEntry {
    CpuidEntry {
        leaf,
        subleaf,
        significant,
        result: [eax, 0, 0, 0],
    }
}

/// A CPUID table whose first entries are `entries`.
fn table(entries: &[CpuidEntry]) -> CpuidTable {
    let mut t = [entry(0, 0, false, 0); CPUID_ENTRIES];
    t[..entries.len()].copy_from_slice(entries);
    t
}

#[test]
fn a_tables_result_is_its_last_entry_for_the_subleaf_or_else_for_every_subleaf() {
    let t = table(&[
        entry(0xd, 0, true, 0x7),
        entry(0xd, 9, false, 0x3),
        entry(0xd, 0, true, 0x207),
    ]);
    assert_eq!(table_result_of(&t, 3, 0xd, 0)[0], 0x207);
    assert_eq!(table_result_of(&t, 3, 0xd, 1)[0], 0x3);
    assert_eq!(table_result_of(&t, 2, 0xd, 0)[0], 0x7);
    assert_eq!(table_result_of(&t, 3, 7, 0), [0; 4]);
    // x87 and SSE always, and only the components that a child may enable.
    assert_eq!(table_features(&t, 3), 0x207);
    assert_eq!(table_features(&table(&[entry(0xd, 0, true, 0x18)]), 1), 3);
}

/// An XSAVE state of components `e`, which XRSTORS takes.
fn state(e: u64) -> Page {
    let mut s = [0; 4096];
    s[24..28].copy_from_slice(&0x1f80u32.to_le_bytes());
    s[512..520].copy_from_slice(&(e & 3).to_le_bytes());
    s[520..528].copy_from_slice(&(e | 1 << 63).to_le_bytes());
    s
}

#[test]
fn a_state_is_taken_only_as_a_compacted_area_of_the_vps_components() {
    let take = |s: &Page| takes(0x7, s, Ghost::assume_new());
    assert!(take(&state(0x7)));
    // Another format or other components.
    assert!(!take(&state(0x3)));
    let mut s = state(0x7);
    s[527] = 0;
    assert!(!take(&s));
    // XSTATE_BV with a component that the VP doesn't have.
    let mut s = state(0x7);
    s[512] = 0x8;
    assert!(!take(&s));
    // A reserved byte of the header, or a reserved bit of MXCSR.
    let mut s = state(0x7);
    s[575] = 1;
    assert!(!take(&s));
    let mut s = state(0x7);
    s[26] = 1;
    assert!(!take(&s));
}

#[test]
fn a_reset_area_holds_mxcsr_sse_and_the_compacted_format() {
    let area = reset_area(0xe7);
    assert_eq!(u32::from_le_bytes(area[24..28].try_into().unwrap()), 0x1f80);
    assert_eq!(area[512], 2);
    let xcomp = u64::from_le_bytes(area[520..528].try_into().unwrap());
    assert_eq!(xcomp, 0x8000_0000_0000_00e7);
    let others = area
        .iter()
        .enumerate()
        .filter(|&(k, _)| !(24..26).contains(&k) && k != 512 && !(520..528).contains(&k));
    assert!(others.clone().all(|(_, &byte)| byte == 0));
    assert_eq!(others.count(), 4096 - 11);
}
