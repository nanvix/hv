// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::sdt::HEADER_LEN;
use crate::testing::{Memory, fix_checksum, table};

const RSDP: u64 = 0xe000;

/// An RSDP at `RSDP` whose XSDT lists `tables` in order, each at its address.
fn firmware(tables: Vec<(u64, Vec<u8>)>) -> Memory {
    let entries: Vec<u8> = tables.iter().flat_map(|(a, _)| a.to_le_bytes()).collect();
    let mut rsdp = [
        &b"RSD PTR \0HVTEST"[..],
        &[2],
        &[0; 4],
        &36u32.to_le_bytes(),
        &0x5000u64.to_le_bytes(),
        &[0; 4],
    ]
    .concat();
    fix_checksum(&mut rsdp[..20], 8);
    fix_checksum(&mut rsdp, 32);
    let mut memory = tables;
    memory.push((0x5000, table(b"XSDT", 1, &entries)));
    memory.push((RSDP, rsdp));
    Memory(memory)
}

/// A FADT, a MADT, an HPET, a DMAR, an IVRS, an MCFG with one allocation, and a WSMT, each of the
/// size that its parser takes.
fn listed() -> Vec<(u64, Vec<u8>)> {
    vec![
        (0x1000, table(b"FACP", 1, &[0; fadt::MIN_LEN - HEADER_LEN])),
        (
            0x2000,
            table(b"APIC", 1, &[0; madt::FIXED_LEN - HEADER_LEN]),
        ),
        (0x3000, table(b"HPET", 1, &[0; hpet::LEN - HEADER_LEN])),
        (0x4000, table(b"DMAR", 1, &[0; 12])),
        (
            0x6000,
            table(b"IVRS", 2, &[0; ivrs::FIXED_LEN - HEADER_LEN]),
        ),
        (
            0x7000,
            table(
                b"MCFG",
                1,
                &[0; mcfg::FIXED_LEN - HEADER_LEN + mcfg::ALLOCATION_LEN],
            ),
        ),
        (0xb000, wsmt(7)),
    ]
}

/// A WSMT with the protection flags `flags`.
fn wsmt(flags: u32) -> Vec<u8> {
    table(b"WSMT", 1, &flags.to_le_bytes())
}

#[test]
fn finds_and_parses_the_tables_that_hv_uses() {
    let memory = firmware(listed());
    let found = tables(&memory, RSDP).unwrap();
    assert_eq!(found.madt.header().signature, madt::SIGNATURE);
    assert_eq!(found.fadt, fadt::Fadt::parse(&memory.0[0].1).unwrap());
    assert!(found.hpet.is_some());
    assert_eq!(found.dmar, Some(&memory.0[3].1[..]));
    assert_eq!(found.ivrs, Some(&memory.0[4].1[..]));
    assert_eq!(found.mcfg, Some(&memory.0[5].1[..]));
    assert_eq!(found.wsmt, Some(Wsmt { flags: 7 }));
    let without = firmware(listed()[..2].to_vec());
    let found = tables(&without, RSDP).unwrap();
    assert!(found.hpet.is_none() && found.dmar.is_none() && found.ivrs.is_none());
    assert!(found.mcfg.is_none() && found.wsmt.is_none());
}

/// Where the firmware lists two MADTs, HPETs, or MCFGs, as some real machines' does, hv takes the
/// first of each.
#[test]
fn takes_the_first_where_real_firmware_lists_two() {
    let mut both = listed();
    // Without the IVRS, beside which hv takes only one MCFG.
    both.remove(4);
    let firsts = both.clone();
    for (i, address) in [(1, 0x8000), (2, 0x9000), (4, 0xa000)] {
        let mut second = firsts[i].1.clone();
        *second.last_mut().unwrap() ^= 1;
        fix_checksum(&mut second, 9);
        both.push((address, second));
    }
    let memory = firmware(both);
    let found = tables(&memory, RSDP).unwrap();
    let madt = madt::Madt::parse(&firsts[1].1).unwrap();
    assert_eq!(found.madt.flags(), madt.flags());
    assert_eq!(found.hpet, Some(hpet::Hpet::parse(&firsts[2].1).unwrap()));
    assert_eq!(found.mcfg, Some(&firsts[4].1[..]));
}

/// Where the firmware lists two WSMTs, as some real machines' does, hv takes the flags that both
/// have.
#[test]
fn takes_what_both_wsmts_promise() {
    for (first, second, both) in [(7, 7, 7), (7, 5, 5), (3, 7, 3), (6, 5, 4)] {
        let mut tables_listed = listed();
        tables_listed[6].1 = wsmt(first);
        tables_listed.push((0x8000, wsmt(second)));
        let memory = firmware(tables_listed);
        let found = tables(&memory, RSDP).unwrap();
        assert_eq!(found.wsmt, Some(Wsmt { flags: both }));
    }
}

/// The lookup fails as hv's boot does, and hv logs why.
#[test]
fn refuses_what_hv_refuses() {
    let mut corrupt = listed();
    corrupt[0].1[9] ^= 1;
    let mut short = listed();
    short[2].1 = table(b"HPET", 1, &[0; 8]);
    // The IVRS's lookup checks the tables that the root table lists after the DMAR: the IVRS, and,
    // where the firmware lists none, all of them.
    let mut corrupt_ivrs = listed();
    corrupt_ivrs[4].1[9] ^= 1;
    let mut after_dmar = listed();
    after_dmar[4].1 = table(b"SSDT", 2, &[]);
    after_dmar[4].1[9] ^= 1;
    // Where the firmware lists both, only the MCFG's lookup reaches the MCFG, listed after them.
    let mut corrupt_mcfg = listed();
    corrupt_mcfg[5].1[9] ^= 1;
    // The table at index `i` twice, first and last.
    let twice = |i: usize| {
        let mut tables = listed();
        tables.push((0x8000, tables[i].1.clone()));
        firmware(tables)
    };
    let cases = [
        (Memory(vec![]), Error::Address),
        (firmware(vec![listed()[0].clone()]), Error::NoMadt),
        (firmware(listed()[1..].to_vec()), Error::NoFadt),
        (twice(0), Error::SecondFadt),
        (twice(3), Error::SecondDmar),
        (twice(4), Error::SecondIvrs),
        (twice(5), Error::SecondMcfg),
        (firmware(corrupt), Error::Checksum),
        (firmware(short), Error::Length),
        (firmware(corrupt_ivrs), Error::Checksum),
        (firmware(after_dmar), Error::Checksum),
        (firmware(corrupt_mcfg), Error::Checksum),
    ];
    for (memory, error) in cases {
        assert_eq!(tables(&memory, RSDP).err(), Some(error));
    }
    let line = Refusal(Error::NoFadt).to_string();
    assert_eq!(
        line,
        "hv refuses to start: the firmware's ACPI tables: NoFadt"
    );
}
