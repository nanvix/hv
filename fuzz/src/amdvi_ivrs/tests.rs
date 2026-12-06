// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;
use std::path::Path;
use std::slice;

use hv_iommu::amdvi::ivrs::{Refusal, take};

use super::{
    ACPI_HID, END_OF_RANGE, IDENTITY_END, IVHD_11H, IVHD_40H, SELECT, START_OF_RANGE, entry, ivhd,
    ivrs, model, run, seeds, whole_entries,
};

/// The DeviceIDs whose SysMgt isn't 0, with it.
fn covered(sysmgt: &[u8]) -> Vec<(u16, u8)> {
    (0..=u16::MAX)
        .filter(|&d| sysmgt[usize::from(d)] != 0)
        .map(|d| (d, sysmgt[usize::from(d)]))
        .collect()
}

/// Every seed runs, and the model agrees with hv on each: hv takes the tables of hv-iommu's tests
/// with the SysMgt that they expect, and refuses each range with its refusal.
#[test]
fn the_model_agrees_with_hv_on_the_seeds() {
    let seeds = seeds();
    for (name, table) in &seeds {
        run(table);
        let refusal = take(Some(table), IDENTITY_END).err();
        assert_eq!(model(table).map(Result::err), Some(refusal), "{name}");
    }
    let table = |name| &seeds.iter().find(|(n, _)| *n == name).unwrap().1;
    let sysmgt = |name| covered(&take(Some(table(name)), IDENTITY_END).unwrap().sysmgt);
    let mut expected: Vec<(u16, u8)> = vec![
        (0x10, 3),
        (0xa0, 1),
        (0x100, 2),
        (0x101, 2),
        (0x102, 2),
        (0x103, 2),
        (0x200, 3),
        (0x210, 3),
        (0x300, 1),
        (0x400, 1),
        (0x401, 1),
        (0x500, 1),
        (0x600, 2),
    ];
    expected.extend((0x800..=0x8ff).map(|d| (d, 1)));
    expected.sort_unstable();
    assert_eq!(sysmgt("linux-coverage"), expected);
    assert_eq!(sysmgt("acpi-hid"), [(0x700, 2)]);
    assert_eq!(sysmgt("all").len(), 0x1_0000);
    let mut two: Vec<(u16, u8)> = (0x4000..=0x40ff).map(|d| (d, 3)).collect();
    two.insert(0, (0x20, 1));
    assert_eq!(sysmgt("two-iommus"), two);
    let refused = |name| take(Some(table(name)), IDENTITY_END).err();
    assert_eq!(
        [
            refused("range-unopened"),
            refused("range-backwards"),
            refused("range-nested"),
            refused("range-unclosed"),
        ],
        [
            Some(Refusal::RangeUnopened { last: 0x10 }),
            Some(Refusal::RangeBackwards {
                first: 0x10,
                last: 0xf,
            }),
            Some(Refusal::RangeNested {
                first: 0x10,
                next: 0x20,
            }),
            Some(Refusal::RangeUnclosed { first: 0x10 }),
        ]
    );
}

/// Raw device entries reach `sysmgt::of` as the target wraps them: their longest prefix of whole
/// entries, without a partial or unknown entry after it, in IVHDs that hv takes, which count
/// ACPI_HID only in the type-40h one.
#[test]
fn wraps_raw_entries_in_both_ivhd_types() {
    let entries = [
        entry(SELECT, 0x10, 1),
        entry(START_OF_RANGE, 0x100, 2),
        entry(END_OF_RANGE, 0x101, 0),
        entry(ACPI_HID, 0x700, 3),
        vec![0; 18],
    ]
    .concat();
    for tail in [&[SELECT, 0x20][..], &[0x80, 0, 0, 0], &[ACPI_HID, 0, 0, 0]] {
        let data = [&entries[..], tail].concat();
        assert_eq!(whole_entries(&data), &entries[..]);
        run(&data);
    }
    let sysmgt = |kind| {
        let table = ivrs(&[ivhd(kind, 2, slice::from_ref(&entries))]);
        covered(&take(Some(&table), IDENTITY_END).unwrap().sysmgt)
    };
    let base: [(u16, u8); 3] = [(0x10, 1), (0x100, 2), (0x101, 2)];
    assert_eq!(sysmgt(IVHD_11H), base);
    assert_eq!(sysmgt(IVHD_40H), [&base[..], &[(0x700, 3)]].concat());
}

#[test]
fn the_seed_corpus_is_up_to_date() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("corpus/amdvi-ivrs");
    for (name, table) in seeds() {
        assert_eq!(
            fs::read(dir.join(name)).ok(),
            Some(table),
            "corpus/amdvi-ivrs/{name} is stale: `cargo run --manifest-path fuzz/Cargo.toml \
             --no-default-features --example seeds` writes it"
        );
    }
}
