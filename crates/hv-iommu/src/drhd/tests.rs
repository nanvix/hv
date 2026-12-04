// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

/// QEMU's one unit, as its DMAR lists it (docs/nested-probe.md): explicit device scopes, so
/// INCLUDE_PCI_ALL is clear.
const QEMU: Drhd = Drhd {
    base: 0xfed9_0000,
    segment: 0,
    flags: 0,
};

#[test]
fn accepts_a_catch_all_unit_and_qemus_unit_only_when_told_to() {
    let gfx = Drhd {
        base: 0xfed9_1000,
        ..QEMU
    };
    let rest = Drhd {
        flags: INCLUDE_PCI_ALL,
        ..QEMU
    };
    assert_eq!(check(&[gfx, rest], false), Ok(()));
    assert_eq!(check(&[QEMU], false), Err(Invalid::NoCatchAll));
    assert_eq!(check(&[gfx, QEMU], false), Err(Invalid::NoCatchAll));
    assert_eq!(check(&[QEMU], true), Ok(()));
}

#[test]
fn refuses_units_that_hv_cannot_drive() {
    let cases = [
        (&[][..], Invalid::NoUnit),
        (&[Drhd { segment: 1, ..QEMU }][..], Invalid::Segment),
        (&[Drhd { base: 0, ..QEMU }][..], Invalid::Base),
        (
            &[Drhd {
                base: 0xfed9_0800,
                ..QEMU
            }][..],
            Invalid::Base,
        ),
        (&[QEMU, QEMU][..], Invalid::Duplicate),
    ];
    for (units, invalid) in cases {
        assert_eq!(check(units, true), Err(invalid), "{units:x?}");
    }
}
