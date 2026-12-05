// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

/// The bridge's registers as OVMF sets them on QEMU's q35: the ACPI base at 600h, enabled, and the
/// root complex's register block at FED1C000h, enabled.
const PMBASE_600: u32 = 0x601;
const ACPI_ON: u32 = 0x80;
const RCBA_ON: u32 = 0xfed1_c001;

#[test]
fn locates_the_ich9_tco_from_the_bridges_registers() {
    let location = Location {
        base: 0x660,
        gcs: 0xfed1_f410,
    };
    assert_eq!(locate(LPC_IDS, PMBASE_600, ACPI_ON, RCBA_ON), Ok(location));
    let other = 0x7000_8086;
    assert_eq!(
        locate(other, PMBASE_600, ACPI_ON, RCBA_ON),
        Err(Missing::Bridge(other))
    );
    for (pmbase, acpi_cntl) in [(PMBASE_600, 0), (0x1, ACPI_ON)] {
        let located = locate(LPC_IDS, pmbase, acpi_cntl, RCBA_ON);
        assert_eq!(located, Err(Missing::AcpiBase));
    }
    for rcba in [0xfed1_c000, 0x1] {
        let located = locate(LPC_IDS, PMBASE_600, ACPI_ON, rcba);
        assert_eq!(located, Err(Missing::RootComplex));
    }
}
