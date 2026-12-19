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

#[test]
fn counts_ticks_that_end_the_second_countdown_after_the_seconds() {
    assert_eq!(ticks(600), Some(500));
    // 1.2 seconds a tick, rounded up, and at least 2 ticks.
    assert_eq!(ticks(7), Some(6));
    assert_eq!(ticks(1), Some(2));
    assert_eq!(ticks(MAX_SECONDS), Some(TMR_TICKS));
    assert_eq!(ticks(MAX_SECONDS + 1), None);
    assert_eq!(ticks(u16::MAX), None);
}
