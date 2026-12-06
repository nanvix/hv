// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The platform's watchdog, the chipset's TCO timer, which `[ladder]` has hvloader arm right before
//! hand-over (docs/bare-metal.md, "Unattended runs"). hvloader knows the TCO of the ICH9 LPC
//! bridge, QEMU's q35's (Intel's ICH9 datasheet, 316972, §13.1 and §13.9 to §13.10):
//! - its registers are at TCOBASE, 60h past the bridge's ACPI base address (PMBASE);
//! - GCS's NO_REBOOT bit, in the root complex's register block (RCBA), keeps it from resetting the
//!   machine;
//! - its timer counts down in ticks of 0.6 seconds. When it runs out a second time without a
//!   reload, the chipset sets TCO2_STS's SECOND_TO_STS, which the next boot reads, and resets the
//!   machine unless NO_REBOOT is set. So SECOND_TO_STS shows a second timeout since something last
//!   cleared it, not by itself a reset: firmware may leave the timer running with NO_REBOOT set.

#[cfg(test)]
mod tests;

/// The LPC bridge's device on bus 0, function 0, and its IDs: vendor 8086h, device 2918h.
pub const LPC_DEVICE: u8 = 31;
pub const LPC_IDS: u32 = 0x2918_8086;

/// The bridge's configuration registers that locate the TCO: PMBASE, with the ACPI base address in
/// bits 15:7; ACPI_CNTL, whose ACPI_EN enables that range; and RCBA, with the root complex's
/// register block's base in bits 31:14, and its enable bit.
pub const PMBASE: u8 = 0x40;
pub const ACPI_CNTL: u8 = 0x44;
pub const RCBA: u8 = 0xf0;
const ACPI_EN: u32 = 1 << 7;
const RCBA_EN: u32 = 1 << 0;

/// GCS's offset in the root complex's register block, and its NO_REBOOT bit.
const GCS: u64 = 0x3410;
pub const NO_REBOOT: u32 = 1 << 5;

/// TCOBASE's offset from the ACPI base address, then the TCO's 16-bit registers, by their offsets
/// from TCOBASE.
const TCOBASE: u16 = 0x60;
pub const TCO_RLD: u16 = 0x00;
pub const TCO1_STS: u16 = 0x04;
pub const TCO2_STS: u16 = 0x06;
pub const TCO1_CNT: u16 = 0x08;
pub const TCO_TMR: u16 = 0x12;

/// TCO1_STS's TIMEOUT, the first countdown's end; TCO2_STS's SECOND_TO_STS, the second's since
/// something last cleared the bit, which resets the machine unless NO_REBOOT is set, and BOOT_STS;
/// and TCO1_CNT's TMR_HLT, which halts the timer. Writing a status bit with 1 clears it.
pub const TIMEOUT: u16 = 1 << 3;
pub const SECOND_TO_STS: u16 = 1 << 1;
pub const BOOT_STS: u16 = 1 << 2;
pub const TMR_HLT: u16 = 1 << 11;

/// TCO_TMR's ticks to count down from, of which the timer takes 2 to 1023.
pub const TMR_TICKS: u16 = 0x3ff;
/// The fewest ticks that the timer takes.
pub const MIN_TICKS: u16 = 2;

/// The most seconds that the timer runs before it resets the machine: two countdowns of 1023 ticks
/// of 0.6 seconds.
pub const MAX_SECONDS: u16 = 1227;

/// Where the TCO is: its registers' I/O base, TCOBASE, and GCS's physical address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Location {
    pub base: u16,
    pub gcs: u64,
}

/// Why hvloader finds no TCO that it knows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Missing {
    /// Bus 0's device 31 isn't the ICH9 LPC bridge: its IDs, vendor in the low half.
    Bridge(u32),
    /// The bridge's ACPI base address is disabled, or 0.
    AcpiBase,
    /// The root complex's register block is disabled, or at 0.
    RootComplex,
}

/// Where the TCO is, from the LPC bridge's IDs and its PMBASE, ACPI_CNTL, and RCBA registers.
pub fn locate(ids: u32, pmbase: u32, acpi_cntl: u32, rcba: u32) -> Result<Location, Missing> {
    if ids != LPC_IDS {
        return Err(Missing::Bridge(ids));
    }
    let acpi = (pmbase & 0xff80) as u16;
    if acpi_cntl & ACPI_EN == 0 || acpi == 0 {
        return Err(Missing::AcpiBase);
    }
    let block = u64::from(rcba & 0xffff_c000);
    if rcba & RCBA_EN == 0 || block == 0 {
        return Err(Missing::RootComplex);
    }
    Ok(Location {
        base: acpi + TCOBASE,
        gcs: block + GCS,
    })
}

/// The ticks that the timer counts down from, so that it resets the machine about `seconds` after
/// it starts, at its second countdown's end; `None` past [`MAX_SECONDS`].
pub fn ticks(seconds: u16) -> Option<u16> {
    // Two countdowns of 0.6 seconds a tick take 1.2 seconds a tick.
    let ticks = (u32::from(seconds) * 5)
        .div_ceil(6)
        .max(u32::from(MIN_TICKS));
    (ticks <= u32::from(TMR_TICKS)).then_some(ticks as u16)
}
