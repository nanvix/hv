// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The hv-ctl device (docs/architecture/hv-ctl.md): the virtual PCI function through which hv
//! interrupts the root, with MSI-X messages whose vectors `hvdrv` allocates. `hvdrv` binds it by
//! [`CLASS`], [`VENDOR_ID`], and [`DEVICE_ID`].
//!
//! The vendor and device IDs are provisional until the owner allocates them, which must happen
//! before any release.

/// The vendor ID: Microsoft's.
pub const VENDOR_ID: u16 = 0x1414;
/// The device ID, provisional: "hv".
pub const DEVICE_ID: u16 = 0x6876;
/// The revision, which hv bumps when the device's contract changes incompatibly.
pub const REVISION: u8 = 0x01;
/// The class code: a generic system peripheral, other (base class 08h, subclass 80h, interface
/// 00h), so that no driver but `hvdrv` binds it.
pub const CLASS: u32 = 0x08_8000;
/// BAR0's size in bytes: the MSI-X table's page, then the pending bit array's.
pub const BAR0_SIZE: u64 = 0x2000;
/// Where the MSI-X table starts in BAR0.
pub const TABLE_OFFSET: u32 = 0;
/// Where the pending bit array starts in BAR0, the page after the table's.
pub const PBA_OFFSET: u32 = 0x1000;
/// The most MSI-X entries: one for each root CPU, whose x2APIC IDs are all below 255.
pub const MAX_ENTRIES: u16 = 255;
