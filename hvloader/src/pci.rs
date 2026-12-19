// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! PCI configuration space on bus 0, through the legacy configuration ports, as hv reads it.

use hv_boot::locks::{CONFIG_ADDRESS, CONFIG_DATA};
use hv_intrinsics::port;
use uefi::boot::{self, Tpl};

/// The configuration address of the doubleword at `offset` of bus 0's `device`, `function`.
pub fn address(device: u8, function: u8, offset: u8) -> u32 {
    0x8000_0000
        | u32::from(device & 0x1f) << 11
        | u32::from(function & 0x7) << 8
        | u32::from(offset & 0xfc)
}

/// The doubleword at the configuration address `address`.
pub fn read(address: u32) -> u32 {
    // SAFETY: no event's notification runs at TPL_NOTIFY, the highest level that UEFI leaves to
    // applications, so none uses the ports between the writes and the read; the guard restores the
    // TPL. CONFIG_ADDRESS selects a register, which a read of CONFIG_DATA doesn't change, and then
    // gets its earlier value back, as EDK II's PciCf8Lib leaves it for the firmware.
    unsafe {
        let _tpl = boot::raise_tpl(Tpl::NOTIFY);
        let selected = port::read_u32(CONFIG_ADDRESS);
        port::write_u32(CONFIG_ADDRESS, address);
        let value = port::read_u32(CONFIG_DATA);
        port::write_u32(CONFIG_ADDRESS, selected);
        value
    }
}
