// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`MemoryType`]'s associated constants.
use vstd::prelude::*;

use super::MemoryType;

verus! {

pub const RESERVED: MemoryType = MemoryType(0);

pub const LOADER_CODE: MemoryType = MemoryType(1);

pub const LOADER_DATA: MemoryType = MemoryType(2);

pub const BOOT_SERVICES_CODE: MemoryType = MemoryType(3);

pub const BOOT_SERVICES_DATA: MemoryType = MemoryType(4);

pub const RUNTIME_SERVICES_CODE: MemoryType = MemoryType(5);

pub const RUNTIME_SERVICES_DATA: MemoryType = MemoryType(6);

pub const CONVENTIONAL: MemoryType = MemoryType(7);

pub const UNUSABLE: MemoryType = MemoryType(8);

pub const ACPI_RECLAIM: MemoryType = MemoryType(9);

pub const ACPI_NVS: MemoryType = MemoryType(10);

pub const MMIO: MemoryType = MemoryType(11);

pub const MMIO_PORT_SPACE: MemoryType = MemoryType(12);

pub const PAL_CODE: MemoryType = MemoryType(13);

pub const PERSISTENT: MemoryType = MemoryType(14);

pub const UNACCEPTED: MemoryType = MemoryType(15);

} // verus!

const _: () = {
    assert!(RESERVED.0 == MemoryType::RESERVED.0);
    assert!(LOADER_CODE.0 == MemoryType::LOADER_CODE.0);
    assert!(LOADER_DATA.0 == MemoryType::LOADER_DATA.0);
    assert!(BOOT_SERVICES_CODE.0 == MemoryType::BOOT_SERVICES_CODE.0);
    assert!(BOOT_SERVICES_DATA.0 == MemoryType::BOOT_SERVICES_DATA.0);
    assert!(RUNTIME_SERVICES_CODE.0 == MemoryType::RUNTIME_SERVICES_CODE.0);
    assert!(RUNTIME_SERVICES_DATA.0 == MemoryType::RUNTIME_SERVICES_DATA.0);
    assert!(CONVENTIONAL.0 == MemoryType::CONVENTIONAL.0);
    assert!(UNUSABLE.0 == MemoryType::UNUSABLE.0);
    assert!(ACPI_RECLAIM.0 == MemoryType::ACPI_RECLAIM.0);
    assert!(ACPI_NVS.0 == MemoryType::ACPI_NVS.0);
    assert!(MMIO.0 == MemoryType::MMIO.0);
    assert!(MMIO_PORT_SPACE.0 == MemoryType::MMIO_PORT_SPACE.0);
    assert!(PAL_CODE.0 == MemoryType::PAL_CODE.0);
    assert!(PERSISTENT.0 == MemoryType::PERSISTENT.0);
    assert!(UNACCEPTED.0 == MemoryType::UNACCEPTED.0);
};
