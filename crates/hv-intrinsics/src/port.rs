// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Port I/O: `in` and `out` (SDM Vol. 1 §20.4).
//!
//! The accesses aren't `nomem`, so the compiler doesn't move memory accesses across them: a device
//! may read memory that hv wrote before the access.
//!
//! The wrappers are in [`crate::hardware`], with every other privileged instruction's, as
//! `read_port_u8` and so on.

use vstd::prelude::*;

pub use crate::hardware::{
    read_port_u8 as read_u8, read_port_u16 as read_u16, read_port_u32 as read_u32,
    write_port_u8 as write_u8, write_port_u16 as write_u16, write_port_u32 as write_u32,
};

verus! {

/// An access of `size` bytes at I/O port `port` reaches a port of PCI's configuration mechanism:
/// CONFIG_ADDRESS (CF8H to CFBH) or CONFIG_DATA (CFCH to CFFH). A write there may reconfigure a
/// device or an IOMMU, by turning on a device's bus mastering or moving its BARs, for instance,
/// after which the device may write a frame of hv's guests' tables or a VMCB of hv's, which the
/// model of the hardware takes it that no device does (docs/TRUSTED.md, "The machine"). So
/// verified code doesn't write there (`write_u8`, `write_u16`, and `write_u32`, and hv-console's
/// serial driver), and the glue that does is listed with that premise.
pub open spec fn touches_config(port: u16, size: int) -> bool {
    port < 0xd00 && 0xcf8 < port + size
}

} // verus!
