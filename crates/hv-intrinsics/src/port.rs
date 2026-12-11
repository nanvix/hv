// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Port I/O: `in` and `out` (SDM Vol. 1 §20.4).
//!
//! The accesses aren't `nomem`, so the compiler doesn't move memory accesses across them: a device
//! may read memory that hv wrote before the access.
//!
//! The wrappers are in [`crate::hardware`], with every other privileged instruction's, as
//! `read_port_u8` and so on.

pub use crate::hardware::{
    read_port_u8 as read_u8, read_port_u16 as read_u16, read_port_u32 as read_u32,
    write_port_u8 as write_u8, write_port_u16 as write_u16, write_port_u32 as write_u32,
};
