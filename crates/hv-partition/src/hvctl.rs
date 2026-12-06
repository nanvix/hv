// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The hv-ctl device's verified model (docs/architecture/hv-ctl.md): the virtual PCI function, on a
//! PCI segment of its own, through which hv interrupts the root with MSI-X messages whose vectors
//! the root's `hvdrv` allocates. The model is the device's state and the effect of each access
//! that the root makes to it; hv's glue routes the root's faults at the device's addresses to it.
//! - `config`: the function's configuration space, a type 0 header that hv synthesizes.
//! - `msix`: BAR0's MSI-X table and pending bit array.
//! - `message`: the message rule, which says what hv sends for an entry's message: a fixed IPI to a
//!   root vCPU, or nothing.
//! - `device`: the two together, at the device's ECAM range and register window, as the root's
//!   accesses reach them.

pub mod config;
pub mod device;
pub mod message;
pub mod msix;
