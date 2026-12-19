// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The formats of the bare-metal ladder's records (docs/bare-metal.md): what hvloader records on a
//! test machine on every boot, which the host replay of hv's boot checks, the ladder's runner, and
//! the report on a run's bundle read. The crate is `no_std` and allocates nothing, so hvloader
//! writes a record with the same code that the host reads it with.

#![cfg_attr(not(test), no_std)]

pub mod bootinfo;
pub mod prevlog;
