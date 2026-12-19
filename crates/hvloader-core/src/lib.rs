//! hvloader's host-testable logic. The `hvloader` UEFI application is thin glue around it.

#![cfg_attr(not(test), no_std)]

extern crate alloc;

pub mod config;
pub mod elf;
pub mod native;
pub mod oneshot;
pub mod paging;
pub mod persist;
pub mod record;
pub mod results;
pub mod tco;
pub mod toml;
