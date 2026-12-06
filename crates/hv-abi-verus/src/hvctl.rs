// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`hv_abi::hvctl`] for verified crates: its constants as verified constants.
use vstd::prelude::*;

verus! {

pub const VENDOR_ID: u16 = 0x1414;

pub const DEVICE_ID: u16 = 0x6876;

pub const REVISION: u8 = 0x01;

pub const CLASS: u32 = 0x08_8000;

pub const BAR0_SIZE: u64 = 0x2000;

pub const TABLE_OFFSET: u32 = 0;

pub const PBA_OFFSET: u32 = 0x1000;

pub const MAX_ENTRIES: u16 = 255;

} // verus!

const _: () = assert!(VENDOR_ID == hv_abi::hvctl::VENDOR_ID);
const _: () = assert!(DEVICE_ID == hv_abi::hvctl::DEVICE_ID);
const _: () = assert!(REVISION == hv_abi::hvctl::REVISION);
const _: () = assert!(CLASS == hv_abi::hvctl::CLASS);
const _: () = assert!(BAR0_SIZE == hv_abi::hvctl::BAR0_SIZE);
const _: () = assert!(TABLE_OFFSET == hv_abi::hvctl::TABLE_OFFSET);
const _: () = assert!(PBA_OFFSET == hv_abi::hvctl::PBA_OFFSET);
const _: () = assert!(MAX_ENTRIES == hv_abi::hvctl::MAX_ENTRIES);
