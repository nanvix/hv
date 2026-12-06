// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-ctl's device, on the root's accesses of any size at any offset of its ECAM range and its
//! register window, and on hv's raises, against hv-ctl.md's routing rules (`hv_fuzz::hvctl_device`).

#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|input: hv_fuzz::hvctl_device::Input| hv_fuzz::hvctl_device::run(input));
