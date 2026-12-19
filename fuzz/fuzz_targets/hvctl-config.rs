// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-ctl's configuration space, on the root's accesses at every width and offset, against the
//! contract's table (`hv_fuzz::hvctl`).

#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|input: hv_fuzz::hvctl::Input| hv_fuzz::hvctl::run(input));
