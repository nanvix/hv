// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-partition's root policies, on what the root does and what its CPU reports
//! (`hv_fuzz::root`).

#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|input: hv_fuzz::root::Input| hv_fuzz::root::run(input));
