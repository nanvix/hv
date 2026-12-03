// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-guest's translation and instruction fetch, against the reference model of its differential
//! tests (`hv_fuzz::walker`).

#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| hv_fuzz::walker::run(data));
