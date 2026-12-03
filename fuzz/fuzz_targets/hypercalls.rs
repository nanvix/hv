// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-partition's partition, memory, and pool calls, on arguments that the root chooses
//! (`hv_fuzz::partitions`).

#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|input: hv_fuzz::partitions::Input| hv_fuzz::partitions::run(input));
