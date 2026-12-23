// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's MOV decoder, against iced-x86's (`hv_fuzz::mov`).

#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| hv_fuzz::mov::run(data));
