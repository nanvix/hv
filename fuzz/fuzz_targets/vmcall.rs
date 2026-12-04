// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's VMCALLs, from the registers and pages that it chooses, through hv's dispatcher
//! (`hv_fuzz::vmcall`).

#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|input: hv_fuzz::vmcall::Input| hv_fuzz::vmcall::run(input));
