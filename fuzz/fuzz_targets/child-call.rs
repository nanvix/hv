// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-vp's decoding of a child's TLFS hypercall and its return, against the TLFS's calling
//! convention (`hv_fuzz::child_call`).

#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|input: hv_fuzz::child_call::Input| hv_fuzz::child_call::run(input));
