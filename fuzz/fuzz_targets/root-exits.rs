// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's exits through hv-vp's handler, on a root VP, policies, and CPU answers that the
//! input chooses (`hv_fuzz::root_exits`).

#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|input: hv_fuzz::root_exits::Input| hv_fuzz::root_exits::run(input));
