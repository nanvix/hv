// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The vLAPIC's `APIC` state, as `SetVpState` restores it, in each of the vLAPIC's modes
//! (`hv_fuzz::vlapic`).

#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|input: hv_fuzz::vlapic::Input| hv_fuzz::vlapic::run(input));
