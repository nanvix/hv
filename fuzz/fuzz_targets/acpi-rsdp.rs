// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

#![no_main]

use hv_acpi::rsdp::Rsdp;
use libfuzzer_sys::fuzz_target;
use std::hint::black_box;

fuzz_target!(|data: &[u8]| {
    black_box(Rsdp::parse(data)).ok();
    black_box(Rsdp::parse(&hv_fuzz::acpi::rsdp(data))).ok();
});
