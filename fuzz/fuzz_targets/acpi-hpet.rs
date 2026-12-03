// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

#![no_main]

use hv_acpi::hpet::Hpet;
use libfuzzer_sys::fuzz_target;
use std::hint::black_box;

fuzz_target!(|data: &[u8]| {
    black_box(Hpet::parse(data)).ok();
    black_box(Hpet::parse(&hv_fuzz::acpi::table(b"HPET", data))).ok();
});
