// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

#![no_main]

use hv_acpi::fadt::Fadt;
use libfuzzer_sys::fuzz_target;
use std::hint::black_box;

fuzz_target!(|data: &[u8]| {
    black_box(Fadt::parse(data)).ok();
    black_box(Fadt::parse(&hv_fuzz::acpi::table(b"FACP", data))).ok();
});
