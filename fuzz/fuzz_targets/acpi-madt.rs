// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

#![no_main]

use hv_acpi::madt::Madt;
use libfuzzer_sys::fuzz_target;
use std::hint::black_box;

fn parse(bytes: &[u8]) {
    if let Ok(madt) = Madt::parse(bytes) {
        black_box((madt.header(), madt.local_apic_address(), madt.flags()));
        madt.entries().for_each(|entry| {
            black_box(entry);
        });
    }
}

fuzz_target!(|data: &[u8]| {
    parse(data);
    parse(&hv_fuzz::acpi::table(b"APIC", data));
});
