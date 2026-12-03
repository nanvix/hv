// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

#![no_main]

use hv_acpi::rsdt::Rsdt;
use libfuzzer_sys::fuzz_target;
use std::hint::black_box;

fn parse(bytes: &[u8]) {
    if let Ok(rsdt) = Rsdt::parse(bytes) {
        black_box(rsdt.header());
        rsdt.entries().for_each(|address| {
            black_box(address);
        });
    }
}

fuzz_target!(|data: &[u8]| {
    parse(data);
    parse(&hv_fuzz::acpi::table(b"RSDT", data));
});
