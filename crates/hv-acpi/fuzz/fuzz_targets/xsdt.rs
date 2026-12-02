// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

#![no_main]

use hv_acpi::xsdt::Xsdt;
use libfuzzer_sys::fuzz_target;
use std::hint::black_box;

fn parse(bytes: &[u8]) {
    if let Ok(xsdt) = Xsdt::parse(bytes) {
        black_box(xsdt.header());
        xsdt.entries().for_each(|address| {
            black_box(address);
        });
    }
}

fuzz_target!(|data: &[u8]| {
    parse(data);
    parse(&hv_acpi_fuzz::table(b"XSDT", data));
});
