// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

#![no_main]

use hv_acpi::mcfg::Mcfg;
use libfuzzer_sys::fuzz_target;
use std::hint::black_box;

fn parse(bytes: &[u8]) {
    if let Ok(mcfg) = Mcfg::parse(bytes) {
        black_box(mcfg.header());
        mcfg.allocations().for_each(|allocation| {
            black_box(allocation);
        });
    }
}

fuzz_target!(|data: &[u8]| {
    parse(data);
    parse(&hv_fuzz::acpi::table(b"MCFG", data));
});
