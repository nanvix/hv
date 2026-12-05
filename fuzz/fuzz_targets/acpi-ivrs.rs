// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

#![no_main]

use hv_acpi::ivrs::{Block, Ivrs};
use libfuzzer_sys::fuzz_target;
use std::hint::black_box;

fn parse(bytes: &[u8]) {
    let Ok(ivrs) = Ivrs::parse(bytes) else {
        return;
    };
    black_box((ivrs.header(), ivrs.info()));
    for block in ivrs.blocks() {
        match block {
            Block::Ivhd(ivhd) => {
                black_box((ivhd.kind, ivhd.base_address, ivhd.efr, ivhd.efr2));
                ivhd.entries.for_each(|entry| {
                    black_box(entry);
                });
            }
            other => {
                black_box(other);
            }
        }
    }
}

fuzz_target!(|data: &[u8]| {
    parse(data);
    parse(&hv_fuzz::acpi::table(b"IVRS", data));
});
