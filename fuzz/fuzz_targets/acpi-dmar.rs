// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

#![no_main]

use hv_acpi::dmar::{Dmar, RemappingStructure};
use libfuzzer_sys::fuzz_target;
use std::hint::black_box;

fn parse(bytes: &[u8]) {
    let Ok(dmar) = Dmar::parse(bytes) else {
        return;
    };
    black_box((dmar.header(), dmar.host_address_width(), dmar.flags()));
    for structure in dmar.structures() {
        let scopes = match structure {
            RemappingStructure::Drhd(drhd) => black_box(drhd).scopes,
            RemappingStructure::Rmrr(rmrr) => black_box(rmrr).scopes,
            RemappingStructure::Atsr(atsr) => black_box(atsr).scopes,
            RemappingStructure::Other { kind } => {
                black_box(kind);
                continue;
            }
        };
        for scope in scopes {
            black_box((
                scope.kind,
                scope.flags,
                scope.enumeration_id,
                scope.start_bus,
            ));
            scope.path.for_each(|hop| {
                black_box(hop);
            });
        }
    }
}

fuzz_target!(|data: &[u8]| {
    parse(data);
    parse(&hv_fuzz::acpi::table(b"DMAR", data));
});
