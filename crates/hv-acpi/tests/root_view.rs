// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Builds the root's ACPI view from the tables that QEMU q35 and OVMF build (`fixtures/README.md`),
//! and checks it by parsing it again.

use hv_acpi::madt::{Madt, MadtEntry};
use hv_acpi::root_view::madt::copy_madt;
use std::fs;
use std::path::PathBuf;

fn fixture(config: &str, signature: &str) -> Vec<u8> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    fs::read(dir.join(config).join(format!("{signature}.dat"))).unwrap()
}

fn processor(e: &MadtEntry) -> Option<u32> {
    match *e {
        MadtEntry::LocalApic { apic_id, .. } => Some(u32::from(apic_id)),
        MadtEntry::LocalX2Apic { x2apic_id, .. } => Some(x2apic_id),
        _ => None,
    }
}

/// Every processor that isn't a root vCPU disappears from the copy, and every other structure
/// stays, in order.
#[test]
fn madt_copy_lists_only_the_root_vcpus() {
    // q35 has 4 threads: as 2 cores of 2 threads each, the root vCPUs are the first thread of each
    // core. q35-smp2-max8 has 2 of its 8 possible processors.
    let cases: [(&str, &[u32]); 4] = [
        ("q35", &[0, 2]),
        ("q35", &[0, 1, 2, 3]),
        ("q35-smp2-max8", &[0, 1]),
        ("q35-smp1", &[0]),
    ];
    for (config, root_vcpus) in cases {
        let bytes = fixture(config, "APIC");
        let mut out = vec![0; bytes.len()];
        let n = copy_madt(&bytes, root_vcpus, &mut out, 0).unwrap();
        let (orig, copy) = (
            Madt::parse(&bytes).unwrap(),
            Madt::parse(&out[..n]).unwrap(),
        );
        let processors: Vec<_> = copy.entries().filter_map(|e| processor(&e)).collect();
        assert_eq!(processors, root_vcpus, "{config}");
        let others =
            |m: &Madt| -> Vec<_> { m.entries().filter(|e| processor(e).is_none()).collect() };
        assert_eq!(others(&copy), others(&orig), "{config}");
        assert_eq!(
            (
                copy.header().oem_table_id,
                copy.local_apic_address(),
                copy.flags()
            ),
            (
                orig.header().oem_table_id,
                orig.local_apic_address(),
                orig.flags()
            )
        );
    }
}
