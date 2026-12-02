// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Parses the tables that QEMU q35 and OVMF build. `fixtures/README.md` says how each machine
//! configuration was captured.

use hv_acpi::rsdp::Rsdp;
use hv_acpi::rsdt::Rsdt;
use hv_acpi::sdt::{self, HEADER_LEN};
use hv_acpi::xsdt::Xsdt;
use std::fs;
use std::path::PathBuf;

const CONFIGS: [&str; 6] = [
    "q35",
    "q35-iommu",
    "q35-iommu-ir-ats",
    "q35-numa",
    "q35-smp1",
    "q35-smp2-max8",
];

fn dir(config: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(config)
}

fn fixture(config: &str, signature: &str) -> Vec<u8> {
    fs::read(dir(config).join(format!("{signature}.dat"))).unwrap()
}

#[test]
fn both_root_tables_list_every_captured_table() {
    for config in CONFIGS {
        let rsdp = Rsdp::parse(&fixture(config, "RSDP")).unwrap();
        assert_eq!((rsdp.revision, rsdp.oem_id), (2, *b"BOCHS "));
        let (rsdt, xsdt) = (fixture(config, "RSDT"), fixture(config, "XSDT"));
        let (rsdt, xsdt) = (Rsdt::parse(&rsdt).unwrap(), Xsdt::parse(&xsdt).unwrap());
        assert!(rsdt.entries().eq(xsdt.entries()));
        let mut tables = 0;
        for file in fs::read_dir(dir(config)).unwrap() {
            let path = file.unwrap().path();
            let signature = path.file_stem().unwrap().to_str().unwrap();
            if !["RSDP", "RSDT", "XSDT"].contains(&signature) {
                let bytes = fs::read(&path).unwrap();
                let signature = signature.as_bytes().try_into().unwrap();
                assert!(
                    sdt::validate(&bytes, signature, HEADER_LEN).is_ok(),
                    "{path:?}"
                );
                tables += 1;
            }
        }
        assert_eq!(xsdt.entries().count(), tables, "{config}");
    }
}
