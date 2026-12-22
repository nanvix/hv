// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Builds the root's ACPI view from the tables that QEMU q35 and OVMF build (`fixtures/README.md`),
//! and checks it by parsing it again.

use hv_acpi::Error;
use hv_acpi::fadt::Fadt;
use hv_acpi::madt::{Madt, MadtEntry};
use hv_acpi::mcfg::{Mcfg, McfgAllocation};
use hv_acpi::root_view::madt::copy_madt;
use hv_acpi::root_view::reserved::{PAGE, Reserved, ReservedKind, reserved};
use hv_acpi::root_view::{AcpiMemory, Device, build, find, max_len};
use hv_acpi::rsdp::Rsdp;
use hv_acpi::rsdt::Rsdt;
use hv_acpi::sdt::{self, HEADER_LEN, SdtHeader};
use hv_acpi::xsdt::Xsdt;
use std::fs;
use std::path::PathBuf;

fn dir(config: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(config)
}

fn fixture(config: &str, signature: &str) -> Vec<u8> {
    fs::read(dir(config).join(format!("{signature}.dat"))).unwrap()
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

/// A fixture's tables at the physical addresses that its `addresses.txt` gives, each in an ACPI
/// region of its own.
struct Firmware(Vec<(u64, Vec<u8>)>);

impl Firmware {
    /// The fixture's tables, and its RSDP's address.
    fn load(config: &str) -> (Self, u64) {
        let addresses = fs::read_to_string(dir(config).join("addresses.txt")).unwrap();
        let mut rsdp = None;
        let tables = addresses
            .lines()
            .map(|line| {
                let (signature, address) = line.split_once(' ').unwrap();
                let address = u64::from_str_radix(address.strip_prefix("0x").unwrap(), 16).unwrap();
                if signature == "RSDP" {
                    rsdp = Some(address);
                }
                (address, fixture(config, signature))
            })
            .collect();
        (Self(tables), rsdp.unwrap())
    }

    fn table(&self, address: u64) -> Vec<u8> {
        self.bytes_at(address).unwrap().to_vec()
    }

    /// Adds stand-ins for QEMU's DSDT and FACS, which the fixtures don't hold, at the addresses
    /// that the FADT gives: a DSDT without AML, and a FACS with only its signature and length.
    fn add_fadt_targets(&mut self, config: &str) {
        let fadt = Fadt::parse(&fixture(config, "FACP")).unwrap();
        let mut dsdt = [&b"DSDT"[..], &36u32.to_le_bytes(), &[2], &[0; 27]].concat();
        dsdt[9] = dsdt
            .iter()
            .fold(0u8, |sum, b| sum.wrapping_add(*b))
            .wrapping_neg();
        let facs = [&b"FACS"[..], &64u32.to_le_bytes(), &[0; 56]].concat();
        let targets = [
            (u64::from(fadt.dsdt), &dsdt),
            (fadt.x_dsdt.unwrap_or(0), &dsdt),
            (u64::from(fadt.firmware_ctrl), &facs),
            (fadt.x_firmware_ctrl.unwrap_or(0), &facs),
        ];
        for (address, table) in targets {
            if address != 0 && self.bytes_at(address).is_none() {
                self.0.push((address, table.clone()));
            }
        }
    }
}

impl AcpiMemory for Firmware {
    fn bytes_at(&self, address: u64) -> Option<&[u8]> {
        self.0.iter().find_map(|(base, bytes)| {
            let off = usize::try_from(address.checked_sub(*base)?).ok()?;
            (off < bytes.len()).then(|| &bytes[off..])
        })
    }
}

/// Where the tests put the root's view: a page that no fixture table uses.
const BASE: u64 = 0x10_0000;

/// The root's memory at `address`: its view at `BASE`, and the firmware's tables everywhere else.
fn root<'a>(view: &'a [u8], firmware: &'a Firmware, address: u64) -> &'a [u8] {
    match address.checked_sub(BASE) {
        Some(off) if off < view.len() as u64 => &view[usize::try_from(off).unwrap()..],
        _ => firmware.bytes_at(address).unwrap(),
    }
}

/// The root's view of every fixture fits in `max_len` and re-parses: its RSDP leads to an XSDT and
/// an RSDT that list the firmware's tables in order, without the DMAR and the IVRS, and with the
/// MADT copy in place of the MADT; every table they list is valid, and so are the DSDT and the FACS
/// that the FADT points at, without which the build fails; and the MADT copy lists exactly the root
/// vCPUs. The e820 list holds the view's page, since QEMU reports no RMRRs and no IVMDs.
#[test]
fn the_root_view_hides_the_dmar_and_the_ivrs_and_every_address_resolves() {
    let cases: [(&str, &[u32]); 7] = [
        ("q35", &[0, 2]),
        ("q35-amd-iommu", &[0, 2]),
        ("q35-iommu", &[0, 2]),
        ("q35-iommu-ir-ats", &[0]),
        ("q35-numa", &[0, 2]),
        ("q35-smp1", &[0]),
        ("q35-smp2-max8", &[0, 1]),
    ];
    for (config, root_vcpus) in cases {
        let (mut firmware, firmware_rsdp) = Firmware::load(config);
        let max = usize::try_from(max_len(&firmware, firmware_rsdp, false).unwrap()).unwrap();
        let mut out = vec![0; max];
        assert_eq!(
            build(&firmware, firmware_rsdp, root_vcpus, None, &mut out, BASE),
            Err(Error::Address),
            "{config}"
        );
        firmware.add_fadt_targets(config);
        let view = build(&firmware, firmware_rsdp, root_vcpus, None, &mut out, BASE).unwrap();
        assert!(view.len <= max, "{config}");
        let root = |address| root(&out, &firmware, address);
        let rsdp = Rsdp::parse(root(view.rsdp)).unwrap();
        assert_eq!((rsdp.oem_id, rsdp.revision), (*b"BOCHS ", 2), "{config}");
        let xsdt = Xsdt::parse(root(rsdp.xsdt_address.unwrap())).unwrap();
        let rsdt = Rsdt::parse(root(u64::from(rsdp.rsdt_address))).unwrap();
        assert!(xsdt.entries().eq(rsdt.entries()), "{config}");
        let original = Rsdp::parse(&firmware.table(firmware_rsdp)).unwrap();
        let firmware_xsdt = firmware.table(original.xsdt_address.unwrap());
        let expected: Vec<_> = Xsdt::parse(&firmware_xsdt)
            .unwrap()
            .entries()
            .filter_map(|address| match &firmware.table(address)[..4] {
                b"DMAR" | b"IVRS" => None,
                b"APIC" => Some(view.madt),
                _ => Some(address),
            })
            .collect();
        assert_eq!(xsdt.entries().collect::<Vec<_>>(), expected, "{config}");
        for address in xsdt.entries() {
            let table = root(address);
            let signature = SdtHeader::parse(table).unwrap().signature;
            assert!(
                sdt::validate(table, signature, HEADER_LEN).is_ok(),
                "{config}"
            );
            assert!(!matches!(&signature, b"DMAR" | b"IVRS"), "{config}");
            if &signature == b"FACP" {
                let fadt = Fadt::parse(table).unwrap();
                let dsdt = root(fadt.x_dsdt.unwrap());
                assert!(
                    sdt::validate(dsdt, *b"DSDT", HEADER_LEN).is_ok(),
                    "{config}"
                );
                assert_eq!(
                    &root(u64::from(fadt.firmware_ctrl))[..4],
                    b"FACS",
                    "{config}"
                );
            }
        }
        let madt = Madt::parse(root(view.madt)).unwrap();
        let processors: Vec<_> = madt.entries().filter_map(|e| processor(&e)).collect();
        assert_eq!(processors, root_vcpus, "{config}");
        let dmar = find(&firmware, &original, b"DMAR").ok();
        let ivrs = find(&firmware, &original, b"IVRS").ok();
        let mut ranges = [Reserved {
            start: 0,
            end: 0,
            kind: ReservedKind::Rmrr,
        }; 4];
        let tables = Reserved {
            start: BASE,
            end: BASE + PAGE,
            kind: ReservedKind::Tables,
        };
        assert_eq!(reserved(dmar, ivrs, &view, &mut ranges), Ok(1), "{config}");
        assert_eq!(ranges[0], tables, "{config}");
    }
}

/// With hv-ctl's device, the view of each fixture with an MCFG fits in `max_len`, and its root
/// tables list the root's MCFG and hv-ctl's SSDT last, in place of QEMU's MCFG: the root's MCFG
/// lists QEMU's allocation for segment 0 and hv-ctl's for segment FFFFh, and the SSDT is valid.
#[test]
fn the_root_view_presents_hv_ctl_beside_qemus_mcfg() {
    let device = Device {
        ecam: 0x7fe0_0000,
        window: 0x7fdf_e000,
    };
    for config in ["q35", "q35-amd-iommu", "q35-iommu"] {
        let (mut firmware, firmware_rsdp) = Firmware::load(config);
        firmware.add_fadt_targets(config);
        let max = usize::try_from(max_len(&firmware, firmware_rsdp, true).unwrap()).unwrap();
        let mut out = vec![0; max];
        let view = build(&firmware, firmware_rsdp, &[0], Some(device), &mut out, BASE).unwrap();
        assert!(view.len <= max, "{config}");
        let hvctl = view.hvctl.unwrap();
        assert_eq!(hvctl.segment, 0xffff, "{config}");
        let root = |address| root(&out, &firmware, address);
        let original = Rsdp::parse(&firmware.table(firmware_rsdp)).unwrap();
        let qemus = Mcfg::parse(find(&firmware, &original, b"MCFG").unwrap()).unwrap();
        let mut expected: Vec<_> = qemus.allocations().collect();
        expected.push(McfgAllocation {
            base_address: 0x7fe0_0000,
            segment: 0xffff,
            start_bus: 0,
            end_bus: 0,
        });
        let mcfg = Mcfg::parse(root(hvctl.tables.mcfg)).unwrap();
        assert_eq!(mcfg.allocations().collect::<Vec<_>>(), expected, "{config}");
        let ssdt = root(hvctl.tables.ssdt);
        assert!(
            sdt::validate(ssdt, *b"SSDT", HEADER_LEN).is_ok(),
            "{config}"
        );
        let rsdp = Rsdp::parse(root(view.rsdp)).unwrap();
        let firmware_xsdt = firmware.table(original.xsdt_address.unwrap());
        let mut listed: Vec<_> = Xsdt::parse(&firmware_xsdt)
            .unwrap()
            .entries()
            .filter_map(|address| match &firmware.table(address)[..4] {
                b"DMAR" | b"IVRS" | b"MCFG" => None,
                b"APIC" => Some(view.madt),
                _ => Some(address),
            })
            .collect();
        listed.extend([hvctl.tables.mcfg, hvctl.tables.ssdt]);
        let xsdt = Xsdt::parse(root(rsdp.xsdt_address.unwrap())).unwrap();
        let rsdt = Rsdt::parse(root(u64::from(rsdp.rsdt_address))).unwrap();
        assert_eq!(xsdt.entries().collect::<Vec<_>>(), listed, "{config}");
        assert!(xsdt.entries().eq(rsdt.entries()), "{config}");
    }
}
