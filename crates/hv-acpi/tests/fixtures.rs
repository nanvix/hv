// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Parses the tables that QEMU q35 and OVMF build. `fixtures/README.md` says how each machine
//! configuration was captured.

use hv_acpi::dmar::{self, DeviceScope, Dmar, RemappingStructure};
use hv_acpi::fadt::{self, Fadt};
use hv_acpi::gas::{GenericAddress, SYSTEM_IO, SYSTEM_MEMORY};
use hv_acpi::hpet::Hpet;
use hv_acpi::ivrs::devices;
use hv_acpi::ivrs::{self, Block, Ivrs};
use hv_acpi::madt::{self, Madt, MadtEntry};
use hv_acpi::mcfg::{Mcfg, McfgAllocation};
use hv_acpi::rsdp::Rsdp;
use hv_acpi::rsdt::Rsdt;
use hv_acpi::sdt::{self, HEADER_LEN};
use hv_acpi::srat::{self, Srat, SratEntry};
use hv_acpi::xsdt::Xsdt;
use std::fs;
use std::path::PathBuf;

const CONFIGS: [&str; 7] = [
    "q35",
    "q35-amd-iommu",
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
            let table = path.extension().is_some_and(|e| e == "dat");
            if table && !["RSDP", "RSDT", "XSDT"].contains(&signature) {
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

fn scope(s: DeviceScope) -> (u8, u8, u8, Vec<(u8, u8)>) {
    let path = s.path.map(|hop| (hop.device, hop.function)).collect();
    (s.kind, s.enumeration_id, s.start_bus, path)
}

#[test]
fn dmar_lists_the_iommu_and_its_devices() {
    let bytes = fixture("q35-iommu", "DMAR");
    let dmar = Dmar::parse(&bytes).unwrap();
    assert_eq!((dmar.host_address_width(), dmar.flags()), (47, 0));
    let mut structures = dmar.structures();
    let Some(RemappingStructure::Drhd(drhd)) = structures.next() else {
        panic!("expected a DRHD");
    };
    assert!(structures.next().is_none());
    assert_eq!(
        (drhd.flags, drhd.segment, drhd.register_base),
        (0, 0, 0xfed9_0000)
    );
    let endpoint = |device, function| (dmar::SCOPE_PCI_ENDPOINT, 0, 0, vec![(device, function)]);
    assert_eq!(
        drhd.scopes.map(scope).collect::<Vec<_>>(),
        [
            (dmar::SCOPE_IOAPIC, 0, 0xff, vec![(0, 0)]),
            endpoint(0, 0),
            endpoint(1, 0),
            endpoint(0x1f, 0),
            endpoint(0x1f, 2),
            endpoint(0x1f, 3),
        ]
    );
}

#[test]
fn dmar_reports_interrupt_remapping_and_ats() {
    let bytes = fixture("q35-iommu-ir-ats", "DMAR");
    let dmar = Dmar::parse(&bytes).unwrap();
    assert_eq!(dmar.flags(), dmar::INTR_REMAP);
    let structures: Vec<_> = dmar.structures().collect();
    let [RemappingStructure::Drhd(_), RemappingStructure::Atsr(atsr)] = &structures[..] else {
        panic!("expected a DRHD and an ATSR");
    };
    assert_eq!((atsr.flags, atsr.segment), (dmar::ALL_PORTS, 0));
}

#[test]
fn ivrs_describes_the_iommu_in_two_formats() {
    let bytes = fixture("q35-amd-iommu", "IVRS");
    let ivrs = Ivrs::parse(&bytes).unwrap();
    // EFRSup, and 40-bit physical addresses.
    let info = ivrs::EFR_SUP | 40 << 8;
    assert_eq!((ivrs.header().revision, ivrs.info()), (1, info));
    // Both blocks select six functions on bus 0, and name the I/O APIC (handle 0, variety 1) as
    // DeviceID 00:14.0.
    let mut entries = [0, 0x08, 0x10, 0xf8, 0xfa, 0xfb]
        .map(|id| (devices::SELECT, id, 0, 0))
        .to_vec();
    entries.push((devices::SPECIAL, 0, 0, 0x0100_a000));
    let mut ivhds = Vec::new();
    for block in ivrs.blocks() {
        let Block::Ivhd(h) = block else {
            panic!("expected an IVHD, got {block:?}");
        };
        let iommu = (h.device_id, h.capability_offset, h.base_address);
        assert_eq!(
            (iommu, h.segment, h.info),
            ((0x10, 0x40, 0xfed8_0000), 0, 0)
        );
        let found: Vec<_> = h
            .entries
            .map(|e| (e.kind, e.device_id, e.setting, e.extra))
            .collect();
        assert_eq!(found, entries);
        ivhds.push((h.kind, h.flags, h.features, h.efr, h.efr2));
    }
    let extended = (ivrs::IVHD_11H, 0x11, 0, Some(0x29d3), Some(0));
    assert_eq!(ivhds, [(ivrs::IVHD_10H, 0xd1, 0x44, None, None), extended]);
}

fn local_apics(config: &str) -> Vec<(u32, u8, u32)> {
    let bytes = fixture(config, "APIC");
    let madt = Madt::parse(&bytes).unwrap();
    let lapic = |e| match e {
        MadtEntry::LocalApic {
            processor_uid,
            apic_id,
            flags,
        } => Some((processor_uid, apic_id, flags)),
        _ => None,
    };
    madt.entries().filter_map(lapic).collect()
}

#[test]
fn madt_lists_every_possible_cpu() {
    let cpus = |n: u8, enabled: u8| -> Vec<_> {
        let flags = |i| if i < enabled { madt::ENABLED } else { 0 };
        (0..n).map(|i| (u32::from(i), i, flags(i))).collect()
    };
    assert_eq!(local_apics("q35-smp1"), cpus(1, 1));
    assert_eq!(local_apics("q35"), cpus(4, 4));
    assert_eq!(local_apics("q35-smp2-max8"), cpus(8, 2));
}

#[test]
fn madt_routes_the_legacy_interrupts() {
    let bytes = fixture("q35", "APIC");
    let madt = Madt::parse(&bytes).unwrap();
    assert_eq!(
        (madt.local_apic_address(), madt.flags()),
        (0xfee0_0000, madt::PCAT_COMPAT)
    );
    let isa = |source, inti_flags| MadtEntry::InterruptSourceOverride {
        bus: 0,
        source,
        gsi: u32::from(source),
        inti_flags,
    };
    let others: Vec<_> = madt
        .entries()
        .filter(|e| !matches!(e, MadtEntry::LocalApic { .. }))
        .collect();
    let timer = MadtEntry::InterruptSourceOverride {
        bus: 0,
        source: 0,
        gsi: 2,
        inti_flags: 0,
    };
    assert_eq!(
        others,
        [
            MadtEntry::IoApic {
                id: 0,
                address: 0xfec0_0000,
                gsi_base: 0
            },
            timer,
            isa(5, 0xd),
            isa(9, 0xd),
            isa(10, 0xd),
            isa(11, 0xd),
            MadtEntry::LocalApicNmi {
                processor_uid: 0xff,
                inti_flags: 0,
                lint: 1
            },
        ]
    );
}

#[test]
fn fadt_has_the_pm_timer_and_the_reset_register() {
    let fadt = Fadt::parse(&fixture("q35", "FACP")).unwrap();
    assert_eq!((fadt.header.revision, fadt.header.length), (3, 244));
    assert_eq!((fadt.dsdt, fadt.x_dsdt), (0x7fb7_a000, Some(0x7fb7_a000)));
    assert_eq!((fadt.pm1a_cnt_blk, fadt.pm1_cnt_len), (0x604, 2));
    // The captured table names no SMI command port.
    assert_eq!((fadt.smi_cmd, fadt.s4bios_req), (0, 0));
    assert_eq!((fadt.pm_tmr_blk, fadt.pm_tmr_len), (0x608, 4));
    assert_eq!(
        fadt.flags & (fadt::TMR_VAL_EXT | fadt::RESET_REG_SUP),
        fadt::RESET_REG_SUP
    );
    let reset = GenericAddress {
        space_id: SYSTEM_IO,
        bit_width: 8,
        bit_offset: 0,
        access_size: 0,
        address: 0xcf9,
    };
    assert_eq!((fadt.reset_reg, fadt.reset_value), (Some(reset), Some(0xf)));
    let timer = fadt.x_pm_tmr_blk.unwrap();
    assert_eq!(
        (timer.space_id, timer.bit_width, timer.address),
        (SYSTEM_IO, 32, 0x608)
    );
    assert_eq!(
        (fadt.sleep_control_reg, fadt.sleep_status_reg),
        (None, None)
    );
}

#[test]
fn mcfg_and_hpet_describe_the_chipset() {
    let bytes = fixture("q35", "MCFG");
    let mcfg = Mcfg::parse(&bytes).unwrap();
    let ecam = McfgAllocation {
        base_address: 0xe000_0000,
        segment: 0,
        start_bus: 0,
        end_bus: 0xff,
    };
    assert_eq!(mcfg.allocations().collect::<Vec<_>>(), [ecam]);
    let hpet = Hpet::parse(&fixture("q35", "HPET")).unwrap();
    assert_eq!(hpet.event_timer_block_id, 0x8086_a201);
    assert_eq!(
        (hpet.base_address.space_id, hpet.base_address.address),
        (SYSTEM_MEMORY, 0xfed0_0000)
    );
}

#[test]
fn srat_splits_cpus_and_memory_into_two_nodes() {
    let bytes = fixture("q35-numa", "SRAT");
    let srat = Srat::parse(&bytes).unwrap();
    let cpu = |proximity_domain, apic_id| SratEntry::LocalApicAffinity {
        proximity_domain,
        apic_id,
        flags: srat::ENABLED,
        sapic_eid: 0,
        clock_domain: 0,
    };
    let memory = |proximity_domain, base, length, flags| SratEntry::MemoryAffinity {
        proximity_domain,
        base,
        length,
        flags,
    };
    assert_eq!(
        srat.entries().collect::<Vec<_>>(),
        [
            cpu(0, 0),
            cpu(0, 1),
            cpu(1, 2),
            cpu(1, 3),
            memory(0, 0, 0xa_0000, srat::ENABLED),
            memory(0, 0x10_0000, 0x3ff0_0000, srat::ENABLED),
            memory(1, 0x4000_0000, 0x4000_0000, srat::ENABLED),
            memory(0, 0, 0, 0),
        ]
    );
}
