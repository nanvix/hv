use super::*;
use crate::madt::{Madt, MadtEntry};
use crate::mcfg::{Mcfg, McfgAllocation};
use crate::rsdt::Rsdt;
use crate::testing::{Memory, fix_checksum, table as new_table};
use crate::xsdt::Xsdt;

#[test]
fn finds_a_table_anywhere_in_a_region() {
    let ssdt = new_table(b"SSDT", 1, &[0; 8]);
    let region = [&[0xaa; 16][..], &ssdt, &[0xbb; 5]].concat();
    let memory = Memory(vec![(0x1000, region)]);
    assert_eq!(table(&memory, 0x1010), Ok(&ssdt[..]));
}

#[test]
fn rejects_tables_that_leave_their_region_or_dont_sum_to_zero() {
    let ssdt = new_table(b"SSDT", 1, &[0; 8]);
    let mut long = ssdt.clone();
    long[4] += 1;
    fix_checksum(&mut long, 9);
    let mut short = ssdt.clone();
    short[4] = 35;
    fix_checksum(&mut short, 9);
    let mut corrupt = ssdt.clone();
    corrupt[40] = 1;
    let memory = Memory(vec![
        (0x1000, ssdt.clone()),
        (0x2000, long),
        (0x3000, short),
        (0x4000, corrupt),
    ]);
    assert_eq!(table(&memory, 0x5000), Err(Error::Address));
    assert_eq!(table(&memory, 0x1000 + 16), Err(Error::Truncated));
    assert_eq!(table(&memory, 0x2000), Err(Error::Truncated));
    assert_eq!(table(&memory, 0x3000), Err(Error::Length));
    assert_eq!(table(&memory, 0x4000), Err(Error::Checksum));
}

const MADT_COPY: u64 = 0x9000;

/// A FACP, a MADT, a DMAR, an HPET, and an IVRS table, and the addresses where they are. The FADT
/// has the ACPI 1.0 size, and no DSDT or FACS.
fn tables() -> (Vec<(u64, Vec<u8>)>, [u64; 5]) {
    let addresses = [0x1000, 0x2000, 0x3000, 0x4000, 0x4800];
    let tables = [
        new_table(b"FACP", 1, &[0; crate::fadt::MIN_LEN - HEADER_LEN]),
        new_table(b"APIC", 1, &[0; 8]),
        new_table(b"DMAR", 1, &[0; 8]),
        new_table(b"HPET", 1, &[0; 8]),
        new_table(b"IVRS", 2, &[0; 12]),
    ];
    (addresses.into_iter().zip(tables).collect(), addresses)
}

#[test]
fn xsdt_copy_hides_the_dmar_and_the_ivrs_and_lists_the_madt_copy() {
    let (mut tables, addresses) = tables();
    let entries: Vec<u8> = addresses.iter().flat_map(|a| a.to_le_bytes()).collect();
    let xsdt = new_table(b"XSDT", 1, &entries);
    tables.push((0x5000, xsdt.clone()));
    let mut out = vec![0xcc; 8 + xsdt.len()];
    let n = copy_root(&Memory(tables), 0x5000, true, MADT_COPY, None, &mut out, 8).unwrap();
    assert!(out[..8].iter().all(|&b| b == 0xcc));
    let (orig, copy) = (
        Xsdt::parse(&xsdt).unwrap(),
        Xsdt::parse(&out[8..8 + n]).unwrap(),
    );
    assert_eq!(
        copy.entries().collect::<Vec<_>>(),
        [0x1000, MADT_COPY, 0x4000]
    );
    let (h, c) = (orig.header(), copy.header());
    assert_eq!(
        (c.revision, c.oem_id, c.oem_table_id, c.creator_id),
        (h.revision, h.oem_id, h.oem_table_id, h.creator_id)
    );
}

#[test]
fn rsdt_copy_drops_a_trailing_partial_entry() {
    let (mut tables, addresses) = tables();
    let mut entries: Vec<u8> = addresses
        .iter()
        .flat_map(|&a| u32::try_from(a).unwrap().to_le_bytes())
        .collect();
    entries.extend_from_slice(&[0xee, 0xee]);
    tables.push((0x5000, new_table(b"RSDT", 1, &entries)));
    let mut out = vec![0; 64];
    let n = copy_root(&Memory(tables), 0x5000, false, MADT_COPY, None, &mut out, 0).unwrap();
    assert_eq!(n, 36 + 3 * 4);
    assert_eq!(
        Rsdt::parse(&out[..n])
            .unwrap()
            .entries()
            .collect::<Vec<_>>(),
        [0x1000, MADT_COPY, 0x4000]
    );
}

#[test]
fn root_copy_fails_on_an_invalid_table_or_too_little_memory() {
    let (mut tables, addresses) = tables();
    let entries = [addresses[0], 0x8000].map(u64::to_le_bytes).concat();
    tables.push((0x5000, new_table(b"XSDT", 1, &entries)));
    tables.push((0x6000, new_table(b"XSDT", 1, &addresses[0].to_le_bytes())));
    let memory = Memory(tables);
    let mut out = vec![0; 64];
    let copy = |root, wide, out: &mut [u8]| copy_root(&memory, root, wide, MADT_COPY, None, out, 0);
    assert_eq!(copy(0x5000, true, &mut out), Err(Error::Address));
    assert_eq!(copy(0x6000, false, &mut out), Err(Error::Signature));
    assert_eq!(copy(0x6000, true, &mut out[..43]), Err(Error::Space));
    assert_eq!(copy(0x6000, true, &mut out[..44]), Ok(44));
}

#[test]
fn root_copy_swaps_the_mcfg_for_hv_ctls_tables() {
    let (mut tables, addresses) = tables();
    tables.push((0x4c00, new_table(b"MCFG", 1, &[0; 8])));
    let listed = [addresses[0], 0x4c00, addresses[3]];
    let added = Some(Added {
        mcfg: 0xa000,
        ssdt: 0xb000,
    });
    let xsdt = new_table(b"XSDT", 1, &listed.map(u64::to_le_bytes).concat());
    let rsdt = listed.map(|a| u32::try_from(a).unwrap().to_le_bytes());
    tables.push((0x5000, xsdt.clone()));
    tables.push((0x6000, new_table(b"RSDT", 1, &rsdt.concat())));
    let memory = Memory(tables);
    let mut out = vec![0; xsdt.len() + 16];
    let n = copy_root(&memory, 0x5000, true, MADT_COPY, added, &mut out, 0).unwrap();
    let entries = Xsdt::parse(&out[..n])
        .unwrap()
        .entries()
        .collect::<Vec<_>>();
    assert_eq!(entries, [0x1000, 0x4000, 0xa000, 0xb000]);
    let n = copy_root(&memory, 0x6000, false, MADT_COPY, added, &mut out, 0).unwrap();
    let entries = Rsdt::parse(&out[..n])
        .unwrap()
        .entries()
        .collect::<Vec<_>>();
    assert_eq!(entries, [0x1000, 0x4000, 0xa000, 0xb000]);
    let short = &mut out[..xsdt.len() + 15];
    let copy = copy_root(&memory, 0x5000, true, MADT_COPY, added, short, 0);
    assert_eq!(copy, Err(Error::Space));
}

const RSDP: u64 = 0xe000;

/// `tables()` with a MADT of 4 processors, an XSDT and an RSDT that list the tables, and an RSDP
/// of `revision` that leads to those.
fn firmware(revision: u8) -> Memory {
    let (mut tables, addresses) = tables();
    let processors: Vec<u8> = (0..4).flat_map(|id| [0, 8, id, id, 1, 0, 0, 0]).collect();
    let madt = [
        &0xfee0_0000u32.to_le_bytes()[..],
        &[1, 0, 0, 0],
        &processors,
    ]
    .concat();
    tables[1].1 = new_table(b"APIC", 5, &madt);
    let xsdt = addresses.map(u64::to_le_bytes).concat();
    let rsdt = addresses
        .map(|a| u32::try_from(a).unwrap().to_le_bytes())
        .concat();
    tables.push((0x5000, new_table(b"XSDT", 1, &xsdt)));
    tables.push((0x6000, new_table(b"RSDT", 1, &rsdt)));
    let mut rsdp = [
        &b"RSD PTR \0HVTEST"[..],
        &[revision],
        &0x6000u32.to_le_bytes(),
        &36u32.to_le_bytes(),
        &0x5000u64.to_le_bytes(),
        &[0; 4],
    ]
    .concat();
    fix_checksum(&mut rsdp[..20], 8);
    fix_checksum(&mut rsdp, 32);
    tables.push((RSDP, rsdp));
    Memory(tables)
}

#[test]
fn finds_a_table_by_signature_in_the_xsdt_or_the_rsdt() {
    for revision in [0, 2] {
        let memory = firmware(revision);
        let rsdp = Rsdp::parse(memory.bytes_at(RSDP).unwrap()).unwrap();
        assert_eq!(find(&memory, &rsdp, b"HPET"), Ok(&memory.0[3].1[..]));
        assert_eq!(find(&memory, &rsdp, b"SSDT"), Err(Error::Missing));
    }
}

const BASE: u64 = 0x10_0000;

/// The view's bytes from the table at `address` on.
fn at(out: &[u8], view: RootView, address: u64) -> &[u8] {
    &out[usize::try_from(address - BASE).unwrap()..view.len]
}

#[test]
fn the_view_hides_the_dmar_the_ivrs_and_the_parked_processors() {
    for revision in [0, 2] {
        let memory = firmware(revision);
        let max = usize::try_from(max_len(&memory, RSDP, false).unwrap()).unwrap();
        let mut out = vec![0; max];
        let view = build(&memory, RSDP, &[2, 0], None, &mut out, BASE).unwrap();
        assert!(view.len <= max);
        assert_eq!(view.rsdp, BASE);
        let rsdp = Rsdp::parse(at(&out, view, view.rsdp)).unwrap();
        assert_eq!(u64::from(rsdp.rsdt_address), view.rsdt);
        assert_eq!(rsdp.xsdt_address, (revision >= 2).then_some(view.xsdt));
        let listed = vec![0x1000, view.madt, 0x4000];
        let rsdt = Rsdt::parse(at(&out, view, view.rsdt)).unwrap();
        assert_eq!(rsdt.entries().collect::<Vec<_>>(), listed);
        if revision >= 2 {
            let xsdt = Xsdt::parse(at(&out, view, view.xsdt)).unwrap();
            assert_eq!(xsdt.entries().collect::<Vec<_>>(), listed);
        }
        let madt = Madt::parse(at(&out, view, view.madt)).unwrap();
        let apic_id = |e| match e {
            MadtEntry::LocalApic { apic_id, .. } => apic_id,
            _ => panic!("expected only processors"),
        };
        assert_eq!(madt.entries().map(apic_id).collect::<Vec<_>>(), [0, 2]);
    }
}

const DEVICE: Device = Device {
    ecam: 0x7fe0_0000,
    window: 0x7fdf_e000,
};

#[test]
fn the_view_presents_hv_ctls_device_with_a_fresh_mcfg() {
    for revision in [0, 2] {
        let memory = firmware(revision);
        let max = usize::try_from(max_len(&memory, RSDP, true).unwrap()).unwrap();
        let mut out = vec![0; max];
        let view = build(&memory, RSDP, &[0], Some(DEVICE), &mut out, BASE).unwrap();
        assert!(view.len <= max);
        let hvctl = view.hvctl.unwrap();
        assert_eq!(hvctl.segment, 0xffff);
        let mcfg = Mcfg::parse(at(&out, view, hvctl.tables.mcfg)).unwrap();
        let allocation = McfgAllocation {
            base_address: 0x7fe0_0000,
            segment: 0xffff,
            start_bus: 0,
            end_bus: 0,
        };
        assert_eq!(mcfg.allocations().collect::<Vec<_>>(), [allocation]);
        let view_memory = Memory(vec![(BASE, out[..view.len].to_vec())]);
        let ssdt = table(&view_memory, hvctl.tables.ssdt).unwrap();
        assert_eq!(&ssdt[..4], b"SSDT");
        let listed = vec![
            0x1000,
            view.madt,
            0x4000,
            hvctl.tables.mcfg,
            hvctl.tables.ssdt,
        ];
        let rsdt = Rsdt::parse(at(&out, view, view.rsdt)).unwrap();
        assert_eq!(rsdt.entries().collect::<Vec<_>>(), listed);
        if revision >= 2 {
            let xsdt = Xsdt::parse(at(&out, view, view.xsdt)).unwrap();
            assert_eq!(xsdt.entries().collect::<Vec<_>>(), listed);
        }
    }
}

#[test]
fn the_view_refuses_a_register_window_at_the_address_spaces_end() {
    let memory = firmware(2);
    let mut out = vec![0; 0x400];
    let device = Device {
        window: 0xffff_ffff_ffff_f000,
        ..DEVICE
    };
    let view = build(&memory, RSDP, &[0], Some(device), &mut out, BASE);
    assert_eq!(view, Err(Error::Range));
}

#[test]
fn the_view_needs_a_madt_and_room_below_4_gib() {
    let mut out = vec![0; 0x200];
    let mut without_madt = firmware(2);
    without_madt.0[1].1 = new_table(b"SSDT", 1, &[0; 8]);
    let cases = [
        (firmware(2), 0x80, BASE, Error::Space),
        (firmware(2), 0x200, 0x1_0000_0000 - 0x100, Error::Space),
        (Memory(vec![]), 0x200, BASE, Error::Address),
        (without_madt, 0x200, BASE, Error::Missing),
    ];
    for (memory, len, base, error) in cases {
        assert_eq!(
            build(&memory, RSDP, &[0], None, &mut out[..len], base),
            Err(error)
        );
    }
}

#[test]
fn the_view_refuses_root_vcpus_that_device_interrupts_cant_reach() {
    let memory = firmware(2);
    let mut out = vec![0; 0x200];
    for apic_ids in [&[0, 255][..], &[u32::MAX]] {
        assert_eq!(
            build(&memory, RSDP, apic_ids, None, &mut out, BASE),
            Err(Error::ApicId)
        );
    }
    assert!(build(&memory, RSDP, &[0, APIC_ID_LIMIT - 1], None, &mut out, BASE).is_ok());
}

/// The reason that hv logs when it can't build the view.
#[test]
fn says_why_hv_builds_no_view() {
    let reason = Refusal(Error::ApicId).to_string();
    assert_eq!(reason, "the root's ACPI view: ApicId");
}
