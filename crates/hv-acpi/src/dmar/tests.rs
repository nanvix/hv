// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::testing::table;

fn dmar(structures: &[u8]) -> Vec<u8> {
    let mut body = vec![38, INTR_REMAP];
    body.extend_from_slice(&[0; 10]);
    body.extend_from_slice(structures);
    table(b"DMAR", 1, &body)
}

fn structure(kind: u16, fields: &[u8], scopes: &[u8]) -> Vec<u8> {
    let len = u16::try_from(4 + fields.len() + scopes.len()).unwrap();
    [&kind.to_le_bytes(), &len.to_le_bytes(), fields, scopes].concat()
}

fn path(scope: DeviceScope) -> Vec<(u8, u8)> {
    scope.path.map(|hop| (hop.device, hop.function)).collect()
}

#[test]
fn drhd_lists_its_device_scopes() {
    let fields = [
        &[INCLUDE_PCI_ALL, 0, 1, 0][..],
        &0xfed9_0000u64.to_le_bytes(),
    ]
    .concat();
    let ioapic = [SCOPE_IOAPIC, 8, 0, 0, 2, 0xf0, 0x1f, 0];
    let bridge = [SCOPE_PCI_SUB_HIERARCHY, 11, 0, 0, 0, 0, 0x1c, 0, 0, 2, 0xee];
    let bytes = dmar(&structure(DRHD, &fields, &[&ioapic[..], &bridge].concat()));
    let d = Dmar::parse(&bytes).unwrap();
    assert_eq!((d.host_address_width(), d.flags()), (38, INTR_REMAP));
    let mut structures = d.structures();
    let Some(RemappingStructure::Drhd(drhd)) = structures.next() else {
        panic!("expected a DRHD");
    };
    assert!(structures.next().is_none());
    assert_eq!(
        (drhd.flags, drhd.size, drhd.segment),
        (INCLUDE_PCI_ALL, 0, 1)
    );
    assert_eq!(drhd.register_base, 0xfed9_0000);
    let scopes: Vec<_> = drhd.scopes.collect();
    assert_eq!(scopes.len(), 2);
    assert_eq!(
        (
            scopes[0].kind,
            scopes[0].enumeration_id,
            scopes[0].start_bus
        ),
        (SCOPE_IOAPIC, 2, 0xf0)
    );
    assert_eq!(scopes[1].kind, SCOPE_PCI_SUB_HIERARCHY);
    let paths: Vec<_> = scopes.into_iter().map(path).collect();
    assert_eq!(paths, [vec![(0x1f, 0)], vec![(0x1c, 0), (0, 2)]]);
}

#[test]
fn rmrr_reports_its_region() {
    let base = 0x7d00_0000u64.to_le_bytes();
    let fields = [&[0, 0, 2, 0][..], &base, &0x7d7f_ffffu64.to_le_bytes()].concat();
    let usb = [SCOPE_PCI_ENDPOINT, 8, 0, 0, 0, 0, 0x14, 0];
    let bytes = dmar(&structure(RMRR, &fields, &usb));
    let d = Dmar::parse(&bytes).unwrap();
    let Some(RemappingStructure::Rmrr(rmrr)) = d.structures().next() else {
        panic!("expected an RMRR");
    };
    assert_eq!(
        (rmrr.segment, rmrr.base, rmrr.limit),
        (2, 0x7d00_0000, 0x7d7f_ffff)
    );
    assert_eq!(rmrr.scopes.map(path).collect::<Vec<_>>(), [vec![(0x14, 0)]]);
}

#[test]
fn atsr_and_other_structures() {
    let atsr = structure(ATSR, &[ALL_PORTS, 0, 0, 0], &[]);
    let rhsa = structure(3, &[0; 16], &[]);
    let bytes = dmar(&[atsr, rhsa].concat());
    let structures: Vec<_> = Dmar::parse(&bytes).unwrap().structures().collect();
    let [
        RemappingStructure::Atsr(atsr),
        RemappingStructure::Other { kind: 3 },
    ] = &structures[..]
    else {
        panic!("expected an ATSR and an RHSA");
    };
    assert_eq!((atsr.flags, atsr.segment), (ALL_PORTS, 0));
}

#[test]
fn rejects_malformed_structures() {
    let mut past_end = structure(DRHD, &[0; 12], &[]);
    past_end[2] += 1;
    let mut zero_length = structure(5, &[], &[]);
    zero_length[2] = 0;
    let short_drhd = structure(DRHD, &[0; 8], &[]);
    let short_scope = structure(ATSR, &[0; 4], &[SCOPE_PCI_ENDPOINT, 4, 0, 0]);
    for structures in [past_end, zero_length, short_drhd, short_scope, vec![0, 0]] {
        assert_eq!(Dmar::parse(&dmar(&structures)).err(), Some(Error::Entry));
    }
}
