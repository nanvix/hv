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

fn structure(kind: u16, fields: &[u8]) -> Vec<u8> {
    let len = u16::try_from(4 + fields.len()).unwrap();
    [&kind.to_le_bytes(), &len.to_le_bytes(), fields].concat()
}

#[test]
fn lists_the_remapping_structures() {
    let fields = [
        &[INCLUDE_PCI_ALL, 0, 1, 0][..],
        &0xfed9_0000u64.to_le_bytes(),
    ]
    .concat();
    let bytes = dmar(&[structure(DRHD, &fields), structure(3, &[0; 16])].concat());
    let d = Dmar::parse(&bytes).unwrap();
    assert_eq!((d.host_address_width(), d.flags()), (38, INTR_REMAP));
    assert_eq!(d.header().length, 84);
    let drhd = Drhd {
        flags: INCLUDE_PCI_ALL,
        size: 0,
        segment: 1,
        register_base: 0xfed9_0000,
    };
    assert_eq!(
        d.structures().collect::<Vec<_>>(),
        [
            RemappingStructure::Drhd(drhd),
            RemappingStructure::Other { kind: 3 }
        ]
    );
}

#[test]
fn rejects_malformed_structures() {
    let mut past_end = structure(DRHD, &[0; 12]);
    past_end[2] += 1;
    let mut zero_length = structure(5, &[]);
    zero_length[2] = 0;
    let short_drhd = structure(DRHD, &[0; 8]);
    for structures in [past_end, zero_length, short_drhd, vec![0, 0]] {
        assert_eq!(Dmar::parse(&dmar(&structures)).err(), Some(Error::Entry));
    }
}
