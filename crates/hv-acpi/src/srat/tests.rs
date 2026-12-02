// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::testing::table;

fn srat(entries: &[&[u8]]) -> Vec<u8> {
    let mut body = vec![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    entries.iter().for_each(|e| body.extend_from_slice(e));
    table(b"SRAT", 3, &body)
}

#[test]
fn decodes_each_structure_type() {
    let lapic = [0, 16, 0x34, 2, 1, 0, 0, 0, 0, 0x12, 0, 0, 5, 0, 0, 0];
    let range = 0x4000_0000u64.to_le_bytes();
    let flags = (ENABLED | HOT_PLUGGABLE).to_le_bytes();
    let memory = [
        &[1, 40, 1, 0, 0, 0, 0, 0][..],
        &range,
        &range,
        &[0; 4],
        &flags,
        &[0; 8],
    ]
    .concat();
    let x2apic = [
        2, 24, 0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ];
    let bytes = srat(&[&lapic, &memory, &x2apic, &[5, 2]]);
    assert_eq!(
        Srat::parse(&bytes).unwrap().entries().collect::<Vec<_>>(),
        [
            SratEntry::LocalApicAffinity {
                proximity_domain: 0x1234,
                apic_id: 2,
                flags: ENABLED,
                sapic_eid: 0,
                clock_domain: 5,
            },
            SratEntry::MemoryAffinity {
                proximity_domain: 1,
                base: 0x4000_0000,
                length: 0x4000_0000,
                flags: ENABLED | HOT_PLUGGABLE,
            },
            SratEntry::LocalX2ApicAffinity {
                proximity_domain: 3,
                x2apic_id: 0x100,
                flags: ENABLED,
                clock_domain: 0,
            },
            SratEntry::Other { kind: 5 },
        ]
    );
}

#[test]
fn rejects_a_short_memory_affinity_structure() {
    let bytes = srat(&[&[1, 8, 0, 0, 0, 0, 0, 0]]);
    assert_eq!(Srat::parse(&bytes).err(), Some(Error::Entry));
}
