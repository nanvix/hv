// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The SRAT layout (ACPI 6.5 Tables 5.66 to 5.71).
use super::*;
use crate::bytes::spec::*;
use crate::entries::spec::{entries, entries_valid};
use crate::sdt::spec::is_table;
use vstd::prelude::*;

verus! {

pub open spec fn min_len(kind: u8) -> int {
    match kind {
        0 => 16,
        1 => 40,
        2 => 24,
        _ => 2,
    }
}

/// Whether the table's proximity domains are wider than 8 bits. A revision-1 SRAT defines only bits
/// 7:0, and reserves the bytes that later revisions use for bits 31:8, as Linux reads it.
pub open spec fn wide_domains(t: Seq<u8>) -> bool {
    t[8] >= 2
}

/// The affinity structure at `b[s]`. A local APIC affinity structure splits its proximity domain:
/// bits 7:0 at offset 2, and bits 31:8 at offsets 9 to 11. A memory affinity structure holds it in
/// 4 bytes at offset 2. In a revision-1 table, only bits 7:0 count, in both (`wide_domains`).
pub open spec fn entry(b: Seq<u8>, s: int) -> SratEntry {
    match b[s] {
        0 => SratEntry::LocalApicAffinity {
            proximity_domain: if wide_domains(b) {
                (b[s + 2] as u32) | ((b[s + 9] as u32) << 8) | ((b[s + 10] as u32) << 16) | ((b[s
                    + 11] as u32) << 24)
            } else {
                b[s + 2] as u32
            },
            apic_id: b[s + 3],
            flags: spec_u32(b, s + 4),
            sapic_eid: b[s + 8],
            clock_domain: spec_u32(b, s + 12),
        },
        1 => SratEntry::MemoryAffinity {
            proximity_domain: if wide_domains(b) {
                spec_u32(b, s + 2)
            } else {
                b[s + 2] as u32
            },
            base: spec_u64(b, s + 8),
            length: spec_u64(b, s + 16),
            flags: spec_u32(b, s + 28),
        },
        2 => SratEntry::LocalX2ApicAffinity {
            proximity_domain: spec_u32(b, s + 4),
            x2apic_id: spec_u32(b, s + 8),
            flags: spec_u32(b, s + 12),
            clock_domain: spec_u32(b, s + 16),
        },
        kind => SratEntry::Other { kind },
    }
}

pub open spec fn valid_srat(t: Seq<u8>) -> bool {
    &&& is_table(t, SIGNATURE@, FIXED_LEN as int)
    &&& entries_valid::<SratKind>(t, FIXED_LEN as int, t.len() as int)
}

pub open spec fn srat_entries<'a>(t: &'a [u8]) -> Seq<SratEntry> {
    entries::<SratKind>(t, FIXED_LEN as int, t@.len() as int)
}

} // verus!
