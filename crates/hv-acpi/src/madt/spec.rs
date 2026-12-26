// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The MADT layout (ACPI 6.5 Tables 5.19 to 5.35).
use super::*;
use crate::bytes::spec::*;
use crate::entries::spec::{entries, entries_valid};
use crate::sdt::spec::is_table;
use vstd::prelude::*;

verus! {

pub open spec fn min_len(kind: u8) -> int {
    match kind {
        0 => 8,
        1 => 12,
        2 => 10,
        3 => 8,
        4 => 6,
        5 => 12,
        9 => 16,
        10 => 12,
        _ => 2,
    }
}

/// The interrupt controller structure at `b[s]`.
pub open spec fn entry(b: Seq<u8>, s: int) -> MadtEntry {
    match b[s] {
        0 => MadtEntry::LocalApic {
            processor_uid: b[s + 2] as u32,
            apic_id: b[s + 3],
            flags: spec_u32(b, s + 4),
        },
        1 => MadtEntry::IoApic {
            id: b[s + 2],
            address: spec_u32(b, s + 4),
            gsi_base: spec_u32(b, s + 8),
        },
        2 => MadtEntry::InterruptSourceOverride {
            bus: b[s + 2],
            source: b[s + 3],
            gsi: spec_u32(b, s + 4),
            inti_flags: spec_u16(b, s + 8),
        },
        3 => MadtEntry::NmiSource { inti_flags: spec_u16(b, s + 2), gsi: spec_u32(b, s + 4) },
        4 => MadtEntry::LocalApicNmi {
            processor_uid: b[s + 2] as u32,
            inti_flags: spec_u16(b, s + 3),
            lint: b[s + 5],
        },
        5 => MadtEntry::LocalApicAddressOverride { local_apic_address: spec_u64(b, s + 4) },
        9 => MadtEntry::LocalX2Apic {
            x2apic_id: spec_u32(b, s + 4),
            flags: spec_u32(b, s + 8),
            processor_uid: spec_u32(b, s + 12),
        },
        10 => MadtEntry::LocalX2ApicNmi {
            inti_flags: spec_u16(b, s + 2),
            processor_uid: spec_u32(b, s + 4),
            lint: b[s + 8],
        },
        kind => MadtEntry::Other { kind },
    }
}

/// The x2APIC ID of the enabled processor that `e` describes, if it describes one: a local APIC or
/// x2APIC entry with `ENABLED`, whose ID isn't the broadcast ID.
pub open spec fn enabled_processor(e: MadtEntry) -> Option<u32> {
    match e {
        MadtEntry::LocalApic { apic_id, flags, .. } => if apic_id != u8::MAX && flags & ENABLED
            != 0 {
            Some(apic_id as u32)
        } else {
            None
        },
        MadtEntry::LocalX2Apic { x2apic_id, flags, .. } => if x2apic_id != u32::MAX && flags
            & ENABLED != 0 {
            Some(x2apic_id)
        } else {
            None
        },
        _ => None,
    }
}

/// Whether `e` describes a processor that the platform can turn on later: a local APIC or x2APIC
/// entry with `ONLINE_CAPABLE` and without `ENABLED`.
pub open spec fn comes_later(e: MadtEntry) -> bool {
    match e {
        MadtEntry::LocalApic { flags, .. } | MadtEntry::LocalX2Apic { flags, .. } => flags & ENABLED
            == 0 && flags & ONLINE_CAPABLE != 0,
        _ => false,
    }
}

pub open spec fn valid_madt(t: Seq<u8>) -> bool {
    &&& is_table(t, SIGNATURE@, FIXED_LEN as int)
    &&& entries_valid::<MadtKind>(t, FIXED_LEN as int, t.len() as int)
}

pub open spec fn madt_entries<'a>(t: &'a [u8]) -> Seq<MadtEntry> {
    entries::<MadtKind>(t, FIXED_LEN as int, t@.len() as int)
}

} // verus!
