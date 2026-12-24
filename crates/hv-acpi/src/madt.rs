// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The Multiple APIC Description Table (ACPI 6.5 §5.2.12): the processors' local APICs, the I/O
//! APICs, and how legacy interrupts and NMIs are wired.
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::Error;
use crate::bytes::{read_u16, read_u32, read_u64};
use crate::entries::{self, Entries, EntryKind};
use crate::sdt::{self, SdtHeader};
use vstd::prelude::*;

verus! {

pub const SIGNATURE: [u8; 4] = *b"APIC";

/// The size of the fixed part of the table, before the interrupt controller structures.
pub const FIXED_LEN: usize = 44;

/// `Flags`: the platform also has dual 8259 PICs.
pub const PCAT_COMPAT: u32 = 1 << 0;

/// `Flags` of a local APIC or x2APIC: the processor is usable.
pub const ENABLED: u32 = 1 << 0;

/// `Flags` of a local APIC or x2APIC without `ENABLED`: the platform can turn the processor on while
/// the operating system runs. Revision 5 of the MADT (ACPI 6.3) introduced it.
pub const ONLINE_CAPABLE: u32 = 1 << 1;

/// A validated MADT: its interrupt controller structures are well formed.
#[derive(Clone, Copy, Debug)]
pub struct Madt<'a> {
    bytes: &'a [u8],
}

impl<'a> Madt<'a> {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        spec::valid_madt(self.bytes@)
    }

    pub closed spec fn spec_table(self) -> &'a [u8] {
        self.bytes
    }

    pub fn parse(bytes: &'a [u8]) -> (r: Result<Self, Error>)
        ensures
            r is Ok <==> (sdt::spec::table_at(bytes@) matches Some(t) && spec::valid_madt(t)),
            r matches Ok(m) ==> sdt::spec::table_at(bytes@) == Some(m.spec_table()@),
    {
        let bytes = sdt::validate(bytes, SIGNATURE, FIXED_LEN)?;
        if !entries::validate::<MadtKind>(bytes, FIXED_LEN, bytes.len()) {
            return Err(Error::Entry);
        }
        Ok(Madt { bytes })
    }

    pub fn header(&self) -> (r: SdtHeader)
        ensures
            r == sdt::spec::spec_header(self.spec_table()@),
    {
        proof { use_type_invariant(self) }
        sdt::header(self.bytes)
    }

    /// `Local Interrupt Controller Address`: the 32-bit physical address of every processor's local
    /// APIC. A `LocalApicAddressOverride` entry, when the table has one, replaces it with a 64-bit
    /// address (ACPI 6.5 §5.2.12.8), so a caller that maps the local APIC must check
    /// [`Self::entries`] for one.
    pub fn local_apic_address(&self) -> (r: u32)
        ensures
            r == crate::bytes::spec::spec_u32(self.spec_table()@, 36),
    {
        proof { use_type_invariant(self) }
        read_u32(self.bytes, 36)
    }

    pub fn flags(&self) -> (r: u32)
        ensures
            r == crate::bytes::spec::spec_u32(self.spec_table()@, 40),
    {
        proof { use_type_invariant(self) }
        read_u32(self.bytes, 40)
    }

    /// The interrupt controller structures, in table order.
    pub fn entries(&self) -> (r: Entries<'a, MadtKind>)
        ensures
            r.spec_items() == spec::madt_entries(self.spec_table()),
    {
        proof { use_type_invariant(self) }
        Entries::new(self.bytes, FIXED_LEN, self.bytes.len())
    }
}

/// An interrupt controller structure (ACPI 6.5 §5.2.12.2 to §5.2.12.13).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MadtEntry {
    /// Type 0.
    LocalApic { processor_uid: u32, apic_id: u8, flags: u32 },
    /// Type 1.
    IoApic { id: u8, address: u32, gsi_base: u32 },
    /// Type 2: ISA interrupt `source` is wired to `gsi`.
    InterruptSourceOverride { bus: u8, source: u8, gsi: u32, inti_flags: u16 },
    /// Type 3.
    NmiSource { inti_flags: u16, gsi: u32 },
    /// Type 4: the NMI arrives on `lint` of the processor with this UID, or of all of them (0xff).
    LocalApicNmi { processor_uid: u32, inti_flags: u16, lint: u8 },
    /// Type 5: the 64-bit local APIC address that replaces the table's 32-bit one.
    LocalApicAddressOverride { local_apic_address: u64 },
    /// Type 9.
    LocalX2Apic { x2apic_id: u32, flags: u32, processor_uid: u32 },
    /// Type 0xa: like `LocalApicNmi`, with a 32-bit UID (0xffff_ffff: all processors).
    LocalX2ApicNmi { inti_flags: u16, processor_uid: u32, lint: u8 },
    /// A structure that hv doesn't interpret.
    Other { kind: u8 },
}

impl MadtEntry {
    /// The x2APIC ID of the enabled processor that the entry describes, if it describes one: a
    /// local APIC or x2APIC entry with `ENABLED`, whose ID isn't the broadcast ID, 0xff for an
    /// xAPIC and 0xffff_ffff for an x2APIC, which no processor has.
    pub fn enabled_processor(&self) -> (r: Option<u32>)
        ensures
            r == spec::enabled_processor(*self),
            r matches Some(id) ==> id != u32::MAX,
    {
        match *self {
            MadtEntry::LocalApic { apic_id, flags, .. } => {
                if apic_id != u8::MAX && flags & ENABLED != 0 {
                    Some(apic_id as u32)
                } else {
                    None
                }
            },
            MadtEntry::LocalX2Apic { x2apic_id, flags, .. } => {
                if x2apic_id != u32::MAX && flags & ENABLED != 0 {
                    Some(x2apic_id)
                } else {
                    None
                }
            },
            _ => None,
        }
    }

    /// Whether the entry describes a processor that the platform can turn on later: a local APIC
    /// or x2APIC entry with `ONLINE_CAPABLE` and without `ENABLED` (ACPI 6.5 §5.2.12.2), whatever
    /// its ID says.
    pub fn comes_later(&self) -> (r: bool)
        ensures
            r == spec::comes_later(*self),
    {
        match *self {
            MadtEntry::LocalApic { flags, .. } | MadtEntry::LocalX2Apic { flags, .. } => flags
                & ENABLED == 0 && flags & ONLINE_CAPABLE != 0,
            _ => false,
        }
    }
}

/// The interrupt controller structures of a MADT.
#[derive(Debug)]
pub struct MadtKind;

/// The size of the structures of type `kind`; just the header for the types hv doesn't interpret.
fn min_len(kind: u8) -> (r: usize)
    ensures
        r == spec::min_len(kind),
{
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

impl<'a> EntryKind<'a> for MadtKind {
    type Item = MadtEntry;

    open spec fn spec_wide() -> bool {
        false
    }

    fn wide() -> (r: bool) {
        false
    }

    open spec fn spec_valid(t: Seq<u8>, start: int, end: int) -> bool {
        end - start >= spec::min_len(t[start])
    }

    fn valid(t: &[u8], start: usize, end: usize) -> (r: bool) {
        end - start >= min_len(t[start])
    }

    open spec fn spec_decode(t: &'a [u8], start: int, end: int) -> MadtEntry {
        spec::entry(t@, start)
    }

    fn decode(t: &'a [u8], start: usize, _end: usize) -> (r: MadtEntry) {
        let s = start;
        match t[s] {
            0 => MadtEntry::LocalApic {
                processor_uid: t[s + 2] as u32,
                apic_id: t[s + 3],
                flags: read_u32(t, s + 4),
            },
            1 => MadtEntry::IoApic {
                id: t[s + 2],
                address: read_u32(t, s + 4),
                gsi_base: read_u32(t, s + 8),
            },
            2 => MadtEntry::InterruptSourceOverride {
                bus: t[s + 2],
                source: t[s + 3],
                gsi: read_u32(t, s + 4),
                inti_flags: read_u16(t, s + 8),
            },
            3 => MadtEntry::NmiSource { inti_flags: read_u16(t, s + 2), gsi: read_u32(t, s + 4) },
            4 => MadtEntry::LocalApicNmi {
                processor_uid: t[s + 2] as u32,
                inti_flags: read_u16(t, s + 3),
                lint: t[s + 5],
            },
            5 => MadtEntry::LocalApicAddressOverride { local_apic_address: read_u64(t, s + 4) },
            9 => MadtEntry::LocalX2Apic {
                x2apic_id: read_u32(t, s + 4),
                flags: read_u32(t, s + 8),
                processor_uid: read_u32(t, s + 12),
            },
            10 => MadtEntry::LocalX2ApicNmi {
                inti_flags: read_u16(t, s + 2),
                processor_uid: read_u32(t, s + 4),
                lint: t[s + 8],
            },
            kind => MadtEntry::Other { kind },
        }
    }
}

} // verus!
