// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The System Resource Affinity Table (ACPI 6.5 §5.2.16): which proximity domain (NUMA node) each
//! processor and memory range belongs to.
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::Error;
use crate::bytes::{read_u32, read_u64};
use crate::entries::{self, Entries, EntryKind};
use crate::sdt::{self, SdtHeader};
use vstd::prelude::*;

verus! {

pub const SIGNATURE: [u8; 4] = *b"SRAT";

/// The size of the fixed part of the table, before the affinity structures.
pub const FIXED_LEN: usize = 48;

/// `Flags` of every affinity structure: the entry is in use.
pub const ENABLED: u32 = 1 << 0;

/// `Flags` of a memory affinity structure: the range can be hot-plugged.
pub const HOT_PLUGGABLE: u32 = 1 << 1;

/// `Flags` of a memory affinity structure: the range is non-volatile.
pub const NON_VOLATILE: u32 = 1 << 2;

/// A validated SRAT: its affinity structures are well formed.
#[derive(Clone, Copy, Debug)]
pub struct Srat<'a> {
    bytes: &'a [u8],
}

impl<'a> Srat<'a> {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        spec::valid_srat(self.bytes@)
    }

    pub closed spec fn spec_table(self) -> &'a [u8] {
        self.bytes
    }

    pub fn parse(bytes: &'a [u8]) -> (r: Result<Self, Error>)
        ensures
            r is Ok <==> (sdt::spec::table_at(bytes@) matches Some(t) && spec::valid_srat(t)),
            r matches Ok(s) ==> sdt::spec::table_at(bytes@) == Some(s.spec_table()@),
    {
        let bytes = sdt::validate(bytes, SIGNATURE, FIXED_LEN)?;
        if !entries::validate::<SratKind>(bytes, FIXED_LEN, bytes.len()) {
            return Err(Error::Entry);
        }
        Ok(Srat { bytes })
    }

    pub fn header(&self) -> (r: SdtHeader)
        ensures
            r == sdt::spec::spec_header(self.spec_table()@),
    {
        proof { use_type_invariant(self) }
        sdt::header(self.bytes)
    }

    /// The affinity structures, in table order.
    pub fn entries(&self) -> (r: Entries<'a, SratKind>)
        ensures
            r.spec_items() == spec::srat_entries(self.spec_table()),
    {
        proof { use_type_invariant(self) }
        Entries::new(self.bytes, FIXED_LEN, self.bytes.len())
    }
}

/// An affinity structure (ACPI 6.5 §5.2.16.1 to §5.2.16.3). In a revision-1 SRAT, proximity domains
/// are 8 bits wide, and the bytes that later revisions use for bits 31:8 are reserved and ignored.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SratEntry {
    /// Type 0.
    LocalApicAffinity {
        proximity_domain: u32,
        apic_id: u8,
        flags: u32,
        sapic_eid: u8,
        clock_domain: u32,
    },
    /// Type 1.
    MemoryAffinity { proximity_domain: u32, base: u64, length: u64, flags: u32 },
    /// Type 2.
    LocalX2ApicAffinity { proximity_domain: u32, x2apic_id: u32, flags: u32, clock_domain: u32 },
    /// A structure that hv doesn't interpret.
    Other { kind: u8 },
}

/// The affinity structures of an SRAT.
#[derive(Debug)]
pub struct SratKind;

fn min_len(kind: u8) -> (r: usize)
    ensures
        r == spec::min_len(kind),
{
    match kind {
        0 => 16,
        1 => 40,
        2 => 24,
        _ => 2,
    }
}

impl<'a> EntryKind<'a> for SratKind {
    type Item = SratEntry;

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

    open spec fn spec_decode(t: &'a [u8], start: int, end: int) -> SratEntry {
        spec::entry(t@, start)
    }

    fn decode(t: &'a [u8], start: usize, _end: usize) -> (r: SratEntry) {
        let s = start;
        match t[s] {
            0 => SratEntry::LocalApicAffinity {
                proximity_domain: if t[8] >= 2 {
                    (t[s + 2] as u32) | ((t[s + 9] as u32) << 8) | ((t[s + 10] as u32) << 16) | ((
                    t[s + 11] as u32) << 24)
                } else {
                    t[s + 2] as u32
                },
                apic_id: t[s + 3],
                flags: read_u32(t, s + 4),
                sapic_eid: t[s + 8],
                clock_domain: read_u32(t, s + 12),
            },
            1 => SratEntry::MemoryAffinity {
                proximity_domain: if t[8] >= 2 {
                    read_u32(t, s + 2)
                } else {
                    t[s + 2] as u32
                },
                base: read_u64(t, s + 8),
                length: read_u64(t, s + 16),
                flags: read_u32(t, s + 28),
            },
            2 => SratEntry::LocalX2ApicAffinity {
                proximity_domain: read_u32(t, s + 4),
                x2apic_id: read_u32(t, s + 8),
                flags: read_u32(t, s + 12),
                clock_domain: read_u32(t, s + 16),
            },
            kind => SratEntry::Other { kind },
        }
    }
}

} // verus!
