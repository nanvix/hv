// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The DMA Remapping Reporting table (VT-d specification 4.1, chapter 8): the remapping hardware
//! units, the memory regions that devices keep using for DMA, and the root ports that support ATS.
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::Error;
use crate::bytes::{read_u16, read_u64};
use crate::entries::{self, Entries, EntryKind};
use crate::sdt::{self, SdtHeader};
use vstd::prelude::*;

verus! {

pub const SIGNATURE: [u8; 4] = *b"DMAR";

/// The size of the fixed part of the table, before the remapping structures.
pub const FIXED_LEN: usize = 48;

/// `Flags`: the platform supports interrupt remapping.
pub const INTR_REMAP: u8 = 1 << 0;

/// `Flags`: firmware asks the OS not to enable x2APIC mode.
pub const X2APIC_OPT_OUT: u8 = 1 << 1;

/// `Flags` (`DMA_CTRL_PLATFORM_OPT_IN_FLAG`): firmware reports that, when it hands control to the
/// OS, platform-initiated DMA is restricted to the RMRR regions. The flag doesn't say that DMA
/// remapping is enabled, so it's no evidence that VT-d already protects memory.
pub const DMA_CTRL_PLATFORM_OPT_IN: u8 = 1 << 2;

/// A remapping structure's `Type`.
pub const DRHD: u16 = 0;

/// `Flags` of a DRHD: the unit covers every PCI device in its segment that no other unit lists.
pub const INCLUDE_PCI_ALL: u8 = 1 << 0;

/// A validated DMAR table: its remapping structures are well formed.
#[derive(Clone, Copy, Debug)]
pub struct Dmar<'a> {
    bytes: &'a [u8],
}

impl<'a> Dmar<'a> {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        spec::valid_dmar(self.bytes@)
    }

    pub closed spec fn spec_table(self) -> &'a [u8] {
        self.bytes
    }

    pub fn parse(bytes: &'a [u8]) -> (r: Result<Self, Error>)
        ensures
            r is Ok <==> (sdt::spec::table_at(bytes@) matches Some(t) && spec::valid_dmar(t)),
            r matches Ok(d) ==> sdt::spec::table_at(bytes@) == Some(d.spec_table()@),
    {
        let bytes = sdt::validate(bytes, SIGNATURE, FIXED_LEN)?;
        if !entries::validate::<RemappingKind>(bytes, FIXED_LEN, bytes.len()) {
            return Err(Error::Entry);
        }
        Ok(Dmar { bytes })
    }

    pub fn header(&self) -> (r: SdtHeader)
        ensures
            r == sdt::spec::spec_header(self.spec_table()@),
    {
        proof { use_type_invariant(self) }
        sdt::header(self.bytes)
    }

    /// `Host Address Width`: the platform's maximum DMA physical address width, minus one.
    pub fn host_address_width(&self) -> (r: u8)
        ensures
            r == self.spec_table()@[36],
    {
        proof { use_type_invariant(self) }
        self.bytes[36]
    }

    pub fn flags(&self) -> (r: u8)
        ensures
            r == self.spec_table()@[37],
    {
        proof { use_type_invariant(self) }
        self.bytes[37]
    }

    /// The remapping structures, in table order.
    pub fn structures(&self) -> (r: Entries<'a, RemappingKind>)
        ensures
            r.spec_items() == spec::structures(self.spec_table()),
    {
        proof { use_type_invariant(self) }
        Entries::new(self.bytes, FIXED_LEN, self.bytes.len())
    }
}

/// A remapping structure (VT-d 4.1 §8.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RemappingStructure {
    Drhd(Drhd),
    /// A structure that hv doesn't interpret, such as an RHSA, ANDD, SATC, or SIDP.
    Other { kind: u16 },
}

/// A DMA Remapping Hardware Unit Definition (VT-d 4.1 §8.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Drhd {
    pub flags: u8,
    /// Bits 3:0: the register set spans 2^N 4-KiB pages.
    pub size: u8,
    pub segment: u16,
    pub register_base: u64,
}

/// The remapping structures of a DMAR table.
#[derive(Debug)]
pub struct RemappingKind;

impl<'a> EntryKind<'a> for RemappingKind {
    type Item = RemappingStructure;

    open spec fn spec_wide() -> bool {
        true
    }

    fn wide() -> (r: bool) {
        true
    }

    open spec fn spec_valid(t: Seq<u8>, start: int, end: int) -> bool {
        spec::valid_structure(t, start, end)
    }

    fn valid(t: &[u8], start: usize, end: usize) -> (r: bool) {
        read_u16(t, start) != DRHD || end - start >= 16
    }

    open spec fn spec_decode(t: &'a [u8], start: int, end: int) -> RemappingStructure {
        spec::structure(t@, start)
    }

    fn decode(t: &'a [u8], start: usize, _end: usize) -> (r: RemappingStructure) {
        match read_u16(t, start) {
            DRHD => RemappingStructure::Drhd(
                Drhd {
                    flags: t[start + 4],
                    size: t[start + 5],
                    segment: read_u16(t, start + 6),
                    register_base: read_u64(t, start + 8),
                },
            ),
            kind => RemappingStructure::Other { kind },
        }
    }
}

} // verus!
