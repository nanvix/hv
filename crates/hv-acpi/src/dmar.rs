// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The DMA Remapping Reporting table (VT-d specification 4.1, chapter 8): the remapping hardware
//! units, the memory regions that devices keep using for DMA, and the root ports that support ATS.
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::Error;
use crate::bytes::{read_u16, read_u64};
use crate::entries::{self, Entries, EntryKind};
use crate::records::{RecordKind, Records};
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

pub const RMRR: u16 = 1;

pub const ATSR: u16 = 2;

/// `Flags` of a DRHD: the unit covers every PCI device in its segment that no other unit lists.
pub const INCLUDE_PCI_ALL: u8 = 1 << 0;

/// `Flags` of an ATSR: every root port in the segment supports ATS.
pub const ALL_PORTS: u8 = 1 << 0;

/// A device scope's `Type`.
pub const SCOPE_PCI_ENDPOINT: u8 = 1;

pub const SCOPE_PCI_SUB_HIERARCHY: u8 = 2;

pub const SCOPE_IOAPIC: u8 = 3;

pub const SCOPE_MSI_CAPABLE_HPET: u8 = 4;

pub const SCOPE_ACPI_NAMESPACE_DEVICE: u8 = 5;

/// A validated DMAR table: its remapping structures and their device scopes are well formed.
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
#[derive(Debug)]
pub enum RemappingStructure<'a> {
    Drhd(Drhd<'a>),
    Rmrr(Rmrr<'a>),
    Atsr(Atsr<'a>),
    /// A structure that hv doesn't interpret, such as an RHSA, ANDD, SATC, or SIDP.
    Other { kind: u16 },
}

/// A DMA Remapping Hardware Unit Definition (VT-d 4.1 §8.3).
#[derive(Debug)]
pub struct Drhd<'a> {
    pub flags: u8,
    /// Bits 3:0: the register set spans 2^N 4-KiB pages.
    pub size: u8,
    pub segment: u16,
    pub register_base: u64,
    pub scopes: DeviceScopes<'a>,
}

/// A Reserved Memory Region Reporting structure (VT-d 4.1 §8.4): memory that the devices in
/// `scopes` keep using for DMA.
#[derive(Debug)]
pub struct Rmrr<'a> {
    pub segment: u16,
    pub base: u64,
    /// The region's last byte.
    pub limit: u64,
    pub scopes: DeviceScopes<'a>,
}

/// A Root Port ATS Capability Reporting structure (VT-d 4.1 §8.5).
#[derive(Debug)]
pub struct Atsr<'a> {
    pub flags: u8,
    pub segment: u16,
    pub scopes: DeviceScopes<'a>,
}

/// The remapping structures of a DMAR table.
#[derive(Debug)]
pub struct RemappingKind;

impl<'a> EntryKind<'a> for RemappingKind {
    type Item = RemappingStructure<'a>;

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
        let scopes = match read_u16(t, start) {
            DRHD => 16,
            RMRR => 24,
            ATSR => 8,
            _ => return true,
        };
        end - start >= scopes && entries::validate::<ScopeKind>(t, start + scopes, end)
    }

    open spec fn spec_decode(t: &'a [u8], start: int, end: int) -> RemappingStructure<'a> {
        spec::structure(t, start, end)
    }

    fn decode(t: &'a [u8], start: usize, end: usize) -> (r: RemappingStructure<'a>) {
        match read_u16(t, start) {
            DRHD => RemappingStructure::Drhd(
                Drhd {
                    flags: t[start + 4],
                    size: t[start + 5],
                    segment: read_u16(t, start + 6),
                    register_base: read_u64(t, start + 8),
                    scopes: Entries::new(t, start + 16, end),
                },
            ),
            RMRR => RemappingStructure::Rmrr(
                Rmrr {
                    segment: read_u16(t, start + 6),
                    base: read_u64(t, start + 8),
                    limit: read_u64(t, start + 16),
                    scopes: Entries::new(t, start + 24, end),
                },
            ),
            ATSR => RemappingStructure::Atsr(
                Atsr {
                    flags: t[start + 4],
                    segment: read_u16(t, start + 6),
                    scopes: Entries::new(t, start + 8, end),
                },
            ),
            kind => RemappingStructure::Other { kind },
        }
    }
}

pub type DeviceScopes<'a> = Entries<'a, ScopeKind>;

/// A device scope (VT-d 4.1 §8.3.1): a device, or a PCI sub-hierarchy, that a remapping structure
/// applies to.
#[derive(Debug)]
pub struct DeviceScope<'a> {
    /// One of the `SCOPE_*` types.
    pub kind: u8,
    pub flags: u8,
    /// The I/O APIC ID, the HPET number, or the ACPI device number.
    pub enumeration_id: u8,
    pub start_bus: u8,
    /// The (device, function) hops from `start_bus` to the device.
    pub path: Records<'a, PathKind>,
}

/// The device scopes of a remapping structure.
#[derive(Debug)]
pub struct ScopeKind;

impl<'a> EntryKind<'a> for ScopeKind {
    type Item = DeviceScope<'a>;

    open spec fn spec_wide() -> bool {
        false
    }

    fn wide() -> (r: bool) {
        false
    }

    open spec fn spec_valid(t: Seq<u8>, start: int, end: int) -> bool {
        end - start >= 6
    }

    fn valid(_t: &[u8], start: usize, end: usize) -> (r: bool) {
        end - start >= 6
    }

    open spec fn spec_decode(t: &'a [u8], start: int, end: int) -> DeviceScope<'a> {
        spec::scope(t, start, end)
    }

    fn decode(t: &'a [u8], start: usize, end: usize) -> (r: DeviceScope<'a>) {
        proof { proofs::lemma_path_fits(start as int, end as int) }
        DeviceScope {
            kind: t[start],
            flags: t[start + 2],
            enumeration_id: t[start + 4],
            start_bus: t[start + 5],
            path: Records::new(t, start + 6, (end - start - 6) / 2),
        }
    }
}

/// One hop of a device-scope path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PathEntry {
    pub device: u8,
    pub function: u8,
}

/// The hops of a device-scope path.
#[derive(Debug)]
pub struct PathKind;

impl RecordKind for PathKind {
    type Item = PathEntry;

    open spec fn spec_size() -> nat {
        2
    }

    fn size() -> (r: usize) {
        2
    }

    open spec fn spec_decode(t: Seq<u8>, pos: int) -> PathEntry {
        PathEntry { device: t[pos], function: t[pos + 1] }
    }

    fn decode(t: &[u8], pos: usize) -> (r: PathEntry) {
        PathEntry { device: t[pos], function: t[pos + 1] }
    }
}

} // verus!
