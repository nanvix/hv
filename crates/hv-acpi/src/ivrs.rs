// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The I/O Virtualization Reporting Structure (AMD I/O Virtualization Technology (IOMMU)
//! Specification 48882 rev 3.11, §5.2): the IOMMUs, in IVHD blocks, and the memory that devices
//! use and that firmware asks the OS to treat specially, in IVMD blocks. The parser keeps the
//! fields raw: picking each IOMMU's block and refusing what hv can't drive or doesn't know is its
//! caller's.
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

pub mod devices;

use crate::Error;
use crate::bytes::{read_u16, read_u32, read_u64};
use crate::entries::{self, Entries, EntryKind};
use crate::sdt::{self, SdtHeader};
use devices::DeviceEntries;
use vstd::prelude::*;

verus! {

pub const SIGNATURE: [u8; 4] = *b"IVRS";

/// The size of the fixed part of the table, before the definition blocks.
pub const FIXED_LEN: usize = 48;

/// `IVinfo`'s `EFRSup`: the IOMMUs have extended feature registers. Without it, type 11h IVHDs
/// are reserved, and so is type 10h's feature reporting.
pub const EFR_SUP: u32 = 1 << 0;

/// `IVinfo`'s DMA remap support: firmware used the IOMMUs to protect memory from DMA before the
/// OS loaded, and devices' DMA should stay remapped.
pub const DMA_REMAP: u32 = 1 << 1;

/// A definition block's `Type`: an IVHD, which describes one IOMMU, in one of three formats.
pub const IVHD_10H: u8 = 0x10;

pub const IVHD_11H: u8 = 0x11;

pub const IVHD_40H: u8 = 0x40;

/// An IVMD, for every device, one device, or a range of DeviceIDs.
pub const IVMD_ALL: u8 = 0x20;

pub const IVMD_SELECT: u8 = 0x21;

pub const IVMD_RANGE: u8 = 0x22;

/// IVMDs for every device and for one device, like `IVMD_ALL` and `IVMD_SELECT`, that the
/// specification doesn't define. AMD's firmware code writes them with the same fields after a type
/// 40h IVHD, and type 50h also for a range of devices, whose last DeviceID it doesn't give (AGESA's
/// `IvrsIvmdrBlock` and `IvrsIvmdrBlockSingle`, in coreboot 4.12). Some notebooks' tables have type
/// 51h, as a copy of their type 21h block (#3047).
pub const IVMD_ALL_50H: u8 = 0x50;

pub const IVMD_SELECT_51H: u8 = 0x51;

/// Whether a block of type `kind` is an IVMD.
pub fn is_ivmd(kind: u8) -> (r: bool)
    ensures
        r == spec::is_ivmd(kind),
{
    kind == IVMD_ALL || kind == IVMD_SELECT || kind == IVMD_RANGE || kind == IVMD_ALL_50H || kind
        == IVMD_SELECT_51H
}

/// A validated IVRS table: each IVHD and IVMD holds its type's fields.
#[derive(Clone, Copy, Debug)]
pub struct Ivrs<'a> {
    bytes: &'a [u8],
}

impl<'a> Ivrs<'a> {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        spec::valid_ivrs(self.bytes@)
    }

    pub closed spec fn spec_table(self) -> &'a [u8] {
        self.bytes
    }

    pub fn parse(bytes: &'a [u8]) -> (r: Result<Self, Error>)
        ensures
            r is Ok <==> (sdt::spec::table_at(bytes@) matches Some(t) && spec::valid_ivrs(t)),
            r matches Ok(i) ==> sdt::spec::table_at(bytes@) == Some(i.spec_table()@),
    {
        let bytes = sdt::validate(bytes, SIGNATURE, FIXED_LEN)?;
        if !entries::validate::<BlockKind>(bytes, FIXED_LEN, bytes.len()) {
            return Err(Error::Entry);
        }
        Ok(Ivrs { bytes })
    }

    pub fn header(&self) -> (r: SdtHeader)
        ensures
            r == sdt::spec::spec_header(self.spec_table()@),
    {
        proof { use_type_invariant(self) }
        sdt::header(self.bytes)
    }

    /// `IVinfo` (Table 88): `EFR_SUP`, `DMA_REMAP`, HtAtsResv (bit 22), and the address widths
    /// GVAsize (7:5), PAsize (14:8), and VAsize (21:15).
    pub fn info(&self) -> (r: u32)
        ensures
            r == crate::bytes::spec::spec_u32(self.spec_table()@, 36),
    {
        proof { use_type_invariant(self) }
        read_u32(self.bytes, 36)
    }

    /// The definition blocks, in table order.
    pub fn blocks(&self) -> (r: Entries<'a, BlockKind>)
        ensures
            r.spec_items() == spec::blocks(self.spec_table()),
    {
        proof { use_type_invariant(self) }
        Entries::new(self.bytes, FIXED_LEN, self.bytes.len())
    }
}

/// An I/O Virtualization Definition Block (§5.2.2).
#[derive(Debug)]
pub enum Block<'a> {
    Ivhd(Ivhd<'a>),
    Ivmd(Ivmd),
    /// A block that hv doesn't interpret.
    Other { kind: u8 },
}

/// An I/O Virtualization Hardware Definition (§5.2.2.1): one IOMMU, and the devices that it
/// serves. Firmware may describe the same IOMMU in blocks of several types.
#[derive(Debug)]
pub struct Ivhd<'a> {
    /// `IVHD_10H`, `IVHD_11H`, or `IVHD_40H`.
    pub kind: u8,
    /// Features, and recommended settings for some of the IOMMU's controls (Tables 92 and 97).
    pub flags: u8,
    /// The IOMMU's own DeviceID.
    pub device_id: u16,
    /// Where the IOMMU's capability block lies in its function's configuration space.
    pub capability_offset: u16,
    /// The base of the IOMMU's MMIO registers.
    pub base_address: u64,
    pub segment: u16,
    /// `IOMMU info` (Table 93): the UnitID (12:8) and the event log's MSI number (4:0).
    pub info: u16,
    /// The field at offset 20: type 10h's IOMMU Feature Reporting (Table 94), or the IOMMU
    /// Attributes of types 11h and 40h (Tables 98 and 102).
    pub features: u32,
    /// Types 11h and 40h: the image of the Extended Feature Register (MMIO offset 0030h).
    pub efr: Option<u64>,
    /// Types 11h and 40h: the image of the Extended Feature 2 Register (MMIO offset 01A0h).
    pub efr2: Option<u64>,
    pub entries: DeviceEntries<'a>,
}

/// An I/O Virtualization Memory Definition (§5.2.2.2): memory that devices use, which firmware
/// asks the OS to map one to one, to keep from devices, or to exclude from translation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ivmd {
    /// `IVMD_ALL`, `IVMD_SELECT`, `IVMD_RANGE`, `IVMD_ALL_50H`, or `IVMD_SELECT_51H`.
    pub kind: u8,
    /// `Flags` (Table 113): Unity (bit 0), IR (1), IW (2), and ExclusionRange (3), which makes the
    /// others moot.
    pub flags: u8,
    /// `IVMD_SELECT`'s or `IVMD_SELECT_51H`'s device, or the first DeviceID of `IVMD_RANGE`'s range,
    /// or of `IVMD_ALL_50H`'s, if that block is for a range.
    pub device_id: u16,
    /// The last DeviceID of `IVMD_RANGE`'s range, inclusive.
    pub last_device_id: u16,
    /// The PCI segment of the DeviceIDs.
    pub segment: u16,
    pub start_address: u64,
    /// The range's size in bytes, which the OS may round up to 4 KiB.
    pub length: u64,
}

/// The definition blocks of an IVRS table.
#[derive(Debug)]
pub struct BlockKind;

impl<'a> EntryKind<'a> for BlockKind {
    type Item = Block<'a>;

    open spec fn spec_wide() -> bool {
        true
    }

    fn wide() -> (r: bool) {
        true
    }

    open spec fn spec_valid(t: Seq<u8>, start: int, end: int) -> bool {
        spec::valid_block(t, start, end)
    }

    fn valid(t: &[u8], start: usize, end: usize) -> (r: bool) {
        let kind = t[start];
        if kind == IVHD_10H || kind == IVHD_11H || kind == IVHD_40H {
            let fixed = if kind == IVHD_10H {
                24
            } else {
                40
            };
            end - start >= fixed && devices::validate(t, start + fixed, end)
        } else if is_ivmd(kind) {
            end - start >= 32
        } else {
            true
        }
    }

    open spec fn spec_decode(t: &'a [u8], start: int, end: int) -> Block<'a> {
        spec::block(t, start, end)
    }

    fn decode(t: &'a [u8], start: usize, end: usize) -> (r: Block<'a>) {
        let kind = t[start];
        if kind == IVHD_10H || kind == IVHD_11H || kind == IVHD_40H {
            let (fixed, efr, efr2) = if kind == IVHD_10H {
                (24, None, None)
            } else {
                (40, Some(read_u64(t, start + 24)), Some(read_u64(t, start + 32)))
            };
            Block::Ivhd(
                Ivhd {
                    kind,
                    flags: t[start + 1],
                    device_id: read_u16(t, start + 4),
                    capability_offset: read_u16(t, start + 6),
                    base_address: read_u64(t, start + 8),
                    segment: read_u16(t, start + 16),
                    info: read_u16(t, start + 18),
                    features: read_u32(t, start + 20),
                    efr,
                    efr2,
                    entries: DeviceEntries::new(t, start + fixed, end),
                },
            )
        } else if is_ivmd(kind) {
            Block::Ivmd(
                Ivmd {
                    kind,
                    flags: t[start + 1],
                    device_id: read_u16(t, start + 4),
                    last_device_id: read_u16(t, start + 6),
                    segment: read_u16(t, start + 8),
                    start_address: read_u64(t, start + 16),
                    length: read_u64(t, start + 24),
                },
            )
        } else {
            Block::Other { kind }
        }
    }
}

} // verus!
