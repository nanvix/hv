// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! `bootinfo.bin`: hvloader's record of a boot, written right before it hands the machine over to
//! hv or, in the ladder's native stage, to the root's kernel. It holds the BootInfo record that hv
//! gets, and what hv's boot checks read from the firmware and the hardware, so that a host replay
//! of those checks sees what hv saw (docs/bare-metal.md).
//!
//! A record is [`MAGIC`], then sections, back to back. A section is a `u32` tag, a `u32` length,
//! and that many bytes, its payload; every integer is little-endian. A record has each tag at most
//! once, in any order, and ends with the empty section of [`Tag::END`] if it holds every section
//! that its writer meant to write. Without it, the record was cut short, or its writer left a
//! section out, and readers use the whole sections, but can't take a missing one as the machine's
//! lack of it. Readers skip the tags that they don't know, so a section's layout never changes:
//! new contents get a new tag.
//!
//! | Tag | Section | Payload |
//! |---|---|---|
//! | 0 | [`Tag::END`] | Empty: the record is complete |
//! | 1 | [`Tag::BOOT_INFO`] | The record's physical address, a `u64`, then the [`BootInfo`] record that hv gets, byte for byte |
//! | 2 | [`Tag::MEMORY_MAP`] | The descriptors' size and version, each a `u32`, then the descriptors, as the firmware's GetMemoryMap returned them: on an hv boot, the map that BootInfo's `memory_map` locates |
//! | 3 | [`Tag::DMAR`] | The ACPI DMAR table, as the XSDT locates it |
//! | 4 | [`Tag::CPUID`] | [`Cpuid`] entries, from the bootstrap processor |
//! | 5 | [`Tag::VMX`] | [`Reading`]s of the MSRs that hv-vmx's capability discovery reads, where it reads them |
//! | 6 | [`Tag::LOCKS`] | [`Reading`]s of the host bridge's configuration space, and of the MSRs that hv's lock check reads |
//! | 7 | [`Tag::CMDLINE`] | The root's command line with its NUL: the bytes that BootInfo's `root.cmdline` locates |
//! | 8 | [`Tag::VTD`] | A [`VtdUnit`] for each of the DMAR's hardware units, read right before the hand-over |
//! | 9 | [`Tag::MTRRS`] | [`Reading`]s of the MTRRs: IA32_MTRRCAP, IA32_MTRR_DEF_TYPE, the fixed ranges where MTRRCAP lists them, and each variable range that it counts |
//! | 10 | [`Tag::VTD_QUEUES`] | A [`VtdQueue`] for each of the DMAR's hardware units |
//! | 11 | [`Tag::WATCHDOG`] | [`Reading`]s of the platform watchdog's (the TCO's) registers, read before hvloader clears their status bits and arms it: TCO1_STS, TCO2_STS, and TCO1_CNT, and GCS ([`tco`]) |
//! | 12 | [`Tag::WATCHDOG_ARMED`] | [`Reading`]s of the platform watchdog as hvloader left it once it armed it, or tried to, right before hand-over: TCO1_CNT, TCO_TMR, and GCS ([`tco`]) |
//! | 13 | [`Tag::VTD_BASES`] | [`Reading`]s of the registers that place the processor's own VT-d units, which hv compares the DMAR with; empty on a host bridge that hv doesn't know, or whose MCHBAR is off |
//!
//! A native boot, which starts the root's kernel without hv, has no sections 1 and 7, and a boot
//! without a TCO that hvloader finds has no sections 11 and 12. hvloader writes the record once
//! before it arms the watchdog and again after, so a record with the end marker but without
//! section 12 is one of a boot that never got past arming it, or whose second write failed.
//! hvloader.log may not tell which: hvloader saves it before it writes the record, and again only
//! where it powers the machine off, as when arming fails, so a boot that goes on shows a failed
//! write on the console only. hvloader runs on the firmware's exception handlers, so it reads only
//! the MSRs that the processor enumerates: a register without a reading wasn't read.

use core::marker::PhantomData;
use core::slice::ChunksExact;
use core::{mem, ptr, slice};

use hv_abi::boot::BootInfo;

/// A record's first bytes.
pub const MAGIC: [u8; 8] = *b"HVBMREC1";

/// The size of a section's tag and length, before its payload.
const HEADER: usize = 8;

/// A section's tag.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tag(pub u32);

impl Tag {
    pub const END: Self = Self(0);
    pub const BOOT_INFO: Self = Self(1);
    pub const MEMORY_MAP: Self = Self(2);
    pub const DMAR: Self = Self(3);
    pub const CPUID: Self = Self(4);
    pub const VMX: Self = Self(5);
    pub const LOCKS: Self = Self(6);
    pub const CMDLINE: Self = Self(7);
    pub const VTD: Self = Self(8);
    pub const MTRRS: Self = Self(9);
    pub const VTD_QUEUES: Self = Self(10);
    pub const WATCHDOG: Self = Self(11);
    pub const WATCHDOG_ARMED: Self = Self(12);
    pub const VTD_BASES: Self = Self(13);
}

/// An entry of a section that holds an array of them, each encoded in [`Entry::SIZE`] bytes.
pub trait Entry: Sized {
    const SIZE: usize;

    /// Encodes the entry into `bytes`, which are [`Entry::SIZE`] long.
    fn encode(&self, bytes: &mut [u8]);

    /// Decodes an entry from `bytes`, which are [`Entry::SIZE`] long.
    fn decode(bytes: &[u8]) -> Self;
}

/// Defines an [`Entry`] of little-endian integers, encoded in the order of its fields.
macro_rules! entry {
    ($(#[$doc:meta])* $name:ident { $($field:ident: $ty:ident),* $(,)? }) => {
        $(#[$doc])*
        #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
        pub struct $name {
            $(pub $field: $ty,)*
        }

        impl Entry for $name {
            const SIZE: usize = 0 $(+ size_of::<$ty>())*;

            fn encode(&self, bytes: &mut [u8]) {
                let mut out = Out(bytes);
                $(out.put(&self.$field.to_le_bytes());)*
            }

            fn decode(bytes: &[u8]) -> Self {
                let mut bytes = In(bytes);
                Self { $($field: $ty::from_le_bytes(bytes.take()),)* }
            }
        }
    };
}

entry! {
    /// What CPUID returned for a leaf and a subleaf: six `u32`s, in this order.
    Cpuid { leaf: u32, subleaf: u32, eax: u32, ebx: u32, ecx: u32, edx: u32 }
}

entry! {
    /// A register's value: where the register is, [`Reading::HOST_BRIDGE`], [`Reading::MSR`],
    /// [`Reading::TCO`], [`Reading::RCBA`], [`Reading::CONFIG`], or [`Reading::MCHBAR`], and its
    /// index there, each a `u32`, then the value, a `u64`.
    Reading { space: u32, index: u32, value: u64 }
}

impl Reading {
    /// The doubleword at the offset `index` of the host bridge's PCI configuration space (bus 0,
    /// device 0, function 0), through the legacy configuration ports.
    pub const HOST_BRIDGE: u32 = 1;
    /// The model-specific register `index`.
    pub const MSR: u32 = 2;
    /// The TCO's I/O register at the offset `index` from its base, TCOBASE: TCO1_STS at 04h,
    /// TCO2_STS at 06h, TCO1_CNT at 08h, and TCO_TMR at 12h, each 16 bits wide.
    pub const TCO: u32 = 3;
    /// The chipset's 32-bit register at the offset `index` of its root complex's register block
    /// (RCBA): GCS at 3410h.
    pub const RCBA: u32 = 4;
    /// A doubleword of the PCI configuration space of a function on bus 0, through the legacy
    /// configuration ports, at [`Reading::config`]'s index.
    pub const CONFIG: u32 = 5;
    /// The quadword at the offset `index` of the window that the host bridge's MCHBAR places.
    pub const MCHBAR: u32 = 6;

    /// The index in [`Reading::CONFIG`] of the doubleword at `offset`, in bits 7:0, of `function`,
    /// its device in bits 15:11 and its function in bits 10:8.
    pub const fn config(function: u8, offset: u8) -> u32 {
        (function as u32) << 8 | offset as u32
    }
}

/// The platform watchdog's registers, by their indices in [`Reading::TCO`] and [`Reading::RCBA`]
/// readings, and their bits that tell whether its second timeout reset the machine (Intel's ICH9
/// datasheet, 316972, §13.9 to §13.10). TCO2_STS's SECOND_TO_STS shows that the timer ran out a
/// second time since something last cleared the bit. That resets the machine only while GCS's
/// NO_REBOOT is clear, and the timer runs only while TCO1_CNT's TMR_HLT is clear, as section 12
/// shows of a boot that hvloader handed over.
pub mod tco {
    pub const TCO1_STS: u32 = 0x04;
    pub const TCO2_STS: u32 = 0x06;
    pub const TCO1_CNT: u32 = 0x08;
    pub const TCO_TMR: u32 = 0x12;
    pub const GCS: u32 = 0x3410;
    pub const SECOND_TO_STS: u64 = 1 << 1;
    pub const TMR_HLT: u64 = 1 << 11;
    pub const NO_REBOOT: u64 = 1 << 5;
}

entry! {
    /// A VT-d hardware unit's registers, by their names in the VT-d specification, after the
    /// register base that the DMAR gives, in this order: the base, CAP and ECAP, each a `u64`;
    /// VER, GSTS and PMEN, each a `u32`, then a `u32` of 0; RTADDR, a `u64`; PLMBASE and PLMLIMIT,
    /// each a `u32`; and PHMBASE and PHMLIMIT, each a `u64`. The protected-memory ranges'
    /// registers are 0 where CAP doesn't report them.
    VtdUnit {
        base: u64, cap: u64, ecap: u64, ver: u32, gsts: u32, pmen: u32, reserved: u32,
        rtaddr: u64, plmbase: u32, plmlimit: u32, phmbase: u64, phmlimit: u64,
    }
}

entry! {
    /// A VT-d hardware unit's invalidation queue, as the firmware left it: the unit's register
    /// base, then IQH, IQT, and IQA, each a `u64`, which are 0 where ECAP doesn't report queued
    /// invalidation.
    VtdQueue { base: u64, iqh: u64, iqt: u64, iqa: u64 }
}

/// The payload of [`Tag::MEMORY_MAP`]'s section.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemoryMap<'a> {
    /// The distance between descriptors, in bytes.
    pub descriptor_size: u32,
    /// The descriptors' format.
    pub descriptor_version: u32,
    pub descriptors: &'a [u8],
}

/// Why a writer leaves a section out of its record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rejected {
    /// The buffer has no room for the section, short of the end marker's.
    Full,
    /// The record has the tag's section already, or the tag isn't one that a writer writes: from
    /// 1 to 63. The end marker's is [`Writer::finish`]'s.
    Tag,
}

/// Writes a record into a buffer, a whole section at a time. It keeps the buffer's last bytes for
/// the end marker, so that a record whose sections fill the buffer still ends complete. Once it
/// rejects a section, it leaves the end marker out, so that the record shows that it lacks one.
pub struct Writer<'a> {
    buffer: &'a mut [u8],
    len: usize,
    /// The tags of the sections in the record, as bits.
    tags: u64,
    /// Whether the writer rejected a section.
    rejected: bool,
}

/// The payload of the section that a [`Writer`] is writing.
pub struct Payload<'w, 'a>(&'w mut Writer<'a>);

impl<'a> Writer<'a> {
    /// Starts a record in `buffer`, with the magic, if the buffer has room for it and the end
    /// marker.
    pub fn new(buffer: &'a mut [u8]) -> Result<Self, Rejected> {
        if buffer.len() < MAGIC.len() + HEADER {
            return Err(Rejected::Full);
        }
        let mut writer = Self {
            buffer,
            len: 0,
            tags: 0,
            rejected: false,
        };
        writer.reserve(MAGIC.len())?.copy_from_slice(&MAGIC);
        Ok(writer)
    }

    /// Appends the section of `tag`, with what `write` puts in its payload. If the writer rejects
    /// the section, the record stays as it was, but for its end marker.
    pub fn section(
        &mut self,
        tag: Tag,
        write: impl FnOnce(&mut Payload<'_, 'a>) -> Result<(), Rejected>,
    ) -> Result<(), Rejected> {
        let section = self.try_section(tag, write);
        self.rejected |= section.is_err();
        section
    }

    fn try_section(
        &mut self,
        tag: Tag,
        write: impl FnOnce(&mut Payload<'_, 'a>) -> Result<(), Rejected>,
    ) -> Result<(), Rejected> {
        let bit = (1u64.checked_shl(tag.0))
            .filter(|bit| tag != Tag::END && self.tags & bit == 0)
            .ok_or(Rejected::Tag)?;
        let start = self.len;
        let written = self.reserve(HEADER).map(drop);
        let length = written
            .and_then(|()| write(&mut Payload(self)))
            .and_then(|()| u32::try_from(self.len - start - HEADER).map_err(|_| Rejected::Full));
        let length = length.inspect_err(|_| self.len = start)?;
        let mut header = Out(&mut self.buffer[start..start + HEADER]);
        header.put(&tag.0.to_le_bytes());
        header.put(&length.to_le_bytes());
        self.tags |= bit;
        Ok(())
    }

    /// Appends [`Tag::BOOT_INFO`]'s section: `info`, at the physical address `address`.
    pub fn boot_info(&mut self, address: u64, info: &BootInfo) -> Result<(), Rejected> {
        // SAFETY: hv_abi::boot lays BootInfo out with explicit padding only, so each of its
        // size_of::<BootInfo>() bytes is initialized.
        let bytes = unsafe {
            slice::from_raw_parts(ptr::from_ref(info).cast::<u8>(), size_of::<BootInfo>())
        };
        self.section(Tag::BOOT_INFO, |payload| {
            payload.put(&address.to_le_bytes())?;
            payload.put(bytes)
        })
    }

    /// Appends [`Tag::MEMORY_MAP`]'s section.
    pub fn memory_map(&mut self, map: &MemoryMap<'_>) -> Result<(), Rejected> {
        self.section(Tag::MEMORY_MAP, |payload| {
            payload.put(&map.descriptor_size.to_le_bytes())?;
            payload.put(&map.descriptor_version.to_le_bytes())?;
            payload.put(map.descriptors)
        })
    }

    /// Ends the record with [`Tag::END`]'s empty section, unless the writer rejected a section, and
    /// returns it.
    pub fn finish(self) -> &'a [u8] {
        let Self {
            buffer,
            len,
            rejected,
            ..
        } = self;
        if rejected {
            return &buffer[..len];
        }
        let mut end = Out(&mut buffer[len..len + HEADER]);
        end.put(&Tag::END.0.to_le_bytes());
        end.put(&0u32.to_le_bytes());
        &buffer[..len + HEADER]
    }

    /// Returns the record without the end marker, for a writer that doesn't write every section
    /// yet: readers then take a section that it lacks as unknown, not as the machine's lack of it.
    pub fn unfinished(self) -> &'a [u8] {
        let Self { buffer, len, .. } = self;
        &buffer[..len]
    }

    /// Takes the next `size` bytes of the buffer for the record, short of the end marker's.
    fn reserve(&mut self, size: usize) -> Result<&mut [u8], Rejected> {
        let room = self.buffer.len() - HEADER;
        let end = (self.len.checked_add(size))
            .filter(|&end| end <= room)
            .ok_or(Rejected::Full)?;
        let bytes = &mut self.buffer[self.len..end];
        self.len = end;
        Ok(bytes)
    }
}

impl Payload<'_, '_> {
    pub fn put(&mut self, bytes: &[u8]) -> Result<(), Rejected> {
        self.0.reserve(bytes.len())?.copy_from_slice(bytes);
        Ok(())
    }

    pub fn entry<E: Entry>(&mut self, entry: &E) -> Result<(), Rejected> {
        entry.encode(self.0.reserve(E::SIZE)?);
        Ok(())
    }
}

/// Why a file isn't a record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The file doesn't start with [`MAGIC`].
    Magic,
    /// The record has this tag's section twice.
    Repeated(Tag),
    /// The record has more than [`MAX_SECTIONS`] sections.
    TooMany,
}

/// The most sections that a record has: one for each tag, with room for tags to come. The limit
/// bounds the time that [`Record::parse`] takes to find a repeated tag.
pub const MAX_SECTIONS: usize = 64;

/// A record, read from a file.
#[derive(Clone, Copy, Debug)]
pub struct Record<'a> {
    /// The bytes after the magic.
    sections: &'a [u8],
}

impl<'a> Record<'a> {
    /// The record in `file`.
    pub fn parse(file: &'a [u8]) -> Result<Self, Error> {
        let sections = file.strip_prefix(&MAGIC).ok_or(Error::Magic)?;
        let record = Self { sections };
        for (count, section) in record.sections().enumerate() {
            if count == MAX_SECTIONS {
                return Err(Error::TooMany);
            }
            let mut earlier = record.sections().take(count);
            if earlier.any(|earlier| earlier.tag == section.tag) {
                return Err(Error::Repeated(section.tag));
            }
        }
        Ok(record)
    }

    /// The record's sections, in order, up to [`Tag::END`]'s or to the first that the file cuts
    /// short.
    pub fn sections(&self) -> Sections<'a> {
        Sections {
            rest: self.sections,
            ended: false,
        }
    }

    /// Whether the record is complete: whole sections, then [`Tag::END`]'s.
    pub fn complete(&self) -> bool {
        let mut sections = self.sections();
        sections.by_ref().for_each(drop);
        sections.ended
    }

    /// The payload of `tag`'s section, if the record has it.
    pub fn section(&self, tag: Tag) -> Option<&'a [u8]> {
        let section = self.sections().find(|section| section.tag == tag)?;
        Some(section.payload)
    }

    /// The entries of `tag`'s section, if the record has it and its payload holds a whole number
    /// of them: a payload that ends in part of an entry gives none.
    pub fn entries<E: Entry>(&self, tag: Tag) -> Option<Entries<'a, E>> {
        let payload = self.section(tag)?;
        payload.len().is_multiple_of(E::SIZE).then(|| Entries {
            chunks: payload.chunks_exact(E::SIZE),
            entry: PhantomData,
        })
    }

    /// [`Tag::CPUID`]'s entry for `leaf` and `subleaf`, if the record has it.
    pub fn cpuid(&self, leaf: u32, subleaf: u32) -> Option<Cpuid> {
        let mut entries = self.entries::<Cpuid>(Tag::CPUID)?;
        entries.find(|entry| (entry.leaf, entry.subleaf) == (leaf, subleaf))
    }

    /// The value of the register `index` in `space` that `tag`'s section of [`Reading`]s holds,
    /// if it holds one.
    pub fn reading(&self, tag: Tag, space: u32, index: u32) -> Option<u64> {
        let mut readings = self.entries::<Reading>(tag)?;
        let reading = readings.find(|reading| (reading.space, reading.index) == (space, index))?;
        Some(reading.value)
    }

    /// [`Tag::BOOT_INFO`]'s section: the BootInfo record's physical address, and the record. It's
    /// `None` if the record's size isn't this build's BootInfo's; [`Record::section`] still gives
    /// the bytes, whose version field says which layout they have.
    pub fn boot_info(&self) -> Option<(u64, BootInfo)> {
        let payload = self.section(Tag::BOOT_INFO)?;
        if payload.len() != size_of::<u64>() + size_of::<BootInfo>() {
            return None;
        }
        let mut payload = In(payload);
        let address = u64::from_le_bytes(payload.take());
        // SAFETY: the rest of the payload is size_of::<BootInfo>() bytes long, BootInfo is made of
        // integers only, so any bytes are a valid BootInfo, and `read_unaligned` needs no
        // alignment.
        let info = unsafe { payload.0.as_ptr().cast::<BootInfo>().read_unaligned() };
        Some((address, info))
    }

    /// [`Tag::MEMORY_MAP`]'s section.
    pub fn memory_map(&self) -> Option<MemoryMap<'a>> {
        let mut payload = In(self.section(Tag::MEMORY_MAP)?);
        let descriptor_size = u32::from_le_bytes(payload.try_take()?);
        let descriptor_version = u32::from_le_bytes(payload.try_take()?);
        Some(MemoryMap {
            descriptor_size,
            descriptor_version,
            descriptors: payload.0,
        })
    }
}

/// A section: its tag and its payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Section<'a> {
    pub tag: Tag,
    pub payload: &'a [u8],
}

/// A record's sections, in order.
#[derive(Clone, Debug)]
pub struct Sections<'a> {
    rest: &'a [u8],
    /// Whether the sections ended with [`Tag::END`]'s.
    ended: bool,
}

impl<'a> Iterator for Sections<'a> {
    type Item = Section<'a>;

    fn next(&mut self) -> Option<Section<'a>> {
        let mut rest = In(self.rest);
        let tag = Tag(u32::from_le_bytes(rest.try_take()?));
        let length = u32::from_le_bytes(rest.try_take()?) as usize;
        let Some((payload, after)) = rest.0.split_at_checked(length) else {
            // The file cuts the section short, so the record ends before it.
            self.rest = &[];
            return None;
        };
        if tag == Tag::END {
            self.ended = length == 0;
            self.rest = &[];
            return None;
        }
        self.rest = after;
        Some(Section { tag, payload })
    }
}

/// A section's entries, decoded.
#[derive(Clone, Debug)]
pub struct Entries<'a, E> {
    chunks: ChunksExact<'a, u8>,
    entry: PhantomData<E>,
}

impl<E: Entry> Iterator for Entries<'_, E> {
    type Item = E;

    fn next(&mut self) -> Option<E> {
        self.chunks.next().map(E::decode)
    }
}

/// Writes fields into bytes, in order.
struct Out<'a>(&'a mut [u8]);

impl Out<'_> {
    fn put(&mut self, field: &[u8]) {
        let (head, tail) = mem::take(&mut self.0).split_at_mut(field.len());
        head.copy_from_slice(field);
        self.0 = tail;
    }
}

/// Reads fields from bytes, in order.
struct In<'a>(&'a [u8]);

impl In<'_> {
    /// The next `N` bytes, which are there.
    fn take<const N: usize>(&mut self) -> [u8; N] {
        self.try_take().expect("an entry's bytes")
    }

    /// The next `N` bytes, if they're there.
    fn try_take<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (head, tail) = self.0.split_first_chunk::<N>()?;
        self.0 = tail;
        Some(*head)
    }
}

#[cfg(test)]
mod tests;
