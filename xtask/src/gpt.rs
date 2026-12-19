//! GUID partition tables (GPT; UEFI specification 2.10, section 5.3): a disk image's partitions,
//! and the tables of a new disk.

use std::io::{Read, Seek, SeekFrom};

use anyhow::{Context, Result, ensure};

/// The block size of hv's disk images: Image Customizer's, and QEMU's and USB sticks' logical block
/// size.
pub const BLOCK: u64 = 512;

/// The EFI system partition's type GUID, C12A7328-F81F-11D2-BA4B-00A0C93EC93B, as GPT stores it
/// (the first three fields little-endian).
pub const ESP: [u8; 16] = [
    0x28, 0x73, 0x2a, 0xc1, 0x1f, 0xf8, 0xd2, 0x11, 0xba, 0x4b, 0x00, 0xa0, 0xc9, 0x3e, 0xc9, 0x3b,
];

/// Linux filesystem data's type GUID, 0FC63DAF-8483-4772-8E79-3D69D8477DE4, as GPT stores it.
pub const LINUX_DATA: [u8; 16] = [
    0xaf, 0x3d, 0xc6, 0x0f, 0x83, 0x84, 0x72, 0x47, 0x8e, 0x79, 0x3d, 0x69, 0xd8, 0x47, 0x7d, 0xe4,
];

/// Microsoft basic data's type GUID, EBD0A0A2-B9E5-4433-87C0-68B6B72699C7, as GPT stores it: the
/// type of the FAT volumes that Windows mounts.
pub const BASIC_DATA: [u8; 16] = [
    0xa2, 0xa0, 0xd0, 0xeb, 0xe5, 0xb9, 0x33, 0x44, 0x87, 0xc0, 0x68, 0xb6, 0xb7, 0x26, 0x99, 0xc7,
];

/// Partitions start on 1 MiB boundaries, as partitioning tools align them.
const ALIGN: u64 = (1 << 20) / BLOCK;

/// A new disk's partition entry array: 128 entries of 128 bytes, the least that UEFI allows.
const ENTRIES: usize = 128;
const ENTRY_SIZE: usize = 128;
const ENTRY_BLOCKS: u64 = (ENTRIES * ENTRY_SIZE) as u64 / BLOCK;

const SIGNATURE: &[u8; 8] = b"EFI PART";
const REVISION: u32 = 0x0001_0000;
const HEADER_SIZE: usize = 92;

/// The most bytes that a disk image's partition entry array may take, against a corrupt header: 32
/// times what a new disk's takes.
const MAX_ENTRY_BYTES: usize = 32 * ENTRIES * ENTRY_SIZE;

/// A partition table entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Partition {
    /// The partition type GUID.
    pub kind: [u8; 16],
    /// The unique partition GUID: Linux's PARTUUID.
    pub guid: [u8; 16],
    pub first_lba: u64,
    /// The partition's last block, inclusive.
    pub last_lba: u64,
    pub attributes: u64,
    /// The name, in UTF-16LE.
    pub name: [u8; 72],
}

impl Partition {
    /// Where the partition starts, in bytes.
    pub fn offset(&self) -> u64 {
        self.first_lba * BLOCK
    }

    pub fn size(&self) -> u64 {
        (self.last_lba + 1 - self.first_lba) * BLOCK
    }

    fn parse(entry: &[u8]) -> Self {
        Self {
            kind: array(entry, 0),
            guid: array(entry, 16),
            first_lba: u64::from_le_bytes(array(entry, 32)),
            last_lba: u64::from_le_bytes(array(entry, 40)),
            attributes: u64::from_le_bytes(array(entry, 48)),
            name: array(entry, 56),
        }
    }

    fn encode(&self, entry: &mut [u8]) {
        entry[..16].copy_from_slice(&self.kind);
        entry[16..32].copy_from_slice(&self.guid);
        entry[32..40].copy_from_slice(&self.first_lba.to_le_bytes());
        entry[40..48].copy_from_slice(&self.last_lba.to_le_bytes());
        entry[48..56].copy_from_slice(&self.attributes.to_le_bytes());
        entry[56..128].copy_from_slice(&self.name);
    }
}

/// `name` as a partition entry stores it: UTF-16LE, padded with zeros to 36 code units.
pub fn name(name: &str) -> Result<[u8; 72]> {
    let mut bytes = [0; 72];
    let (slots, _) = bytes.as_chunks_mut::<2>();
    let units: Vec<_> = name.encode_utf16().collect();
    ensure!(
        units.len() <= slots.len(),
        "the partition name {name:?} is longer than 36 UTF-16 code units"
    );
    for (slot, unit) in slots.iter_mut().zip(units) {
        *slot = unit.to_le_bytes();
    }
    Ok(bytes)
}

/// A disk's GUID, and the partitions that its GPT lists, in the table's order.
#[derive(Debug, PartialEq, Eq)]
pub struct Table {
    pub disk_guid: [u8; 16],
    pub partitions: Vec<Partition>,
}

/// Reads the primary GPT of a disk image, checking its checksums.
pub fn read(disk: &mut (impl Read + Seek)) -> Result<Table> {
    read_at(disk, 1)
}

/// Reads the GPT whose header is at block `lba`. Every partition must lie within the usable blocks
/// that the header gives, and those between the disk's GPT structures and within the disk.
fn read_at(disk: &mut (impl Read + Seek), lba: u64) -> Result<Table> {
    let blocks = disk.seek(SeekFrom::End(0))? / BLOCK;
    let mut header = [0; BLOCK as usize];
    disk.seek(SeekFrom::Start(lba * BLOCK))?;
    disk.read_exact(&mut header)
        .context("the disk is too small for a GPT")?;
    ensure!(&header[..8] == SIGNATURE, "the disk has no GPT");
    let size = u32::from_le_bytes(array(&header, 12)) as usize;
    ensure!(
        (HEADER_SIZE..=BLOCK as usize).contains(&size),
        "the GPT header's size, {size}, is invalid"
    );
    let mut copy = header[..size].to_vec();
    copy[16..20].fill(0);
    ensure!(
        crc32(&copy) == u32::from_le_bytes(array(&header, 16)),
        "the GPT header's checksum is wrong"
    );
    let entries_lba = u64::from_le_bytes(array(&header, 72));
    let count = u32::from_le_bytes(array(&header, 80)) as usize;
    let entry_size = u32::from_le_bytes(array(&header, 84)) as usize;
    let bytes = count.saturating_mul(entry_size);
    ensure!(
        entry_size >= ENTRY_SIZE && entry_size.is_power_of_two() && bytes <= MAX_ENTRY_BYTES,
        "the GPT's partition entries are invalid: {count} of {entry_size} bytes"
    );
    // The protective MBR, both headers, and both entry arrays lie outside the usable blocks.
    let entry_blocks = (bytes as u64).div_ceil(BLOCK);
    let first_usable = u64::from_le_bytes(array(&header, 40));
    let last_usable = u64::from_le_bytes(array(&header, 48));
    ensure!(
        2 + entry_blocks <= first_usable
            && first_usable <= last_usable
            && last_usable
                .checked_add(2 + entry_blocks)
                .is_some_and(|end| end <= blocks),
        "the GPT's usable blocks, {first_usable}..={last_usable}, don't fit a disk of {blocks} \
         blocks"
    );
    let mut entries = vec![0; bytes];
    ensure!(
        entries_lba < blocks,
        "the GPT's partition entries are past the disk's end"
    );
    disk.seek(SeekFrom::Start(entries_lba * BLOCK))?;
    disk.read_exact(&mut entries)
        .context("the disk is too small for its GPT's partition entries")?;
    ensure!(
        crc32(&entries) == u32::from_le_bytes(array(&header, 88)),
        "the GPT's partition entries' checksum is wrong"
    );
    let partitions: Vec<_> = entries
        .chunks_exact(entry_size)
        .filter(|entry| entry[..16] != [0; 16])
        .map(Partition::parse)
        .collect();
    for partition in &partitions {
        let (first, last) = (partition.first_lba, partition.last_lba);
        ensure!(
            first_usable <= first && first <= last && last <= last_usable,
            "a partition's blocks, {first}..={last}, aren't among the disk's usable blocks, \
             {first_usable}..={last_usable}"
        );
    }
    Ok(Table {
        disk_guid: array(&header, 56),
        partitions,
    })
}

/// Lays partitions of `sizes` bytes (each a multiple of [`BLOCK`]) out on a new disk, in order,
/// each on a 1 MiB boundary from 1 MiB on. Returns each one's first and last block, and the disk's
/// size in blocks, which leaves room for the backup GPT at its end.
pub fn layout(sizes: &[u64]) -> (Vec<(u64, u64)>, u64) {
    let mut next = ALIGN;
    let mut extents = Vec::new();
    for size in sizes {
        let first = next;
        let last = first + (size / BLOCK).max(1) - 1;
        extents.push((first, last));
        next = (last + 1).next_multiple_of(ALIGN);
    }
    // The last usable block is 34 blocks before the end: the backup entries and header follow.
    let end = extents.last().map_or(ALIGN, |&(_, last)| last + 1);
    (extents, (end + ENTRY_BLOCKS + 1).next_multiple_of(ALIGN))
}

/// The tables of a new disk of `blocks` blocks that holds `partitions`: the blocks at its start
/// (the protective MBR, then the primary GPT) and those at its end (the backup GPT).
pub fn tables(
    disk_guid: [u8; 16],
    partitions: &[Partition],
    blocks: u64,
) -> Result<(Vec<u8>, Vec<u8>)> {
    let first_usable = 2 + ENTRY_BLOCKS;
    let last_usable = blocks
        .checked_sub(2 + ENTRY_BLOCKS)
        .context("the disk is too small for a GPT")?;
    ensure!(
        partitions.len() <= ENTRIES,
        "a GPT holds at most {ENTRIES} partitions"
    );
    let mut entries = vec![0; ENTRIES * ENTRY_SIZE];
    let (slots, _) = entries.as_chunks_mut::<ENTRY_SIZE>();
    for (partition, entry) in partitions.iter().zip(slots) {
        let (first, last) = (partition.first_lba, partition.last_lba);
        ensure!(
            first_usable <= first && first <= last && last <= last_usable,
            "a partition's blocks, {first}..={last}, aren't among the disk's usable blocks, \
             {first_usable}..={last_usable}"
        );
        partition.encode(entry);
    }
    let entries_crc = crc32(&entries);
    let header = |lba: u64, alternate: u64, entries_lba: u64| {
        let mut header = vec![0; BLOCK as usize];
        header[..8].copy_from_slice(SIGNATURE);
        header[8..12].copy_from_slice(&REVISION.to_le_bytes());
        header[12..16].copy_from_slice(&(HEADER_SIZE as u32).to_le_bytes());
        header[24..32].copy_from_slice(&lba.to_le_bytes());
        header[32..40].copy_from_slice(&alternate.to_le_bytes());
        header[40..48].copy_from_slice(&first_usable.to_le_bytes());
        header[48..56].copy_from_slice(&last_usable.to_le_bytes());
        header[56..72].copy_from_slice(&disk_guid);
        header[72..80].copy_from_slice(&entries_lba.to_le_bytes());
        header[80..84].copy_from_slice(&(ENTRIES as u32).to_le_bytes());
        header[84..88].copy_from_slice(&(ENTRY_SIZE as u32).to_le_bytes());
        header[88..92].copy_from_slice(&entries_crc.to_le_bytes());
        let crc = crc32(&header[..HEADER_SIZE]);
        header[16..20].copy_from_slice(&crc.to_le_bytes());
        header
    };
    let last = blocks - 1;
    let mut start = protective_mbr(blocks);
    start.extend(header(1, last, 2));
    start.extend(&entries);
    let mut end = entries;
    end.extend(header(last, 1, last - ENTRY_BLOCKS));
    Ok((start, end))
}

/// The protective MBR of a GPT disk of `blocks` blocks: one partition of type 0xEE that covers the
/// disk from block 1, or as much of it as 32 bits count.
fn protective_mbr(blocks: u64) -> Vec<u8> {
    let mut mbr = vec![0; BLOCK as usize];
    let record = &mut mbr[446..462];
    // Not bootable; CHS 0/0/2 to the largest CHS address.
    record[1..4].copy_from_slice(&[0x00, 0x02, 0x00]);
    record[4] = 0xee;
    record[5..8].copy_from_slice(&[0xff, 0xff, 0xff]);
    record[8..12].copy_from_slice(&1u32.to_le_bytes());
    let size = u32::try_from(blocks - 1).unwrap_or(u32::MAX);
    record[12..16].copy_from_slice(&size.to_le_bytes());
    mbr[510..].copy_from_slice(&[0x55, 0xaa]);
    mbr
}

/// The CRC-32 that GPT uses (ISO-HDLC, as zlib's).
fn crc32(bytes: &[u8]) -> u32 {
    let mut crc = !0u32;
    for &byte in bytes {
        crc ^= u32::from(byte);
        for _ in 0..8 {
            crc = (crc >> 1) ^ (0xedb8_8320 & (crc & 1).wrapping_neg());
        }
    }
    !crc
}

/// The `N` bytes at `offset` in `bytes`.
fn array<const N: usize>(bytes: &[u8], offset: usize) -> [u8; N] {
    bytes[offset..offset + N]
        .try_into()
        .expect("the range has N bytes")
}

#[cfg(test)]
mod tests;
