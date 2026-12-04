use std::io::Cursor;

use super::{
    BLOCK, ENTRIES, ENTRY_SIZE, ESP, Partition, Table, crc32, layout, read, read_at, tables,
};

fn partition(kind: [u8; 16], id: u8, (first_lba, last_lba): (u64, u64)) -> Partition {
    let mut name = [0; 72];
    name[..2].copy_from_slice(&[b'p', 0]);
    Partition {
        kind,
        guid: [id; 16],
        first_lba,
        last_lba,
        attributes: u64::from(id) << 48,
        name,
    }
}

/// A disk with the `tables` of `partitions` and nothing else.
fn disk(disk_guid: [u8; 16], partitions: &[Partition], blocks: u64) -> Vec<u8> {
    let (start, end) = tables(disk_guid, partitions, blocks).unwrap();
    let mut disk = vec![0; (blocks * BLOCK) as usize];
    disk[..start.len()].copy_from_slice(&start);
    let at = disk.len() - end.len();
    disk[at..].copy_from_slice(&end);
    disk
}

#[test]
fn crc32_matches_the_standard_check_value() {
    assert_eq!(crc32(b"123456789"), 0xcbf4_3926);
}

#[test]
fn partitions_are_aligned_and_leave_room_for_the_backup_table() {
    let (extents, blocks) = layout(&[3 << 20, BLOCK, 5 << 20]);
    assert_eq!(extents, [(2048, 8191), (8192, 8192), (10240, 20479)]);
    assert_eq!(blocks, 22528);
    // The last usable block is 34 blocks before the end.
    assert!(extents[2].1 <= blocks - 34);
}

#[test]
fn both_tables_read_back() {
    let (extents, blocks) = layout(&[1 << 20, 2 << 20]);
    let partitions = [
        partition(ESP, 1, extents[0]),
        partition([0x42; 16], 2, extents[1]),
    ];
    let disk = disk([7; 16], &partitions, blocks);
    let expected = Table {
        disk_guid: [7; 16],
        partitions: partitions.to_vec(),
    };
    assert_eq!(read(&mut Cursor::new(&disk)).unwrap(), expected);
    assert_eq!(
        read_at(&mut Cursor::new(&disk), blocks - 1).unwrap(),
        expected
    );
    // The protective MBR's one partition covers the disk from block 1.
    assert_eq!(disk[510..512], [0x55, 0xaa]);
    assert_eq!(disk[450], 0xee);
    let size = u32::try_from(blocks - 1).unwrap().to_le_bytes();
    assert_eq!(disk[454..462], [[1, 0, 0, 0], size].concat());
}

#[test]
fn corrupt_tables_are_rejected() {
    let (extents, blocks) = layout(&[1 << 20]);
    let disk = disk([7; 16], &[partition(ESP, 1, extents[0])], blocks);
    let error = |disk: &[u8]| read(&mut Cursor::new(disk)).unwrap_err().to_string();
    let mut entry = disk.clone();
    entry[2 * BLOCK as usize + 32] ^= 1;
    assert!(
        error(&entry).contains("entries' checksum"),
        "{}",
        error(&entry)
    );
    let mut header = disk.clone();
    header[BLOCK as usize + 40] ^= 1;
    assert!(
        error(&header).contains("header's checksum"),
        "{}",
        error(&header)
    );
    assert!(error(&disk[..BLOCK as usize]).contains("too small"));
    assert!(error(&[0; 4096]).contains("no GPT"));
}

#[test]
fn partitions_outside_the_usable_blocks_are_refused() {
    let (extents, blocks) = layout(&[1 << 20]);
    let (first, last) = extents[0];
    for extent in [(33, last), (first, blocks - 33), (last, first)] {
        let partitions = [partition(ESP, 1, extent)];
        assert!(tables([7; 16], &partitions, blocks).is_err(), "{extent:?}");
    }
}

/// `disk` with its primary header and partition entries changed by `patch`, and their checksums
/// made right again.
fn patched(disk: &[u8], patch: impl FnOnce(&mut [u8], &mut [u8])) -> Vec<u8> {
    let mut disk = disk.to_vec();
    let (start, rest) = disk.split_at_mut(2 * BLOCK as usize);
    let header = &mut start[BLOCK as usize..];
    let entries = &mut rest[..ENTRIES * ENTRY_SIZE];
    patch(header, entries);
    let crc = crc32(entries);
    header[88..92].copy_from_slice(&crc.to_le_bytes());
    header[16..20].fill(0);
    let crc = crc32(&header[..92]);
    header[16..20].copy_from_slice(&crc.to_le_bytes());
    disk
}

#[test]
fn tables_with_valid_checksums_must_still_fit_the_disk() {
    let (extents, blocks) = layout(&[1 << 20]);
    let disk = disk([7; 16], &[partition(ESP, 1, extents[0])], blocks);
    let error = |disk: &[u8]| read(&mut Cursor::new(disk)).unwrap_err().to_string();
    // 2^31-byte entries would take terabytes.
    let huge = patched(&disk, |header, _| {
        header[84..88].copy_from_slice(&(1u32 << 31).to_le_bytes());
    });
    assert!(
        error(&huge).contains("entries are invalid"),
        "{}",
        error(&huge)
    );
    // A partition over the protective MBR and the primary GPT.
    let over = patched(&disk, |_, entries| entries[32..40].fill(0));
    assert!(error(&over).contains("aren't among"), "{}", error(&over));
    let beyond = patched(&disk, |header, _| {
        header[48..56].copy_from_slice(&blocks.to_le_bytes());
    });
    assert!(error(&beyond).contains("don't fit"), "{}", error(&beyond));
    let truncated = &disk[..disk.len() - (1 << 20)];
    assert!(
        error(truncated).contains("don't fit"),
        "{}",
        error(truncated)
    );
}
