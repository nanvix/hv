use super::flatten;

const PT_LOAD: u32 = 1;
const PT_NOTE: u32 = 4;

/// A little-endian ELF64 file with a program header for each of `segments`: its type, physical
/// address, and file contents, which follow the headers in order.
fn elf(segments: &[(u32, u64, &[u8])]) -> Vec<u8> {
    let mut file = vec![0; 64];
    file[..6].copy_from_slice(b"\x7fELF\x02\x01");
    file[0x20..0x28].copy_from_slice(&64u64.to_le_bytes());
    file[0x36..0x38].copy_from_slice(&56u16.to_le_bytes());
    file[0x38..0x3a].copy_from_slice(&(segments.len() as u16).to_le_bytes());
    let mut offset = 64 + 56 * segments.len() as u64;
    for &(kind, paddr, data) in segments {
        let size = data.len() as u64;
        let mut header = [0; 56];
        header[..4].copy_from_slice(&kind.to_le_bytes());
        header[8..16].copy_from_slice(&offset.to_le_bytes());
        // The virtual address and the size in memory don't matter.
        header[16..24].copy_from_slice(&(paddr | 0xffff_ffff_8000_0000).to_le_bytes());
        header[24..32].copy_from_slice(&paddr.to_le_bytes());
        header[32..40].copy_from_slice(&size.to_le_bytes());
        header[40..48].copy_from_slice(&(size + 0x1000).to_le_bytes());
        file.extend_from_slice(&header);
        offset += size;
    }
    for &(_, _, data) in segments {
        file.extend_from_slice(data);
    }
    file
}

#[test]
fn segments_land_at_their_physical_addresses() {
    let file = elf(&[
        (PT_LOAD, 0x20_0000, b"text"),
        (PT_NOTE, 0x20_0002, b"note"),
        (PT_LOAD, 0x1f_f000, b"setup"),
        (PT_LOAD, 0x20_0010, b"data"),
        (PT_LOAD, 0x30_0000, b""),
    ]);
    let image = flatten(&file).unwrap();
    assert_eq!(image.len(), 0x1014);
    assert_eq!(&image[..5], b"setup");
    assert!(image[5..0x1000].iter().all(|&byte| byte == 0));
    assert_eq!(&image[0x1000..0x1004], b"text");
    assert!(image[0x1004..0x1010].iter().all(|&byte| byte == 0));
    assert_eq!(&image[0x1010..], b"data");
}

#[test]
fn malformed_files_are_rejected() {
    let error = |file: &[u8]| flatten(file).unwrap_err().to_string();
    assert!(error(b"MZ\x90\0").contains("not a little-endian ELF64"));
    assert!(error(b"\x7fELF\x02\x01").contains("truncated"));
    let overlapping = elf(&[(PT_LOAD, 0x1000, b"abcd"), (PT_LOAD, 0x1002, b"ef")]);
    assert!(error(&overlapping).contains("overlap at 0x1002"));
    let empty = elf(&[(PT_LOAD, 0x1000, b""), (PT_NOTE, 0x1000, b"note")]);
    assert!(error(&empty).contains("no loadable segment"));
    let mut truncated = elf(&[(PT_LOAD, 0x1000, b"abcd")]);
    truncated.pop();
    assert!(error(&truncated).contains("past the end of the file"));
    // Two headers, the second cut short after its type: the PT_LOAD's contents are the file's
    // first bytes, which survive the cut.
    let mut header_cut = elf(&[(PT_LOAD, 0x1000, b"abcd"), (PT_NOTE, 0, b"")]);
    header_cut[64 + 8..64 + 16].copy_from_slice(&0u64.to_le_bytes());
    header_cut.truncate(64 + 56 + 4);
    assert!(error(&header_cut).contains("program headers are truncated"));
    let spread = elf(&[(PT_LOAD, 0, b"a"), (PT_LOAD, 1 << 40, b"b")]);
    assert!(error(&spread).contains("span"));
}
