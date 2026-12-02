use super::*;

const BASE: u64 = 0xffff_ffff_8000_0000;
const R: u32 = 4;
const RW: u32 = R | PF_W;
const RX: u32 = R | PF_X;

/// A program header: its type, flags, and virtual address; the segment's data; its memory size.
#[derive(Clone, Copy)]
struct Header(u32, u32, u64, &'static [u8], u64);

const fn load(flags: u32, virt: u64, data: &'static [u8], memory_bytes: u64) -> Header {
    Header(PT_LOAD, flags, virt, data, memory_bytes)
}

/// Text and read-only data, a one-page gap, then data and bss.
const SEGMENTS: [Header; 3] = [
    load(RX, BASE, &[0xc3; 16], 16),
    load(R, BASE + 0x1000, b"rodata", 6),
    load(RW, BASE + 0x3000, b"data", 0x1800),
];

/// An ELF file of type `kind`, with the segments' data after the program headers.
fn elf(kind: u16, entry: u64, headers: &[Header]) -> Vec<u8> {
    let mut file = IDENT.to_vec();
    file.resize(16, 0);
    file.extend(kind.to_le_bytes());
    file.extend(EM_X86_64.to_le_bytes());
    file.extend(EV_CURRENT.to_le_bytes());
    file.extend(entry.to_le_bytes());
    file.extend((HEADER_SIZE as u64).to_le_bytes());
    file.resize(52, 0);
    file.extend((HEADER_SIZE as u16).to_le_bytes());
    file.extend((PROGRAM_HEADER_SIZE as u16).to_le_bytes());
    file.extend((headers.len() as u16).to_le_bytes());
    file.resize(HEADER_SIZE, 0);
    let mut offset = (HEADER_SIZE + headers.len() * PROGRAM_HEADER_SIZE) as u64;
    for &Header(kind, flags, virt, data, memory_bytes) in headers {
        // p_type and p_flags, then p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, and p_align.
        let type_and_flags = u64::from(kind) | u64::from(flags) << 32;
        let size = data.len() as u64;
        for field in [
            type_and_flags,
            offset,
            virt,
            virt,
            size,
            memory_bytes,
            PAGE_SIZE,
        ] {
            file.extend(field.to_le_bytes());
        }
        offset += size;
    }
    headers.iter().for_each(|header| file.extend(header.3));
    file
}

fn parse(headers: &[Header]) -> Result<Vec<Segment>, Error> {
    Image::parse(&elf(ET_EXEC, BASE + 4, headers)).map(|image| image.segments().to_vec())
}

fn rejects(headers: &[Header], error: &'static str) {
    assert_eq!(parse(headers), Err(Error(error)));
}

#[test]
fn parses_and_loads_a_static_image() {
    let file = elf(ET_EXEC, BASE + 4, &SEGMENTS);
    let image = Image::parse(&file).unwrap();
    assert_eq!(
        (image.entry(), image.virt()),
        (BASE + 4, BASE..BASE + 0x5000)
    );
    assert_eq!(image.size(), 0x5000);
    let pages: Vec<_> = image
        .segments()
        .iter()
        .map(|s| (s.virt.clone(), s.writable))
        .collect();
    let text = BASE..BASE + 0x1000;
    let rodata = BASE + 0x1000..BASE + 0x2000;
    let data = BASE + 0x3000..BASE + 0x5000;
    assert_eq!(pages, [(text, false), (rodata, false), (data, true)]);

    let mut memory = vec![0xff; 0x5000];
    image.load(&mut memory);
    let mut expected = vec![0; 0x5000];
    expected[..16].fill(0xc3);
    expected[0x1000..0x1006].copy_from_slice(b"rodata");
    expected[0x3000..0x3004].copy_from_slice(b"data");
    assert_eq!(memory, expected);
}

#[test]
fn sorts_segments_and_skips_the_rest() {
    let note = Header(4, R, 0, b"note", 4);
    let empty = load(RW, BASE + 0x9000, b"", 0);
    // Empty, so its address is never checked.
    let unaligned_empty = load(RW, BASE + 0xa008, b"", 0);
    let segments = parse(&[SEGMENTS[2], note, empty, unaligned_empty, SEGMENTS[0]]).unwrap();
    let starts: Vec<_> = segments.iter().map(|s| s.virt.start).collect();
    assert_eq!(starts, [BASE, BASE + 0x3000]);
}

#[test]
fn rejects_other_files() {
    let file = elf(ET_EXEC, BASE + 4, &SEGMENTS);
    let corrupt = |offset: usize, byte: u8| {
        let mut file = file.clone();
        file[offset] = byte;
        Image::parse(&file).unwrap_err()
    };
    let not_elf = Error("not a little-endian ELF64 image for x86-64");
    assert_eq!(corrupt(0, 0), not_elf, "magic");
    assert_eq!(corrupt(4, 1), not_elf, "ELF32");
    assert_eq!(corrupt(5, 2), not_elf, "big endian");
    assert_eq!(corrupt(18, 3), not_elf, "i386");
    assert_eq!(corrupt(20, 0), not_elf, "e_version");
    assert_eq!(corrupt(52, 52), not_elf, "ELF32 header size");
    assert_eq!(corrupt(54, 32), not_elf, "program header size");
    assert_eq!(Image::parse(&file[..HEADER_SIZE - 1]).unwrap_err(), not_elf);
    let pie = Image::parse(&elf(3, BASE + 4, &SEGMENTS)).unwrap_err();
    assert_eq!(pie, Error("not a static executable (ET_EXEC)"));
    let interp = Header(PT_INTERP, R, 0, b"/lib/ld.so", 10);
    rejects(&[SEGMENTS[0], interp], "the image needs a dynamic loader");
}

#[test]
fn rejects_truncated_images() {
    let file = elf(ET_EXEC, BASE + 4, &SEGMENTS);
    let table = Image::parse(&file[..HEADER_SIZE + 2 * PROGRAM_HEADER_SIZE]).unwrap_err();
    assert_eq!(table, Error("the program headers lie outside the file"));
    let data = Image::parse(&file[..file.len() - 1]).unwrap_err();
    assert_eq!(data, Error("a segment's data lies outside the file"));
}

#[test]
fn rejects_malformed_segments() {
    let text = SEGMENTS[0];
    let more_file = load(R, BASE + 0x1000, b"ro", 1);
    rejects(
        &[text, more_file],
        "a segment has more bytes in the file than in memory",
    );
    let misaligned = load(R, BASE + 0x1008, b"ro", 2);
    rejects(&[text, misaligned], "a segment starts off a page boundary");
    let overflow = load(RX, u64::MAX - 0xfff, b"", 0x2000);
    rejects(&[overflow], "a segment overflows the address space");
    rejects(&[text, load(RW, BASE, b"", 8)], "two segments overlap");
    rejects(&[], "no loadable segment");
    let low = load(R, 0x20_0000, b"low", 3);
    rejects(&[text, low], "a segment lies outside the higher half");
}

#[test]
fn rejects_entry_points_outside_the_code() {
    let error = Error("the entry point lies outside the executable segments");
    // The text segment holds 16 bytes of code: its end and the rest of its page are padding.
    for entry in [
        BASE + 16,
        BASE + 0x800,
        BASE + 0x1000,
        BASE + 0x2000,
        BASE - 1,
    ] {
        let file = elf(ET_EXEC, entry, &SEGMENTS);
        assert_eq!(Image::parse(&file).unwrap_err(), error, "{entry:#x}");
    }
    let file = elf(ET_EXEC, BASE + 15, &SEGMENTS);
    assert_eq!(Image::parse(&file).unwrap().entry(), BASE + 15);
}
