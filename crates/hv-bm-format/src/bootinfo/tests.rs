// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi::boot::{BOOT_INFO_MAGIC, BOOT_INFO_VERSION, Console, LogLevel};

use super::*;

fn boot_info() -> BootInfo {
    BootInfo {
        magic: BOOT_INFO_MAGIC,
        version: BOOT_INFO_VERSION,
        size: size_of::<BootInfo>() as u32,
        console: Console {
            serial_port: 0x3f8,
            panic_seconds: 10,
            log_level: LogLevel::DEBUG,
        },
        memory_map: Default::default(),
        firmware: Default::default(),
        framebuffer: Default::default(),
        hv: Default::default(),
        entry: Default::default(),
        root: Default::default(),
        unsafe_settings: Default::default(),
        settings: Default::default(),
    }
}

const CPUID: Cpuid = Cpuid {
    leaf: 0x8000_0008,
    subleaf: 0,
    eax: 0x3027,
    ebx: 0,
    ecx: 0,
    edx: 0,
};

const READING: Reading = Reading {
    space: Reading::MSR,
    index: 0xfe,
    value: 0xd0a,
};

/// A unit whose registers all differ, but for the zero.
const UNIT: VtdUnit = VtdUnit {
    base: 0xfed9_0000,
    cap: 0x00d2_008c_2226_0206,
    ecap: 0xf0_50da,
    ver: 0x10,
    gsts: 0xc000_0000,
    pmen: 0x8000_0000,
    reserved: 0,
    rtaddr: 0x7f8f_0000,
    plmbase: 0x10_0000,
    plmlimit: 0x7fff_f000,
    phmbase: 0x1_0000_0000,
    phmlimit: 0x2_7fff_f000,
};

#[test]
fn lays_sections_out_as_documented() {
    let mut buffer = [0; 512];
    let mut writer = Writer::new(&mut buffer).unwrap();
    writer.boot_info(0x7f10_0000, &boot_info()).unwrap();
    let map = MemoryMap {
        descriptor_size: 48,
        descriptor_version: 1,
        descriptors: &[7; 96],
    };
    writer.memory_map(&map).unwrap();
    writer.section(Tag::CMDLINE, |p| p.put(b"ro\0")).unwrap();
    let record = writer.finish();

    let (magic, boot) = record.split_at(8);
    assert_eq!(magic, b"HVBMREC1");
    let (header, boot) = boot.split_at(8);
    assert_eq!(header, [1, 0, 0, 0, 0x40, 1, 0, 0]);
    let (address, boot) = boot.split_at(8);
    assert_eq!(address, 0x7f10_0000u64.to_le_bytes());
    assert_eq!(boot[..8], *b"hvbootin");
    let (map, rest) = boot[312..].split_at(8 + 8 + 96);
    assert_eq!(
        map[..16],
        [2, 0, 0, 0, 0x68, 0, 0, 0, 48, 0, 0, 0, 1, 0, 0, 0]
    );
    assert_eq!(map[16..], [7; 96]);
    assert_eq!(
        rest,
        [
            7, 0, 0, 0, 3, 0, 0, 0, b'r', b'o', 0, 0, 0, 0, 0, 0, 0, 0, 0
        ]
    );
}

#[test]
fn lays_entries_out_as_documented() {
    let mut buffer = [0; 64];
    let mut writer = Writer::new(&mut buffer).unwrap();
    writer.section(Tag::CPUID, |p| p.entry(&CPUID)).unwrap();
    let mut expected = b"HVBMREC1".to_vec();
    expected.extend([4, 0, 0, 0, 24, 0, 0, 0]);
    expected.extend([8, 0, 0, 0x80, 0, 0, 0, 0, 0x27, 0x30, 0, 0]);
    expected.extend([0; 12 + 8]);
    assert_eq!(writer.finish(), expected);
    assert_eq!(Cpuid::decode(&expected[16..40]), CPUID);

    let mut reading = [0; Reading::SIZE];
    READING.encode(&mut reading);
    let expected = [2, 0, 0, 0, 0xfe, 0, 0, 0, 0x0a, 0x0d, 0, 0, 0, 0, 0, 0];
    assert_eq!((reading, Reading::decode(&reading)), (expected, READING));

    let mut expected = Vec::new();
    for register in [UNIT.base, UNIT.cap, UNIT.ecap] {
        expected.extend(register.to_le_bytes());
    }
    for register in [UNIT.ver, UNIT.gsts, UNIT.pmen, 0] {
        expected.extend(register.to_le_bytes());
    }
    expected.extend(UNIT.rtaddr.to_le_bytes());
    for register in [UNIT.plmbase, UNIT.plmlimit] {
        expected.extend(register.to_le_bytes());
    }
    for register in [UNIT.phmbase, UNIT.phmlimit] {
        expected.extend(register.to_le_bytes());
    }
    let mut unit = [0; VtdUnit::SIZE];
    UNIT.encode(&mut unit);
    assert_eq!((unit.len(), &unit[..]), (72, &expected[..]));
    assert_eq!(VtdUnit::decode(&unit), UNIT);

    let registers = [QUEUE.base, QUEUE.iqh, QUEUE.iqt, QUEUE.iqa];
    let expected: Vec<u8> = registers.iter().flat_map(|r| r.to_le_bytes()).collect();
    let mut queue = [0; VtdQueue::SIZE];
    QUEUE.encode(&mut queue);
    assert_eq!((queue.len(), &queue[..]), (32, &expected[..]));
    assert_eq!(VtdQueue::decode(&queue), QUEUE);
}

#[test]
fn ends_a_full_record_but_not_one_that_lacks_a_section() {
    assert_eq!(Writer::new(&mut [0; 15]).err(), Some(Rejected::Full));
    let mut expected = b"HVBMREC1".to_vec();
    expected.extend([3, 0, 0, 0, 4, 0, 0, 0, 1, 1, 1, 1]);
    let mut buffer = [0; 28];
    let mut writer = Writer::new(&mut buffer).unwrap();
    // A section with 4 bytes fills the buffer but for the end marker, which still fits.
    writer.section(Tag::DMAR, |p| p.put(&[1; 4])).unwrap();
    assert_eq!(writer.finish(), [&expected[..], &[0u8; 8][..]].concat());

    let mut buffer = [0; 28];
    let mut writer = Writer::new(&mut buffer).unwrap();
    let full = Err(Rejected::Full);
    assert_eq!(writer.section(Tag::DMAR, |p| p.put(&[1; 5])), full);
    writer.section(Tag::DMAR, |p| p.put(&[1; 4])).unwrap();
    assert_eq!(writer.section(Tag::CMDLINE, |_| Ok(())), full);
    assert_eq!(writer.finish(), expected);
}

#[test]
fn leaves_the_end_marker_out_of_an_unfinished_record() {
    let mut buffer = [0; 28];
    let mut writer = Writer::new(&mut buffer).unwrap();
    writer.section(Tag::DMAR, |p| p.put(&[1; 4])).unwrap();
    let mut expected = b"HVBMREC1".to_vec();
    expected.extend([3, 0, 0, 0, 4, 0, 0, 0, 1, 1, 1, 1]);
    let file = writer.unfinished();
    assert_eq!(file, expected);
    let record = Record::parse(file).unwrap();
    assert_eq!(record.section(Tag::DMAR), Some(&[1; 4][..]));
    assert!(!record.complete());
}

#[test]
fn writes_each_tag_once_and_leaves_the_end_marker_to_finish() {
    let mut buffer = [0; 64];
    let mut writer = Writer::new(&mut buffer).unwrap();
    writer.section(Tag::DMAR, |p| p.put(b"one")).unwrap();
    for tag in [Tag::DMAR, Tag::END, Tag(64)] {
        let section = writer.section(tag, |p| p.put(b"two"));
        assert_eq!(section, Err(Rejected::Tag), "{tag:?}");
    }
    writer.section(Tag(63), |p| p.put(b"new")).unwrap();
    let mut expected = b"HVBMREC1".to_vec();
    expected.extend([3, 0, 0, 0, 3, 0, 0, 0, b'o', b'n', b'e']);
    expected.extend([63, 0, 0, 0, 3, 0, 0, 0, b'n', b'e', b'w']);
    assert_eq!(writer.finish(), expected);
}

const LOCKS: [Reading; 2] = [
    Reading {
        space: Reading::HOST_BRIDGE,
        index: 0,
        value: 0x29c0_8086,
    },
    READING,
];

const MAP: MemoryMap<'static> = MemoryMap {
    descriptor_size: 48,
    descriptor_version: 1,
    descriptors: &[7; 96],
};

const QUEUE: VtdQueue = VtdQueue {
    base: 0xfed9_0000,
    iqh: 0x40,
    iqt: 0x60,
    iqa: 0x7f8e_0800,
};

/// TCO2_STS with SECOND_TO_STS set: the watchdog reset the machine.
const WATCHDOG: Reading = Reading {
    space: Reading::TCO,
    index: 6,
    value: 2,
};

/// A complete record of an hv boot, with a section of a later tag, in `buffer`.
fn record(buffer: &mut [u8]) -> &[u8] {
    let mut writer = Writer::new(buffer).unwrap();
    writer.boot_info(0x7f10_0000, &boot_info()).unwrap();
    writer.memory_map(&MAP).unwrap();
    writer.section(Tag::DMAR, |p| p.put(b"DMAR")).unwrap();
    writer.section(Tag(42), |p| p.put(b"later")).unwrap();
    writer.section(Tag::CPUID, |p| p.entry(&CPUID)).unwrap();
    let locks = |p: &mut Payload<'_, '_>| LOCKS.iter().try_for_each(|entry| p.entry(entry));
    writer.section(Tag::LOCKS, locks).unwrap();
    writer
        .section(Tag::VTD_QUEUES, |p| p.entry(&QUEUE))
        .unwrap();
    writer
        .section(Tag::WATCHDOG, |p| p.entry(&WATCHDOG))
        .unwrap();
    writer.section(Tag::CMDLINE, |p| p.put(b"ro\0")).unwrap();
    writer.section(Tag::VTD, |p| p.entry(&UNIT)).unwrap();
    writer.finish()
}

#[test]
fn reads_back_each_section_and_skips_later_tags() {
    let mut buffer = [0; 4096];
    let record = Record::parse(record(&mut buffer)).unwrap();
    assert!(record.complete());
    let tags: Vec<u32> = record.sections().map(|section| section.tag.0).collect();
    assert_eq!(tags, [1, 2, 3, 42, 4, 6, 10, 11, 7, 8]);
    assert_eq!(record.boot_info(), Some((0x7f10_0000, boot_info())));
    assert_eq!(record.memory_map(), Some(MAP));
    assert_eq!(record.section(Tag::DMAR), Some(&b"DMAR"[..]));
    let cpuid: Vec<Cpuid> = record.entries(Tag::CPUID).unwrap().collect();
    assert_eq!(cpuid, [CPUID]);
    assert_eq!(record.cpuid(0x8000_0008, 0), Some(CPUID));
    assert_eq!(record.cpuid(0x8000_0008, 1), None);
    assert!(record.entries::<Reading>(Tag::VMX).is_none());
    let locks: Vec<Reading> = record.entries(Tag::LOCKS).unwrap().collect();
    assert_eq!(locks, LOCKS);
    assert_eq!(record.reading(Tag::LOCKS, Reading::MSR, 0xfe), Some(0xd0a));
    assert_eq!(record.reading(Tag::LOCKS, Reading::HOST_BRIDGE, 0xfe), None);
    assert_eq!(record.reading(Tag::VMX, Reading::MSR, 0xfe), None);
    let queues: Vec<VtdQueue> = record.entries(Tag::VTD_QUEUES).unwrap().collect();
    assert_eq!(queues, [QUEUE]);
    assert_eq!(record.reading(Tag::WATCHDOG, Reading::TCO, 6), Some(2));
    assert_eq!(record.section(Tag::CMDLINE), Some(&b"ro\0"[..]));
    let units: Vec<VtdUnit> = record.entries(Tag::VTD).unwrap().collect();
    assert_eq!(units, [UNIT]);
}

#[test]
fn reads_the_whole_sections_before_a_cut() {
    let mut buffer = [0; 4096];
    let full = record(&mut buffer);
    // Where the command line's section starts: before the VT-d section and the end.
    let cmdline = full.len() - 8 - (8 + VtdUnit::SIZE) - (8 + 3);
    let cuts = [
        (full.len() - 8, 10),
        (cmdline + 10, 8),
        (cmdline + 4, 8),
        (8, 0),
    ];
    for (end, count) in cuts {
        let record = Record::parse(&full[..end]).unwrap();
        assert!(!record.complete(), "cut at {end}");
        assert_eq!(record.sections().count(), count, "cut at {end}");
    }
    let cut = Record::parse(&full[..cmdline + 10]).unwrap();
    assert_eq!(cut.entries::<Reading>(Tag::LOCKS).unwrap().count(), 2);
    assert_eq!(cut.section(Tag::CMDLINE), None);
}

#[test]
fn refuses_a_file_without_the_magic_with_a_repeated_tag_or_too_many_sections() {
    let other = Record::parse(b"HVBMREC2\0\0\0\0\0\0\0\0");
    assert_eq!(other.err(), Some(Error::Magic));
    assert_eq!(Record::parse(b"HVBMREC").err(), Some(Error::Magic));
    let empty = Record::parse(&MAGIC).unwrap();
    assert_eq!((empty.sections().count(), empty.complete()), (0, false));

    // A writer writes each tag once, from 1 to 63, so the test puts these records together itself.
    let by_hand = |tags: &[u32]| {
        let mut record = MAGIC.to_vec();
        for tag in tags {
            record.extend(tag.to_le_bytes());
            record.extend(0u32.to_le_bytes());
        }
        record.extend([0; 8]);
        record
    };
    let repeated = by_hand(&[3, 7, 3]);
    assert_eq!(
        Record::parse(&repeated).err(),
        Some(Error::Repeated(Tag::DMAR))
    );
    let tags: Vec<u32> = (100..).take(MAX_SECTIONS + 1).collect();
    let most = Record::parse(&by_hand(&tags[..MAX_SECTIONS])).map(|r| r.sections().count());
    assert_eq!(most, Ok(MAX_SECTIONS));
    assert_eq!(Record::parse(&by_hand(&tags)).err(), Some(Error::TooMany));
}

#[test]
fn refuses_a_section_whose_payload_has_the_wrong_size() {
    let mut buffer = [0; 512];
    let mut writer = Writer::new(&mut buffer).unwrap();
    for (tag, size) in [
        (Tag::BOOT_INFO, 8 + 303),
        (Tag::MEMORY_MAP, 7),
        (Tag::VTD, 64),
    ] {
        writer.section(tag, |p| p.put(&vec![0; size])).unwrap();
    }
    let record = Record::parse(writer.finish()).unwrap();
    assert!(record.boot_info().is_none());
    assert!(record.memory_map().is_none());
    assert!(record.entries::<VtdUnit>(Tag::VTD).is_none());
}
