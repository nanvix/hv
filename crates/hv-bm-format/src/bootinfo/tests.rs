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
    assert_eq!(header, [1, 0, 0, 0, 0x38, 1, 0, 0]);
    let (address, boot) = boot.split_at(8);
    assert_eq!(address, 0x7f10_0000u64.to_le_bytes());
    assert_eq!(boot[..8], *b"hvbootin");
    let (map, rest) = boot[304..].split_at(8 + 8 + 96);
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
}

#[test]
fn drops_a_section_that_does_not_fit_and_still_ends_the_record() {
    assert_eq!(Writer::new(&mut [0; 15]).err(), Some(Rejected::Full));
    let mut buffer = [0; 28];
    let mut writer = Writer::new(&mut buffer).unwrap();
    let full = Err(Rejected::Full);
    assert_eq!(writer.section(Tag::DMAR, |p| p.put(&[1; 5])), full);
    // Without the section that didn't fit, one with 4 bytes fills the buffer but for the end.
    writer.section(Tag::DMAR, |p| p.put(&[1; 4])).unwrap();
    assert_eq!(writer.section(Tag::CMDLINE, |_| Ok(())), full);
    let mut expected = b"HVBMREC1".to_vec();
    expected.extend([3, 0, 0, 0, 4, 0, 0, 0, 1, 1, 1, 1]);
    expected.extend([0; 8]);
    assert_eq!(writer.finish(), expected);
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
    expected.extend([0; 8]);
    assert_eq!(writer.finish(), expected);
}
