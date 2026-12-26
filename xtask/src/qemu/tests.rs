use std::path::Path;
use std::{env, fs, process};

use hv_abi::boot::{BOOT_INFO_MAGIC, BOOT_INFO_VERSION, BootInfo, MemoryMap as Located, PhysRange};
use hv_bm_format::bootinfo::{Cpuid, MemoryMap, Reading, Tag, VtdQueue, VtdUnit, Writer};

use super::scenario::{DiskFormat, Exit, LocalDisk, Serial};
use super::{
    FirmwareHang, boot_dir, boot_entries, check_boot, check_exit, check_map, check_markers,
    check_outcome, check_record, check_results, check_watchdog, first_missing, hv_toml,
    hvloader_started, local_image, nesting_on, printable, root_boot_files, systemd_timed_out,
    version, walks_large_pages,
};
use crate::esp::RootBoot;
use crate::image::STICK_ARGS;

/// Two descriptors of 48 bytes, in version 1's format.
const MAP: MemoryMap<'static> = MemoryMap {
    descriptor_size: 48,
    descriptor_version: 1,
    descriptors: &[7; 96],
};

/// Writes CPUID's section: leaves 0 and 80000000H, which make 7 and 80000008H the last of their
/// ranges, leaves 1 and 7, which report no MTRRs and none of leaf 7's features, then `more`.
fn leaves(writer: &mut Writer<'_>, more: &[u32]) {
    let first = [(0, 7), (0x8000_0000, 0x8000_0008), (1, 0), (7, 0)];
    let more = more.iter().map(|&leaf| (leaf, 0));
    let entries = first.into_iter().chain(more).map(|(leaf, eax)| Cpuid {
        leaf,
        eax,
        ..Cpuid::default()
    });
    let section = writer.section(Tag::CPUID, |p| {
        entries.into_iter().try_for_each(|e| p.entry(&e))
    });
    section.unwrap();
}

/// The record of a boot of hv, in `buffer`, whose BootInfo has the header that hv takes and locates
/// [`MAP`] and the command line `root`, but for `change`.
fn hv_record(buffer: &mut [u8], change: fn(&mut BootInfo)) -> &[u8] {
    // SAFETY: BootInfo is made of integers only, so zeroed bytes are a valid one.
    let mut info: BootInfo = unsafe { std::mem::zeroed() };
    info.magic = BOOT_INFO_MAGIC;
    info.version = BOOT_INFO_VERSION;
    info.size = size_of::<BootInfo>() as u32;
    info.memory_map = Located {
        base: 0x1000,
        size: 96,
        descriptor_size: 48,
        descriptor_version: 1,
    };
    info.root.cmdline = PhysRange {
        base: 0x2000,
        size: 4,
    };
    change(&mut info);
    let mut writer = Writer::new(buffer).unwrap();
    writer.boot_info(0x3000, &info).unwrap();
    writer.memory_map(&MAP).unwrap();
    leaves(&mut writer, &[]);
    readings(&mut writer, &[], 64, true);
    vtd(&mut writer, &[], &[]);
    writer.section(Tag::CMDLINE, |p| p.put(b"root\0")).unwrap();
    writer.finish()
}

/// The record of a native boot, in `buffer`: `map`, CPUID's leaves with `more`, the readings, and
/// what `then` writes.
fn native_record<'a>(
    buffer: &'a mut [u8],
    map: &MemoryMap<'_>,
    more: &[u32],
    then: impl FnOnce(&mut Writer<'a>),
) -> &'a [u8] {
    let mut writer = Writer::new(buffer).unwrap();
    writer.memory_map(map).unwrap();
    leaves(&mut writer, more);
    readings(&mut writer, &[], 64, true);
    vtd(&mut writer, &[], &[]);
    then(&mut writer);
    writer.finish()
}

/// Writes the sections of readings: VMX's, `vmx`; the locks', the host bridge's first `dwords`
/// configuration doublewords; and, if `mtrrs`, the MTRRs', empty.
fn readings(writer: &mut Writer<'_>, vmx: &[Reading], dwords: u32, mtrrs: bool) {
    let section = writer.section(Tag::VMX, |p| vmx.iter().try_for_each(|r| p.entry(r)));
    section.unwrap();
    let config = (0..dwords).map(|dword| Reading {
        space: Reading::HOST_BRIDGE,
        index: dword * 4,
        value: 0,
    });
    let locks = writer.section(Tag::LOCKS, |p| {
        config.into_iter().try_for_each(|r| p.entry(&r))
    });
    locks.unwrap();
    if mtrrs {
        writer.section(Tag::MTRRS, |_| Ok(())).unwrap();
    }
}

/// A native boot's record, in `buffer`, with the readings of [`readings`].
fn readings_record<'a>(
    buffer: &'a mut [u8],
    vmx: &[Reading],
    dwords: u32,
    mtrrs: bool,
) -> &'a [u8] {
    let mut writer = Writer::new(buffer).unwrap();
    writer.memory_map(&MAP).unwrap();
    leaves(&mut writer, &[]);
    readings(&mut writer, vmx, dwords, mtrrs);
    vtd(&mut writer, &[], &[]);
    writer.finish()
}

/// A native boot's record, in `buffer`, whose CPUID reports MTRRs, with the MSRs `locks` among the
/// locks' readings and `mtrrs` as the MTRRs', IA32_MTRRCAP's readings with the values `caps`, the
/// locks' and the MTRRs'.
fn mtrr_record<'a>(buffer: &'a mut [u8], caps: [u64; 2], locks: &[u32], mtrrs: &[u32]) -> &'a [u8] {
    msr_record(buffer, 1 << 12, caps, locks, mtrrs)
}

/// [`mtrr_record`]'s record, but whose CPUID leaf 1 has EDX `edx`.
fn msr_record<'a>(
    buffer: &'a mut [u8],
    edx: u32,
    caps: [u64; 2],
    locks: &[u32],
    mtrrs: &[u32],
) -> &'a [u8] {
    let msr = |cap: u64| {
        move |&index: &u32| Reading {
            space: Reading::MSR,
            index,
            value: if index == 0xfe { cap } else { 0 },
        }
    };
    let mut writer = Writer::new(buffer).unwrap();
    writer.memory_map(&MAP).unwrap();
    let leaves = [
        (0, 7, 0),
        (1, 0, edx),
        (7, 0, 0),
        (0x8000_0000, 0x8000_0008, 0),
    ];
    let leaves = leaves.map(|(leaf, eax, edx)| Cpuid {
        leaf,
        eax,
        edx,
        ..Cpuid::default()
    });
    let cpuid = writer.section(Tag::CPUID, |p| leaves.iter().try_for_each(|e| p.entry(e)));
    cpuid.unwrap();
    writer.section(Tag::VMX, |_| Ok(())).unwrap();
    let config = (0..64).map(|dword| Reading {
        space: Reading::HOST_BRIDGE,
        index: dword * 4,
        value: 0,
    });
    let locks = config.chain(locks.iter().map(msr(caps[0])));
    writer
        .section(Tag::LOCKS, |p| {
            locks.into_iter().try_for_each(|r| p.entry(&r))
        })
        .unwrap();
    let mtrrs = mtrrs.iter().map(msr(caps[1]));
    writer
        .section(Tag::MTRRS, |p| {
            mtrrs.into_iter().try_for_each(|r| p.entry(&r))
        })
        .unwrap();
    vtd(&mut writer, &[], &[]);
    writer.finish()
}

/// Writes VT-d's sections: a unit's registers at each of `units`, a queue at each of `queues`, and
/// no reading of the processor's own units, whose host bridge hv doesn't know.
fn vtd(writer: &mut Writer<'_>, units: &[u64], queues: &[u64]) {
    dmars_units(writer, units, queues);
    writer.section(Tag::VTD_BASES, |_| Ok(())).unwrap();
}

/// Writes [`vtd`]'s sections of the DMAR's units alone.
fn dmars_units(writer: &mut Writer<'_>, units: &[u64], queues: &[u64]) {
    let units = units.iter().map(|&base| VtdUnit {
        base,
        ..VtdUnit::default()
    });
    let queues = queues.iter().map(|&base| VtdQueue {
        base,
        ..VtdQueue::default()
    });
    let section = writer.section(Tag::VTD, |p| {
        units.into_iter().try_for_each(|u| p.entry(&u))
    });
    section.unwrap();
    let section = writer.section(Tag::VTD_QUEUES, |p| {
        queues.into_iter().try_for_each(|q| p.entry(&q))
    });
    section.unwrap();
}

/// A native boot's record, in `buffer`, with `dmar`, if any, and VT-d's sections of [`vtd`].
fn vtd_record<'a>(
    buffer: &'a mut [u8],
    dmar: Option<&[u8]>,
    units: &[u64],
    queues: &[u64],
) -> &'a [u8] {
    let mut writer = Writer::new(buffer).unwrap();
    writer.memory_map(&MAP).unwrap();
    if let Some(dmar) = dmar {
        writer.section(Tag::DMAR, |p| p.put(dmar)).unwrap();
    }
    leaves(&mut writer, &[]);
    readings(&mut writer, &[], 64, true);
    vtd(&mut writer, units, queues);
    writer.finish()
}

/// A DMAR whose DRHDs, without device scopes, have the register bases `bases`.
fn dmar(bases: &[u64]) -> Vec<u8> {
    let mut table = b"DMAR".to_vec();
    table.resize(48, 0);
    for base in bases {
        // A DRHD of 16 bytes, of segment 0.
        table.extend([0, 0, 16, 0, 0, 0, 0, 0]);
        table.extend(base.to_le_bytes());
    }
    let length = table.len() as u32;
    table[4..8].copy_from_slice(&length.to_le_bytes());
    let sum = table.iter().fold(0u8, |sum, byte| sum.wrapping_add(*byte));
    table[9] = sum.wrapping_neg();
    table
}

#[test]
fn bootinfo_records_locate_their_own_map_and_command_line() {
    check_record(hv_record(&mut [0; 2048], |_| {})).unwrap();
    let changes: [fn(&mut BootInfo); 8] = [
        |info| info.magic = 0,
        |info| info.version = BOOT_INFO_VERSION - 1,
        |info| info.size = 0,
        |info| info.memory_map.size = 48,
        |info| info.memory_map.descriptor_size = 40,
        |info| info.memory_map.descriptor_version = 2,
        |info| info.root.cmdline.size = 5,
        // Past any command line, and past the addition that the check makes.
        |info| info.root.cmdline.size = u64::MAX,
    ];
    for change in changes {
        assert!(check_record(hv_record(&mut [0; 2048], change)).is_err());
    }
    // A native boot's record has no BootInfo or command line.
    let mut buffer = [0; 2048];
    check_record(native_record(&mut buffer, &MAP, &[0x8000_0008], |_| {})).unwrap();
    let cut = MemoryMap {
        descriptors: &[7; 95],
        ..MAP
    };
    assert!(check_record(native_record(&mut [0; 2048], &cut, &[], |_| {})).is_err());
    let cmdline = |w: &mut Writer<'_>| w.section(Tag::CMDLINE, |p| p.put(b"root\0")).unwrap();
    assert!(check_record(native_record(&mut [0; 2048], &MAP, &[], cmdline)).is_err());
    assert!(check_record(b"HVBMREC1").is_err());
}

#[test]
fn bootinfo_records_hold_cpuids_ranges() {
    for past in [8, 0x8000_0021] {
        assert!(check_record(native_record(&mut [0; 2048], &MAP, &[past], |_| {})).is_err());
    }
    let mut buffer = [0; 2048];
    let mut writer = Writer::new(&mut buffer).unwrap();
    writer.memory_map(&MAP).unwrap();
    readings(&mut writer, &[], 64, true);
    vtd(&mut writer, &[], &[]);
    assert!(check_record(writer.unfinished()).is_err());
    // Two entries for leaf 1, which the checks of the readings would take apart.
    assert!(check_record(native_record(&mut [0; 2048], &MAP, &[1], |_| {})).is_err());
    // Leaf 0 reaches leaves 1 and 7, whose bits decide the readings: a record that lacks either
    // fails, and one with both passes.
    for missing in [None, Some(1), Some(7)] {
        let mut buffer = [0; 2048];
        let mut writer = Writer::new(&mut buffer).unwrap();
        writer.memory_map(&MAP).unwrap();
        let entries: Vec<Cpuid> = [(0, 7), (0x8000_0000, 0x8000_0008), (1, 0), (7, 0)]
            .into_iter()
            .filter(|&(leaf, _)| Some(leaf) != missing)
            .map(|(leaf, eax)| Cpuid {
                leaf,
                eax,
                ..Cpuid::default()
            })
            .collect();
        let cpuid = writer.section(Tag::CPUID, |p| entries.iter().try_for_each(|e| p.entry(e)));
        cpuid.unwrap();
        readings(&mut writer, &[], 64, true);
        vtd(&mut writer, &[], &[]);
        assert_eq!(check_record(writer.finish()).is_ok(), missing.is_none());
    }
}

#[test]
fn bootinfo_records_hold_the_dmars_units_in_its_order() {
    let units = [0xfed9_0000, 0xfed9_1000];
    let table = dmar(&units);
    check_record(vtd_record(&mut [0; 2048], Some(&table), &units, &units)).unwrap();
    check_record(vtd_record(&mut [0; 2048], None, &[], &[])).unwrap();
    let swapped = [units[1], units[0]];
    let wrong: [(&[u64], &[u64]); 3] = [
        (&units[..1], &units),
        (&units, &units[1..]),
        (&swapped, &swapped),
    ];
    for (with, queues) in wrong {
        assert!(check_record(vtd_record(&mut [0; 2048], Some(&table), with, queues)).is_err());
    }
    let one = &units[..1];
    assert!(check_record(vtd_record(&mut [0; 2048], None, one, one)).is_err());
    // A DMAR that doesn't parse, one with bytes past its end, and one shorter than an ACPI header
    // that says it's whole.
    let mut sum = table.clone();
    sum[9] ^= 1;
    let mut longer = table.clone();
    longer.push(0);
    let short = b"DMAR\x08\x00\x00\x00".to_vec();
    for table in [sum, longer, short] {
        assert!(check_record(vtd_record(&mut [0; 2048], Some(&table), &units, &units)).is_err());
    }
    // hv refuses a base of 0 or an unaligned one, at which hvloader reads nothing: the record then
    // has the DMAR, but neither VT-d section.
    for base in [0, 0xfed9_0001] {
        let table = dmar(&[base]);
        let bases = &[base];
        assert!(check_record(vtd_record(&mut [0; 2048], Some(&table), bases, bases)).is_err());
        let mut buffer = [0; 2048];
        let mut writer = Writer::new(&mut buffer).unwrap();
        writer.memory_map(&MAP).unwrap();
        writer.section(Tag::DMAR, |p| p.put(&table)).unwrap();
        leaves(&mut writer, &[]);
        readings(&mut writer, &[], 64, true);
        writer.section(Tag::VTD_BASES, |_| Ok(())).unwrap();
        check_record(writer.finish()).unwrap();
    }
}

#[test]
fn bootinfo_records_read_no_own_vtd_unit_of_an_unknown_host_bridge() {
    let mut buffer = [0; 2048];
    let mut writer = Writer::new(&mut buffer).unwrap();
    writer.memory_map(&MAP).unwrap();
    leaves(&mut writer, &[]);
    readings(&mut writer, &[], 64, true);
    dmars_units(&mut writer, &[], &[]);
    let register = Reading {
        space: Reading::MCHBAR,
        index: 0x5410,
        value: 0,
    };
    let section = writer.section(Tag::VTD_BASES, |p| p.entry(&register));
    section.unwrap();
    let error = check_record(writer.finish()).unwrap_err().to_string();
    let why = "section 13 reads register 0x5410 of space 6, which hvloader doesn't read there";
    assert!(error.contains(why), "{error}");
}

#[test]
fn a_record_is_its_boots_native_or_of_hv() {
    let hv = hv_record(&mut [0; 2048], |_| {}).to_vec();
    let mut buffer = [0; 2048];
    let mut writer = Writer::new(&mut buffer).unwrap();
    writer.memory_map(&MAP).unwrap();
    let native = writer.unfinished().to_vec();
    check_boot(&hv, false).unwrap();
    check_boot(&native, true).unwrap();
    // check_record takes both, so only the scenario's word tells which boot wrote one.
    assert!(check_boot(&hv, true).is_err());
    assert!(check_boot(&native, false).is_err());
}

#[test]
fn a_boot_of_hvs_record_has_the_map_that_hv_logs() {
    let com1 = concat!(
        "hvloader: this boot's directory is HVRESULTS\\boot\\0000\r\n",
        "hv: BootInfo v5: 2 memory map entries\r\n",
        "hvloader: this boot's directory is HVRESULTS\\boot\\0001\r\n",
        "hv: previous boot: BootInfo v5: 2 memory map entries\r\n",
        "hv: BootInfo v5: 3 memory map entries\r\n",
        "hvloader: this boot's directory is HVRESULTS\\boot\\0002\r\n",
    );
    let entries = boot_entries(com1);
    assert!(entries.into_iter().eq([("0000", 2), ("0001", 3)]));
    // [`MAP`] has 2 descriptors; without hv's line, the log says nothing.
    let record = hv_record(&mut [0; 2048], |_| {}).to_vec();
    check_map(&record, Some(2)).unwrap();
    assert!(check_map(&record, Some(3)).is_err());
    check_map(&record, None).unwrap();
}

#[test]
fn a_records_boot_is_its_paths_directory_under_boot() {
    assert_eq!(boot_dir("boot/0000/bootinfo.bin"), Some("0000"));
    // Another spelling of the same path names the same boot.
    assert_eq!(boot_dir("boot//0001/bootinfo.bin"), Some("0001"));
    assert_eq!(boot_dir("bootinfo.bin"), None);
    assert_eq!(boot_dir("probe/0000/bootinfo.bin"), None);
}

#[test]
fn hvresults_must_hold_each_listed_file() {
    let dir = env::temp_dir().join(format!("hv-xtask-check-results-{}", process::id()));
    let boot = dir.join("HVRESULTS").join("boot").join("0000");
    // A directory where the record should be a file.
    fs::create_dir_all(boot.join("bootinfo.bin")).unwrap();
    fs::write(boot.join("hvloader.log"), b"hvloader: a line\n").unwrap();
    let listed = |files: &[&str]| Some(files.iter().map(|file| file.to_string()).collect());
    let log = "boot/0000/hvloader.log";
    let held = check_results(&listed(&[log]), &[], &dir, "");
    let missing = check_results(&listed(&[log, "boot/0001/hvloader.log"]), &[], &dir, "");
    let directory = check_results(&listed(&["boot/0000/bootinfo.bin"]), &[], &dir, "");
    // Without a list, or with an empty one, nothing need be there.
    let unlisted =
        [None, listed(&[])].map(|results| check_results(&results, &[], &dir.join("no"), ""));
    fs::remove_dir_all(&dir).ok();
    held.unwrap();
    let missing = missing.unwrap_err().to_string();
    assert!(missing.contains("boot/0001/hvloader.log"), "{missing}");
    assert!(directory.is_err());
    for unlisted in unlisted {
        unlisted.unwrap();
    }
}

#[test]
fn bootinfo_records_hold_each_reading_in_its_sections_space() {
    let msr = Reading {
        space: Reading::MSR,
        index: 0x480,
        value: 1,
    };
    // A processor without VMX has no VMX readings (but see the next test).
    check_record(readings_record(&mut [0; 2048], &[], 64, true)).unwrap();
    let config = Reading {
        space: Reading::HOST_BRIDGE,
        ..msr
    };
    assert!(check_record(readings_record(&mut [0; 2048], &[config], 64, true)).is_err());
    assert!(check_record(readings_record(&mut [0; 2048], &[], 63, true)).is_err());
    assert!(check_record(readings_record(&mut [0; 2048], &[], 64, false)).is_err());
}

/// A native boot's record, in `buffer`, whose CPUID leaf 1 has ECX `ecx`, with the VMX section's MSR
/// readings `vmx`, each an index and a value.
fn vmx_record<'a>(buffer: &'a mut [u8], ecx: u32, vmx: &[(u32, u64)]) -> &'a [u8] {
    let mut writer = Writer::new(buffer).unwrap();
    writer.memory_map(&MAP).unwrap();
    let leaves = [
        (0, 7, 0),
        (1, 0, ecx),
        (7, 0, 0),
        (0x8000_0000, 0x8000_0008, 0),
    ];
    let leaves = leaves.map(|(leaf, eax, ecx)| Cpuid {
        leaf,
        eax,
        ecx,
        ..Cpuid::default()
    });
    let cpuid = writer.section(Tag::CPUID, |p| leaves.iter().try_for_each(|e| p.entry(e)));
    cpuid.unwrap();
    let vmx: Vec<Reading> = (vmx.iter())
        .map(|&(index, value)| Reading {
            space: Reading::MSR,
            index,
            value,
        })
        .collect();
    readings(&mut writer, &vmx, 64, true);
    vtd(&mut writer, &[], &[]);
    writer.finish()
}

#[test]
fn bootinfo_records_read_exactly_the_vmx_msrs_that_the_processor_reports() {
    let base: Vec<(u32, u64)> = (0x480..=0x489).map(|index| (index, 0)).collect();
    check_record(vmx_record(&mut [0; 2048], 1 << 5, &base)).unwrap();
    // Without VMX, none.
    check_record(vmx_record(&mut [0; 2048], 0, &[])).unwrap();
    assert!(check_record(vmx_record(&mut [0; 2048], 0, &base)).is_err());
    // Lacking one, or with a TRUE MSR that IA32_VMX_BASIC doesn't report.
    assert!(check_record(vmx_record(&mut [0; 2048], 1 << 5, &base[1..])).is_err());
    let extra: Vec<(u32, u64)> = base.iter().copied().chain([(0x48d, 0)]).collect();
    assert!(check_record(vmx_record(&mut [0; 2048], 1 << 5, &extra)).is_err());
    // Once IA32_VMX_BASIC reports the TRUE MSRs, the record needs them.
    let mut reported = base.clone();
    reported[0].1 = 1 << 55;
    assert!(check_record(vmx_record(&mut [0; 2048], 1 << 5, &reported)).is_err());
    reported.extend((0x48d..=0x490).map(|index| (index, 0)));
    check_record(vmx_record(&mut [0; 2048], 1 << 5, &reported)).unwrap();
}

#[test]
fn bootinfo_records_read_the_mtrrs_that_cpuid_reports() {
    check_record(mtrr_record(&mut [0; 2048], [0; 2], &[0xfe], &[0xfe, 0x2ff])).unwrap();
    let lacking: [(&[u32], &[u32]); 3] = [
        (&[], &[0xfe, 0x2ff]),
        (&[0xfe], &[0x2ff]),
        (&[0xfe], &[0xfe]),
    ];
    for (locks, mtrrs) in lacking {
        assert!(check_record(mtrr_record(&mut [0; 2048], [0; 2], locks, mtrrs)).is_err());
    }
    // IA32_MTRRCAP reports the fixed ranges and two variable ranges, each of whose MTRRs counts.
    let fixed = [
        0x250, 0x258, 0x259, 0x268, 0x269, 0x26a, 0x26b, 0x26c, 0x26d, 0x26e, 0x26f,
    ];
    let all: Vec<u32> = ([0xfe, 0x2ff].into_iter())
        .chain(fixed)
        .chain(0x200..0x204)
        .collect();
    check_record(mtrr_record(&mut [0; 2048], [0x102; 2], &[0xfe], &all)).unwrap();
    for missing in [0x250, 0x26f, 0x201, 0x202] {
        let some: Vec<u32> = all.iter().copied().filter(|&i| i != missing).collect();
        assert!(check_record(mtrr_record(&mut [0; 2048], [0x102; 2], &[0xfe], &some)).is_err());
    }
    // The locks' and the MTRRs' readings of IA32_MTRRCAP must agree.
    for caps in [[0x100, 0x102], [0x102, 0x902]] {
        assert!(check_record(mtrr_record(&mut [0; 2048], caps, &[0xfe], &all)).is_err());
    }
    // Past the 16 variable ranges that hv takes, IA32_MTRRCAP alone tells that hv refuses.
    check_record(mtrr_record(&mut [0; 2048], [0x529; 2], &[0xfe], &[0xfe])).unwrap();
    // Nor may the MTRRs' section read what IA32_MTRRCAP doesn't report: a pair past its count, or past
    // the variable ranges that hv takes, anything but IA32_MTRRCAP.
    let extra: Vec<u32> = all.iter().copied().chain([0x204]).collect();
    assert!(check_record(mtrr_record(&mut [0; 2048], [0x102; 2], &[0xfe], &extra)).is_err());
    assert!(
        check_record(mtrr_record(
            &mut [0; 2048],
            [0x529; 2],
            &[0xfe],
            &[0xfe, 0x2ff]
        ))
        .is_err()
    );
    // Where CPUID reports no MTRRs, neither section reads any.
    check_record(msr_record(&mut [0; 2048], 0, [0; 2], &[], &[])).unwrap();
    assert!(check_record(msr_record(&mut [0; 2048], 0, [0; 2], &[0xfe], &[])).is_err());
    assert!(check_record(msr_record(&mut [0; 2048], 0, [0; 2], &[], &[0xfe])).is_err());
    // Nor may a section read a register twice, even alike.
    let twice: Vec<u32> = all.iter().copied().chain([0xfe]).collect();
    assert!(check_record(mtrr_record(&mut [0; 2048], [0x102; 2], &[0xfe, 0xfe], &all)).is_err());
    assert!(check_record(mtrr_record(&mut [0; 2048], [0x102; 2], &[0xfe], &twice)).is_err());
}

/// Writes the section `tag` of readings, each a space, an index, and a value.
fn reading_section(w: &mut Writer<'_>, tag: Tag, readings: &[(u32, u32, u64)]) {
    let entry = |&(space, index, value): &(u32, u32, u64)| Reading {
        space,
        index,
        value,
    };
    (w.section(tag, |p| {
        readings.iter().try_for_each(|r| p.entry(&entry(r)))
    }))
    .unwrap();
}

#[test]
fn bootinfo_records_end_with_the_marker_and_the_tco_as_found_and_as_armed() {
    /// Checks a native boot's record with the watchdog's sections that hvloader found and armed.
    fn check(
        found: Option<&[(u32, u32, u64)]>,
        armed: Option<&[(u32, u32, u64)]>,
    ) -> anyhow::Result<()> {
        check_record(native_record(&mut [0; 2048], &MAP, &[], |w| {
            if let Some(found) = found {
                reading_section(w, Tag::WATCHDOG, found);
            }
            if let Some(armed) = armed {
                reading_section(w, Tag::WATCHDOG_ARMED, armed);
            }
        }))
    }
    let (t, r) = (Reading::TCO, Reading::RCBA);
    let found = [(t, 4, 0), (t, 6, 2), (t, 8, 0x800), (r, 0x3410, 0x20)];
    let armed = [(t, 8, 0), (t, 0x12, 500), (r, 0x3410, 0)];
    check(None, None).unwrap();
    check(Some(&found), Some(&armed)).unwrap();
    // Without GCS as found, or the TCO as armed, or with no TCO found.
    assert!(check(Some(&found[..3]), Some(&armed)).is_err());
    assert!(check(Some(&found), None).is_err());
    assert!(check(None, Some(&armed)).is_err());
    // Armed with the timer halted, or with NO_REBOOT set.
    let halted = [(t, 8, 0x800), (t, 0x12, 500), (r, 0x3410, 0)];
    let no_reboot = [(t, 8, 0), (t, 0x12, 500), (r, 0x3410, 0x20)];
    assert!(check(Some(&found), Some(&halted)).is_err());
    assert!(check(Some(&found), Some(&no_reboot)).is_err());
    // Armed with fewer ticks than hvloader programs in TCO_TMR's low ten bits, whose reserved
    // bits above don't count.
    for tmr in [0, 1, 0x400, 0x401] {
        let few = [(t, 8, 0), (t, 0x12, tmr), (r, 0x3410, 0)];
        assert!(check(Some(&found), Some(&few)).is_err());
    }
    let least = [(t, 8, 0), (t, 0x12, 0x402), (r, 0x3410, 0)];
    check(Some(&found), Some(&least)).unwrap();
    let mut buffer = [0; 2048];
    let mut writer = Writer::new(&mut buffer).unwrap();
    writer.memory_map(&MAP).unwrap();
    leaves(&mut writer, &[]);
    readings(&mut writer, &[], 64, true);
    vtd(&mut writer, &[], &[]);
    assert!(check_record(writer.unfinished()).is_err());
}

#[test]
fn a_records_second_timeout_is_the_one_that_its_boots_hvloader_logs() {
    let (t, r) = (Reading::TCO, Reading::RCBA);
    let record = |tco2_sts: u64| {
        let found = [(t, 4, 8), (t, 6, tco2_sts), (t, 8, 0), (r, 0x3410, 0)];
        native_record(&mut [0; 2048], &MAP, &[], |w| {
            reading_section(w, Tag::WATCHDOG, &found);
        })
        .to_vec()
    };
    // hvloader's line, as watchdog-reset's second boot logs it.
    let said = "hvloader: the platform's watchdog ran out a second time before this boot, which \
                resets the machine unless NO_REBOOT was set\n";
    let quiet = "hvloader: this boot's directory is HVRESULTS\\boot\\0001\n";
    check_watchdog(&record(6), Some(said)).unwrap();
    check_watchdog(&record(4), Some(quiet)).unwrap();
    check_watchdog(&record(6), None).unwrap();
    assert!(check_watchdog(&record(6), Some(quiet)).is_err());
    assert!(check_watchdog(&record(4), Some(said)).is_err());
    // q35's TCO is always there, so a record without its section lost it.
    assert!(check_watchdog(native_record(&mut [0; 2048], &MAP, &[], |_| {}), None).is_err());
}

#[test]
fn the_roots_hv_toml_skips_linuxs_timer_check() {
    let boot = |cmdline: &str| RootBoot {
        kernel: b"kernel".to_vec(),
        initrd: b"initrd".to_vec(),
        cmdline: cmdline.to_owned(),
    };
    // The root's command line, as hvloader reads it from the hv.toml on the ESP.
    let cmdline = |files: Vec<(String, Vec<u8>)>| {
        let (_, toml) = files
            .into_iter()
            .find(|(path, _)| path == "EFI/hv/hv.toml")
            .unwrap();
        let toml = String::from_utf8(toml).unwrap();
        hvloader_core::config::parse(&toml)
            .unwrap()
            .root
            .cmdline
            .to_owned()
    };
    let disk = "root=PARTUUID=0f1e console=ttyS1,115200";
    // A scenario's arguments end with a quoted `systemd.run`, as child-linux's do; it stays last.
    let args = r#"printk.devkmsg=on systemd.run="/usr/bin/sh -c 'exec bash /run/hv-esp/hv-test/driver.sh'""#;
    let files = root_boot_files(boot(disk), false, Some(args), None, false).unwrap();
    assert_eq!(cmdline(files), format!("{disk} no_timer_check {args}"));
    let files = root_boot_files(boot(disk), false, None, None, false).unwrap();
    assert_eq!(cmdline(files), format!("{disk} no_timer_check"));
    // A root on a USB stick keeps the machine's internal disks down, as the USB image's does.
    let files = root_boot_files(boot(disk), true, Some(args), None, false).unwrap();
    assert_eq!(
        cmdline(files),
        format!("{disk} {STICK_ARGS} no_timer_check {args}")
    );
    // The parts are one space apart, whatever whitespace surrounds them, and empty ones add none.
    let files = root_boot_files(boot(disk), false, Some("  quiet "), None, false).unwrap();
    assert_eq!(cmdline(files), format!("{disk} no_timer_check quiet"));
    let files = root_boot_files(boot(""), false, Some(" "), None, false).unwrap();
    assert_eq!(cmdline(files), "no_timer_check");
}

#[test]
fn hv_toml_boots_the_roots_kernel_with_its_cmdline() {
    // Both quotes would make a TOML serializer pick a multi-line string, which hvloader rejects.
    let cmdline = r#"root=PARTUUID=0f1e console=ttyS1,115200 hv.test="it's \b""#;
    let config = hvloader_core::config::parse(&hv_toml(cmdline, None, false).unwrap()).unwrap();
    assert_eq!(config.hv.image, r"\EFI\hv\hv.elf");
    assert_eq!(config.root.kernel, r"\EFI\hv\vmlinuz");
    assert_eq!(
        config.root.initrd.as_deref(),
        Some(r"\EFI\hv\initramfs.img")
    );
    assert_eq!(config.root.cmdline, cmdline);
    assert!(config.hv.unsafe_vtd_without_catch_all);
    assert!(config.hv.unsafe_unlocked_platform);
    assert_eq!(config.hv.partitions, hv_abi::boot::DEFAULT_PARTITIONS);
    assert!(!config.hv.smt);
    // A scenario's partition cap, such as children-4x's four children and the root.
    let config = hvloader_core::config::parse(&hv_toml(cmdline, Some(5), false).unwrap()).unwrap();
    assert_eq!(config.hv.partitions, 5);
    assert_eq!(config.root.cmdline, cmdline);
    // A scenario with SMT on, such as children-smt-on.
    let config = hvloader_core::config::parse(&hv_toml(cmdline, None, true).unwrap()).unwrap();
    assert!(config.hv.smt);
    assert_eq!(config.root.cmdline, cmdline);
    assert!(hv_toml("console=ttyS1\nquiet", None, false).is_err());
}

#[test]
fn exit_codes_map_to_outcomes() {
    let expected = Exit::DebugExit(0x10);
    assert!(check_exit(Some(0x21), expected).is_ok());
    let error = |code| check_exit(code, expected).unwrap_err().to_string();
    assert!(
        error(Some(0x23)).contains("wrote 0x11"),
        "{}",
        error(Some(0x23))
    );
    assert!(error(Some(0)).contains("without writing"));
    assert!(error(Some(1)).contains("QEMU failed"));
    assert!(error(None).contains("QEMU failed"));
    // STATUS_ACCESS_VIOLATION is odd too, but it's QEMU crashing, not the guest's isa-debug-exit.
    let crash = error(Some(0xc000_0005_u32.cast_signed()));
    assert!(
        crash.contains("QEMU failed (exit code 0xc0000005)"),
        "{crash}"
    );
}

#[test]
fn shutdown_scenarios_pass_on_status_0_only() {
    assert!(check_exit(Some(0), Exit::Shutdown).is_ok());
    let error = |code| check_exit(code, Exit::Shutdown).unwrap_err().to_string();
    let debug_exit = error(Some(0x21));
    assert!(
        debug_exit.contains("wrote 0x10") && debug_exit.contains("a power-off or a reset"),
        "{debug_exit}"
    );
    assert!(error(Some(1)).contains("QEMU failed"));
    assert!(error(None).contains("QEMU failed"));
    assert!(error(Some(0xc000_0005_u32.cast_signed())).contains("QEMU failed"));
}

#[test]
fn a_run_that_times_out_fails() {
    let timed_out = check_outcome(None, 5, Exit::Shutdown).unwrap_err();
    assert_eq!(timed_out.to_string(), "timed out after 5s");
    assert!(check_outcome(None, 5, Exit::DebugExit(0x10)).is_err());
    assert!(check_outcome(Some(Some(0)), 5, Exit::Shutdown).is_ok());
}

#[test]
fn markers_tell_a_power_off_from_a_reset() {
    let serial = Serial {
        com1: Vec::new(),
        com2: vec!["reboot: Power down".to_owned()],
        kvm_skip: Vec::new(),
    };
    let logs = |root: &str| [String::new(), root.to_owned()];
    assert!(check_markers(&logs("reboot: Power down\r\n"), &serial).is_ok());
    let reset = check_markers(&logs("reboot: Restarting system\r\n"), &serial).unwrap_err();
    assert!(reset.to_string().contains("Power down"), "{reset}");
}

#[test]
fn markers_must_appear_in_order() {
    let markers = ["hvloader: started".to_owned(), "hv: BootInfo".to_owned()];
    let log = "BdsDxe: starting\r\nhvloader: started\r\nhv: BootInfo v1\r\n";
    assert_eq!(first_missing(log, &markers), None);
    let reversed = "hv: BootInfo v1\r\nhvloader: started\r\n";
    assert_eq!(first_missing(reversed, &markers), Some("hv: BootInfo"));
    assert_eq!(first_missing("", &markers[..1]), Some("hvloader: started"));
    assert_eq!(first_missing("", &[]), None);
}

#[test]
fn release_candidates_count_as_their_release() {
    let release = "QEMU emulator version 11.1.0 (v11.1.0-12130-ge470268ff4)\nCopyright";
    assert_eq!(version(release), Some((11, 1, 0)));
    assert_eq!(
        version("QEMU emulator version 11.1.90 (v11.2.0-rc0)"),
        Some((11, 2, 0))
    );
    assert_eq!(
        version("QEMU emulator version 10.2.1 (Debian 1:10.2.1+ds-1)"),
        Some((10, 2, 1))
    );
    assert_eq!(version("QEMU emulator version 11.1"), Some((11, 1, 0)));
    assert_eq!(version("qemu: unknown option"), None);
}

#[test]
fn only_fixed_amd_iommus_walk_large_pages() {
    for old in [(10, 1, 2), (10, 2, 1), (10, 2, 3), (11, 0, 0), (11, 0, 1)] {
        assert!(!walks_large_pages(old), "{old:?}");
    }
    for fixed in [
        (10, 2, 4),
        (11, 0, 2),
        (11, 0, 5),
        (11, 1, 0),
        (11, 2, 0),
        (12, 0, 0),
    ] {
        assert!(walks_large_pages(fixed), "{fixed:?}");
    }
}

#[test]
fn printable_drops_escape_sequences_and_controls() {
    let cases = [
        ("\x1b[0m\x1b[1;37;40mBdsDxe\x1b[2J: ok", "BdsDxe: ok"),
        ("before\x1b(Bafter", "beforeafter"),
        ("\x1b]0;OVMF\x07title, \x1b]2;OVMF\x1b\\gone", "title, gone"),
        ("\x1bPq#0;2;0;0;0\x1b\\dcs", "dcs"),
        ("\x1b7saved\x1b8\t\r", "saved"),
        ("unterminated \x1b]0;title", "unterminated "),
        ("trailing \x1b", "trailing "),
    ];
    for (line, text) in cases {
        assert_eq!(printable(line), text, "{line:?}");
    }
}

#[test]
fn systemd_timing_out_in_the_guest_shows_in_its_console() {
    // systemd colors its status, not its message.
    let device = "[\u{1b}[0;1;31m TIME \u{1b}[0m] Timed out waiting for device dev-sda1.device.";
    assert!(systemd_timed_out(device));
    assert!(systemd_timed_out(
        "[ TIME ] Timed out mounting boot-efi.mount - /boot/efi."
    ));
    assert!(!systemd_timed_out(
        "[  OK  ] Reached target multi-user.target."
    ));
}

#[test]
fn a_boot_is_through_the_firmware_once_hvloader_prints() {
    // OVMF's console on COM1, as a boot that hangs in the firmware leaves it.
    let firmware = b"\x1b[2J\x1b[01;01H\x1b[=3h\x1b[2J\x1b[01;01HBdsDxe: loading Boot0001";
    assert!(!hvloader_started(firmware));
    assert!(!hvloader_started(b""));
    let loaded =
        b"BdsDxe: starting Boot0001\r\nhvloader: persistent log region at 0x4000000, new\r\n";
    assert!(hvloader_started(loaded));
}

#[test]
fn a_firmware_hang_stays_one_through_anyhow() {
    // The watchdog's poll fails with it, and only it makes a KVM run boot again.
    let poll = || -> anyhow::Result<()> {
        anyhow::ensure!(false, FirmwareHang);
        Ok(())
    };
    let error = poll().unwrap_err();
    assert!(error.is::<FirmwareHang>());
    assert!(!anyhow::anyhow!("hv: error: stopped").is::<FirmwareHang>());
}

#[test]
fn kvm_modules_say_whether_they_nest() {
    // kvm_intel says Y or N, and kvm_amd 1 or 0, each with a newline.
    for on in ["Y\n", "1\n", "y"] {
        assert!(nesting_on(on), "{on:?}");
    }
    for off in ["N\n", "0\n", ""] {
        assert!(!nesting_on(off), "{off:?}");
    }
}

#[test]
fn a_local_disk_is_in_the_local_images_directory_or_its_scenario_is_skipped() {
    let disk = |image: &str| LocalDisk {
        image: image.to_owned(),
        format: DiskFormat::Vpc,
        serial: "hvchild".to_owned(),
        made_by: "a tool".to_owned(),
    };
    // The repository's tests stand in for the local images' directory.
    let images = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("tests");
    assert_eq!(
        local_image(Some(&images), &disk("scenarios/README.md")),
        Ok(images.join("scenarios").join("README.md"))
    );
    let missing = local_image(Some(&images), &disk("scenarios/windows.vhd")).unwrap_err();
    let path = images.join("scenarios").join("windows.vhd");
    assert_eq!(
        missing,
        format!("{} isn't there: a tool makes it", path.display())
    );
    // A directory isn't an image.
    assert!(local_image(Some(&images), &disk("scenarios")).is_err());
    let unset = local_image(None, &disk("scenarios/README.md")).unwrap_err();
    assert!(unset.contains("set HV_IMAGES_DIR"), "{unset}");
}
