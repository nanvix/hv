// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The replay over records of made-up platforms, written as hvloader writes them.

use hv_abi::boot::{
    BOOT_INFO_MAGIC, BOOT_INFO_VERSION, BootInfo, Console, EntryState, FirmwareTables, Framebuffer,
    HvMemory, LogLevel, MemoryMap, PERSISTENT_LOG_PAGES, PhysRange, RootPayloads, UnsafeSettings,
};
use hv_bm_format::bootinfo::{self, Cpuid, Record, Tag, Writer};
use hv_bm_replay::{Replay, Verdict, replay};

/// Where the platform's BootInfo lies.
const BOOT_INFO: u64 = 0x160_0000;

/// The checks, in hv's order.
const CHECKS: [&str; 6] = [
    "bootinfo",
    "dmar-present",
    "dmar-table",
    "dmar-units",
    "dmar-unit-count",
    "dmar-unit-window",
];

/// What hvloader records of a platform: a native boot records no BootInfo and no command line.
struct Platform {
    native: bool,
    boot: BootInfo,
    map: Vec<u8>,
    cmdline: Option<Vec<u8>>,
    dmar: Option<Vec<u8>>,
    cpuid: Vec<Cpuid>,
}

/// A platform that hv-boot's validation accepts (its tests' platform, without a framebuffer): low
/// RAM, loader data from 1 MiB to 32 MiB with hv and the root's payloads, more RAM up to 128 MiB,
/// and an ACPI table above it. Its physical addresses are 39 bits wide, and its DMAR has a unit
/// that catches every device, and an RMRR of 1 MiB in RAM at 64 MiB.
fn platform() -> Platform {
    let descriptor = |(kind, start, pages): (u32, u64, u64)| {
        let mut bytes = vec![0; 48];
        bytes[0..4].copy_from_slice(&kind.to_le_bytes());
        bytes[8..16].copy_from_slice(&start.to_le_bytes());
        bytes[24..32].copy_from_slice(&pages.to_le_bytes());
        bytes
    };
    let map: Vec<u8> = [
        (7, 0, 0x9f),
        (0, 0x9_f000, 0x61),
        (2, 0x10_0000, 0x1f00),
        (7, 0x200_0000, 0x6000),
        (9, 0x800_0000, 0x10),
    ]
    .into_iter()
    .flat_map(descriptor)
    .collect();
    let range = |base, size| PhysRange { base, size };
    let boot = BootInfo {
        magic: BOOT_INFO_MAGIC,
        version: BOOT_INFO_VERSION,
        size: size_of::<BootInfo>() as u32,
        console: Console {
            serial_port: 0x3f8,
            panic_seconds: 30,
            log_level: LogLevel::INFO,
        },
        memory_map: MemoryMap {
            base: 0x150_0000,
            size: map.len() as u64,
            descriptor_size: 48,
            descriptor_version: 1,
        },
        firmware: FirmwareTables::default(),
        framebuffer: Framebuffer::default(),
        hv: HvMemory {
            image: range(0x20_0000, 0x40_0000),
            pool: range(0x100_0000, 0x40_0000),
            ap_trampoline: range(0x9_e000, 0x1000),
            partitions: 256,
            persistent_log: range(0x170_0000, PERSISTENT_LOG_PAGES * 0x1000),
            ..HvMemory::default()
        },
        entry: EntryState {
            page_tables: range(0x60_0000, 0x4000),
            identity_end: 0x1_0000_0000,
            image_virt: 0xffff_ffff_8000_0000,
            stack: range(0x70_0000, 0x1_0000),
        },
        root: RootPayloads {
            kernel: range(0x80_0000, 0x1_2345),
            initrd: range(0xa0_0000, 0x20_0000),
            cmdline: range(0xf0_0000, 9),
        },
        unsafe_settings: UnsafeSettings::default(),
    };
    Platform {
        native: false,
        boot,
        map,
        cmdline: Some(b"console=1\0".to_vec()),
        dmar: Some(dmar(&[drhd(1, 0xfed9_0000), rmrr(0x400_0000, 0x40f_ffff)])),
        cpuid: vec![leaf(0x8000_0008, 0, [0x3027, 0, 0, 0])],
    }
}

fn leaf(leaf: u32, subleaf: u32, [eax, ebx, ecx, edx]: [u32; 4]) -> Cpuid {
    Cpuid {
        leaf,
        subleaf,
        eax,
        ebx,
        ecx,
        edx,
    }
}

/// A DMAR with a host address width of 39 bits and the remapping `structures`.
fn dmar(structures: &[Vec<u8>]) -> Vec<u8> {
    let body = structures.concat();
    let mut table = b"DMAR".to_vec();
    table.extend_from_slice(&(48 + body.len() as u32).to_le_bytes());
    table.extend_from_slice(&[1, 0]);
    table.extend_from_slice(b"HVTESTHVTABLE ");
    table.extend_from_slice(&[0; 12]);
    // The host address width less one, the flags, and the reserved bytes.
    table.extend_from_slice(&[38, 0]);
    table.extend_from_slice(&[0; 10]);
    table.extend_from_slice(&body);
    table[9] = (table.iter())
        .fold(0u8, |sum, byte| sum.wrapping_add(*byte))
        .wrapping_neg();
    table
}

fn drhd(flags: u8, base: u64) -> Vec<u8> {
    [&[0, 0, 16, 0, flags, 0, 0, 0][..], &base.to_le_bytes()].concat()
}

fn rmrr(base: u64, last: u64) -> Vec<u8> {
    let fields = [base.to_le_bytes(), last.to_le_bytes()].concat();
    [&[1, 0, 24, 0, 0, 0, 0, 0][..], &fields].concat()
}

/// Replays the record that hvloader writes of `platform`.
fn replayed(platform: &Platform) -> Replay {
    let mut buffer = vec![0; 0x2000];
    let mut writer = Writer::new(&mut buffer).unwrap();
    if !platform.native {
        writer.boot_info(BOOT_INFO, &platform.boot).unwrap();
    }
    // A platform without a memory map records none.
    if !platform.map.is_empty() {
        let map = bootinfo::MemoryMap {
            descriptor_size: 48,
            descriptor_version: 1,
            descriptors: &platform.map,
        };
        writer.memory_map(&map).unwrap();
    }
    if let Some(dmar) = &platform.dmar {
        writer.section(Tag::DMAR, |p| p.put(dmar)).unwrap();
    }
    let cpuid = &platform.cpuid;
    writer
        .section(Tag::CPUID, |p| cpuid.iter().try_for_each(|e| p.entry(e)))
        .unwrap();
    if let (Some(cmdline), false) = (&platform.cmdline, platform.native) {
        writer.section(Tag::CMDLINE, |p| p.put(cmdline)).unwrap();
    }
    replay(&Record::parse(writer.finish()).unwrap())
}

/// Each check's name and verdict.
fn verdicts(replay: &Replay) -> Vec<(&'static str, Verdict)> {
    (replay.checks.iter())
        .map(|check| (check.id, check.verdict))
        .collect()
}

#[test]
fn replays_a_platform_that_hv_boots_on() {
    let replay = replayed(&platform());
    let passed: Vec<_> = CHECKS.iter().map(|&id| (id, Verdict::Pass)).collect();
    assert_eq!(verdicts(&replay), passed);
    let units = replay.checks.iter().find(|check| check.id == "dmar-units");
    assert_eq!(
        units.unwrap().detail.as_deref(),
        Some(
            "VT-d unit at 0xfed90000, 0x1000 bytes, segment 0, flags 0x1; DMAR reserves \
             0x4000000..=0x40fffff"
        )
    );
}

/// A change to a platform.
type Change = fn(&mut Platform);

#[test]
fn stops_at_the_refusal_that_hv_logs() {
    let cases: [(Change, &str, &str); 7] = [
        (
            |p| p.boot.entry.stack.base = 0x9_f000,
            "bootinfo",
            "BootInfo is invalid: NotRam(Stack)",
        ),
        (
            // hv checks BootInfo's size field first, so the record's lack of CPUID doesn't matter.
            |p| {
                p.boot.size = 0;
                p.cpuid.clear();
            },
            "bootinfo",
            "BootInfo is invalid: Header",
        ),
        (
            // hv reads no memory map at address 0, and checks the map before the command line.
            |p| {
                p.boot.memory_map.base = 0;
                p.cmdline = None;
            },
            "bootinfo",
            "BootInfo is invalid: Map(Format)",
        ),
        (
            // hv reads no byte of an empty memory map, so the record needs none.
            |p| {
                p.boot.memory_map.size = 0;
                p.map.clear();
            },
            "bootinfo",
            "BootInfo is invalid: NotRam(Image)",
        ),
        (
            |p| p.dmar = None,
            "dmar-present",
            "hv refuses to start: the firmware lists no DMAR",
        ),
        (
            |p| p.dmar = Some(dmar(&[drhd(0, 0xfed9_0000)])),
            "dmar-units",
            "hv refuses to start: the DMAR's units: NoCatchAll",
        ),
        (
            |p| p.dmar = Some(dmar(&[drhd(1, 0x1_0000_0000)])),
            "dmar-unit-window",
            "hv refuses to start: the VT-d unit at 0x100000000 lies beyond the entry identity map",
        ),
    ];
    for (change, id, line) in cases {
        let mut platform = platform();
        change(&mut platform);
        let replay = replayed(&platform);
        let refused = replay.checks.last().unwrap();
        let found = (refused.id, refused.verdict, refused.message.as_deref());
        assert_eq!(found, (id, Verdict::Refuse, Some(line)));
    }
}

#[test]
fn decides_what_a_record_shows() {
    let mut older = platform();
    older.boot.version = BOOT_INFO_VERSION - 1;
    let stopped = replayed(&older);
    assert_eq!(verdicts(&stopped), [("bootinfo", Verdict::Refuse)]);
    assert_eq!(stopped.checks[0].message, None);
    // A BootInfo of another size, as from another hvloader: hv reads its magic and version first,
    // and stops unless they're its own.
    let cases = [
        (BOOT_INFO_VERSION + 1, Verdict::Refuse),
        (BOOT_INFO_VERSION, Verdict::Unknown),
    ];
    for (version, verdict) in cases {
        let head = [BOOT_INFO.to_le_bytes(), BOOT_INFO_MAGIC.to_le_bytes()].concat();
        let mut info = [head, version.to_le_bytes().to_vec()].concat();
        info.resize(8 + 320, 0);
        let mut buffer = vec![0; 0x400];
        let mut writer = Writer::new(&mut buffer).unwrap();
        writer.section(Tag::BOOT_INFO, |p| p.put(&info)).unwrap();
        let checks = replay(&Record::parse(writer.finish()).unwrap()).checks;
        assert_eq!((checks[0].id, checks[0].verdict), ("bootinfo", verdict));
    }
    // A native boot's record, and one without the command line, decide only the DMAR's checks.
    let mut native = platform();
    native.native = true;
    let mut no_cmdline = platform();
    no_cmdline.cmdline = None;
    for platform in [native, no_cmdline] {
        let decided = CHECKS.iter().map(|&id| match id {
            "bootinfo" => (id, Verdict::Unknown),
            _ => (id, Verdict::Pass),
        });
        assert_eq!(verdicts(&replayed(&platform)), decided.collect::<Vec<_>>());
    }
    // A native boot's record can't place the entry identity map's end, which lies between 4 GiB
    // and the end of the lower half.
    for (base, verdict) in [
        (0x1_0000_0000, Verdict::Unknown),
        (1 << 47, Verdict::Refuse),
    ] {
        let mut high = platform();
        high.native = true;
        high.dmar = Some(dmar(&[drhd(1, base)]));
        let window = replayed(&high).checks.pop().unwrap();
        assert_eq!((window.id, window.verdict), ("dmar-unit-window", verdict));
    }
}
