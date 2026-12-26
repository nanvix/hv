// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The replay over records of made-up platforms, written as hvloader writes them.

use hv_abi::boot::{
    BOOT_INFO_MAGIC, BOOT_INFO_VERSION, BootInfo, Console, EntryState, FirmwareTables, Framebuffer,
    HvMemory, LogLevel, MemoryMap, PERSISTENT_LOG_PAGES, PhysRange, RootPayloads, Settings,
    UnsafeSettings,
};
use hv_bm_format::bootinfo::{self, Cpuid, Reading, Record, Tag, VtdQueue, VtdUnit, Writer};
use hv_bm_replay::{Census, Replay, Verdict, replay};
use hv_mm::frames::PoolSize;
use hv_vp::mitigation::{
    AMD_AUTO_IBRS, AMD_IBPB, AMD_IBRS, AMD_LFENCE_SERIALIZING, AMD_STIBP, ARCH_CAPABILITIES,
    IBRS_ALL, IBRS_IBPB, L1D_FLUSH, MD_CLEAR, MDS_NO, MMIO_NO, RDCL_NO, SPEC_CTRL_MSR, TAA_NO,
};

/// Where the platform's BootInfo lies.
const BOOT_INFO: u64 = 0x160_0000;

/// The checks, in hv's order.
const CHECKS: [&str; 20] = [
    "bootinfo",
    "locks-host-bridge",
    "locks-closed",
    "locks-smrr-tseg",
    "dmar-present",
    "dmar-table",
    "dmar-units",
    "dmar-unit-count",
    "dmar-unit-window",
    "dmar-own-units",
    "frame-table",
    "vtd-pool-reach",
    "vtd-clflush",
    "vtd-units",
    "vtd-domain-pool",
    "vtd-takeover",
    "root-mtrrs",
    "root-maxphyaddr",
    "root-ept",
    "mitigations",
];

/// What hvloader records of a platform: a native boot records no BootInfo and no command line.
struct Platform {
    native: bool,
    boot: BootInfo,
    map: Vec<u8>,
    cmdline: Option<Vec<u8>>,
    dmar: Option<Vec<u8>>,
    cpuid: Vec<Cpuid>,
    vmx: Vec<Reading>,
    locks: Vec<Reading>,
    bases: Vec<Reading>,
    mtrrs: Vec<Reading>,
    vtd: Vec<VtdUnit>,
    queues: Vec<VtdQueue>,
}

/// A platform without VMX that hv-boot's validation accepts (its tests' platform, without a
/// framebuffer): low RAM, loader data from 1 MiB to 32 MiB with hv and the root's payloads, more
/// RAM up to 128 MiB, and an ACPI table above it. Its physical addresses are 39 bits wide, and its
/// DMAR has a unit that catches every device, QEMU's, and an RMRR of 1 MiB in RAM at 64 MiB. Its
/// host bridge is one whose locks hv knows, with every lock closed, and SMRR covers its TSEG, 8 MiB
/// at 0x7b800000. The unit is that host bridge's default one, and the processor has neither graphics
/// nor an imaging unit. It has the fixes against speculation that it needs, as far as it says.
fn platform() -> Platform {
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
        settings: Settings::default(),
    };
    Platform {
        native: false,
        boot,
        map,
        cmdline: Some(b"console=1\0".to_vec()),
        dmar: Some(dmar(&[drhd(1, 0xfed9_0000), rmrr(0x400_0000, 0x40f_ffff)])),
        cpuid: vec![
            leaf(0, 0, [0x16, 0, 0, 0]),
            leaf(1, 0, [0, 0, 0, (1 << 19) | (1 << 12)]),
            leaf(
                7,
                0,
                [
                    0,
                    0,
                    0,
                    MD_CLEAR | IBRS_IBPB | L1D_FLUSH | ARCH_CAPABILITIES,
                ],
            ),
            leaf(0x8000_0000, 0, [0x8000_0008, 0, 0, 0]),
            leaf(0x8000_0001, 0, [0; 4]),
            leaf(0x8000_0008, 0, [0x3027, 0, 0, 0]),
        ],
        vmx: vec![Reading {
            space: Reading::MSR,
            index: 0x10a,
            value: RDCL_NO | IBRS_ALL | MDS_NO | TAA_NO | MMIO_NO,
        }],
        locks: locks(),
        bases: vec![
            base(Reading::MCHBAR, 0x5410, 0xfed9_0001),
            base(Reading::MCHBAR, 0x5400, 0),
            base(Reading::CONFIG, GRAPHICS, 0xffff_ffff),
            base(Reading::CONFIG, IMAGING, 0xffff_ffff),
        ],
        mtrrs: vec![Reading {
            space: Reading::MSR,
            index: 0xfe,
            value: 0xd0a,
        }],
        vtd: vec![unit(0xfed9_0000)],
        queues: Vec::new(),
    }
}

/// The indices of the IDs of the graphics, 00:02.0, and of the imaging unit, 00:05.0.
const GRAPHICS: u32 = Reading::config(0x10, 0);
const IMAGING: u32 = Reading::config(0x28, 0);

/// The reading of a register that places a VT-d unit, at `index` in `space`.
fn base(space: u32, index: u32, value: u64) -> Reading {
    Reading {
        space,
        index,
        value,
    }
}

/// Gives `platform` graphics, whose VT-d unit's registers are at `at`.
fn graphics(platform: &mut Platform, at: u64) {
    platform.bases[1].value = at | 1;
    platform.bases[2].value = 0x4680_8086;
}

/// The registers of QEMU's VT-d unit (hv-iommu's fixtures) at `base`, with translation and queued
/// invalidation off.
fn unit(base: u64) -> VtdUnit {
    VtdUnit {
        base,
        cap: 0x80d2_008c_222f_0606,
        ecap: 0xf42,
        ver: 0x10,
        ..VtdUnit::default()
    }
}

/// The readings of the platform's locks: the host bridge's IDs (8086:4610) and the doublewords that
/// hv reads, each lock bit set, with TSEG from TSEGMB's base to BGSM's; then IA32_MTRRCAP, which
/// reports SMRR, MSR_BIOS_DONE, and SMRR over TSEG.
fn locks() -> Vec<Reading> {
    let config = [
        (0x00, 0x4610_8086),
        (0x48, 0xfedc_0001),
        (0x4c, 0),
        (0x50, 1),
        (0x58, 1 << 2),
        (0x5c, 1),
        (0x80, 1),
        (0xa0, 1),
        (0xa8, 1),
        (0xb0, 1),
        (0xb4, 0x7c00_0001),
        (0xb8, 0x7b80_0001),
        (0xbc, 1),
    ];
    let msrs = [
        (0xfe, 0xd0a),
        (0x151, 3),
        (0x1f2, 0x7b80_0006),
        (0x1f3, 0xff80_0800),
    ];
    let reading = |space| {
        move |(index, value)| Reading {
            space,
            index,
            value,
        }
    };
    let config = config.into_iter().map(reading(Reading::HOST_BRIDGE));
    config
        .chain(msrs.into_iter().map(reading(Reading::MSR)))
        .collect()
}

/// Sets `platform`'s reading of the register at `index` in `space`.
fn set(platform: &mut Platform, space: u32, index: u32, value: u64) {
    let mut readings = platform.locks.iter_mut();
    let found = readings.find(|reading| (reading.space, reading.index) == (space, index));
    found.unwrap().value = value;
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

/// Sets the host address width field of `platform`'s DMAR to `field`, keeping its checksum.
fn set_haw(platform: &mut Platform, field: u8) {
    let table = platform.dmar.as_mut().unwrap();
    table[9] = table[9].wrapping_add(table[36]).wrapping_sub(field);
    table[36] = field;
}

fn rmrr(base: u64, last: u64) -> Vec<u8> {
    let fields = [base.to_le_bytes(), last.to_le_bytes()].concat();
    [&[1, 0, 24, 0, 0, 0, 0, 0][..], &fields].concat()
}

/// The descriptor of `pages` pages of UEFI memory type `kind` at `start`.
fn descriptor((kind, start, pages): (u32, u64, u64)) -> Vec<u8> {
    let mut bytes = vec![0; 48];
    bytes[0..4].copy_from_slice(&kind.to_le_bytes());
    bytes[8..16].copy_from_slice(&start.to_le_bytes());
    bytes[24..32].copy_from_slice(&pages.to_le_bytes());
    bytes
}

/// Replays the record that hvloader writes of `platform`.
fn replayed(platform: &Platform) -> Replay {
    let mut buffer = vec![0; 0x8000];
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
    let vmx = &platform.vmx;
    writer
        .section(Tag::VMX, |p| vmx.iter().try_for_each(|e| p.entry(e)))
        .unwrap();
    let locks = &platform.locks;
    writer
        .section(Tag::LOCKS, |p| locks.iter().try_for_each(|e| p.entry(e)))
        .unwrap();
    let bases = &platform.bases;
    writer
        .section(Tag::VTD_BASES, |p| {
            bases.iter().try_for_each(|e| p.entry(e))
        })
        .unwrap();
    let mtrrs = &platform.mtrrs;
    writer
        .section(Tag::MTRRS, |p| mtrrs.iter().try_for_each(|e| p.entry(e)))
        .unwrap();
    let vtd = &platform.vtd;
    writer
        .section(Tag::VTD, |p| vtd.iter().try_for_each(|e| p.entry(e)))
        .unwrap();
    let queues = &platform.queues;
    writer
        .section(Tag::VTD_QUEUES, |p| {
            queues.iter().try_for_each(|e| p.entry(e))
        })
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

/// The census of `platform()` in a table of `frames` frames: hv's ranges, 0x828 frames of RAM, and
/// the unit's registers are hv's; the RMRR, 0x100 frames of RAM, is reserved; and the root has the
/// rest of the 0x7f9f frames of RAM. The table has codes for the first 4 GiB, where the identity
/// domain ends, and the deposit pool holds a 64th of the root's frames, 0x1d9, with a free list of
/// 8 bytes each and up to 7 of padding.
fn census(frames: u64) -> Option<Census> {
    let (hv, root) = (0x829, 0x7f9f - 0x828 - 0x100);
    Some(Census {
        frames,
        span: 0x10_0000,
        hv,
        root,
        reserved: frames - hv - root,
        bound: 0x10_0000,
        pool: PoolSize {
            capacity: 0x1d9,
            bytes: 0xecf,
        },
    })
}

/// The detail of `replay`'s check `id`.
fn detail<'a>(replay: &'a Replay, id: &str) -> Option<&'a str> {
    let check = replay.checks.iter().find(|check| check.id == id)?;
    check.detail.as_deref()
}

#[test]
fn replays_a_platform_that_hv_boots_on_into_its_census() {
    let replay = replayed(&platform());
    let decided = CHECKS.iter().map(|&id| match id {
        // The record shows neither what hv's heap takes of the boot pool before VT-d, nor the
        // other CPUs.
        "vtd-domain-pool" | "mitigations" => (id, Verdict::Unknown),
        _ => (id, Verdict::Pass),
    });
    assert_eq!(verdicts(&replay), decided.collect::<Vec<_>>());
    assert_eq!(
        detail(&replay, "dmar-units"),
        Some(
            "VT-d unit at 0xfed90000, 0x1000 bytes, segment 0, flags 0x1; DMAR reserves \
             0x4000000..=0x40fffff"
        )
    );
    assert_eq!(replay.census, census(1 << 27));
    assert_eq!(
        detail(&replay, "frame-table"),
        Some("root EPT: none, VMX lacks Vmx; frame table: 0x8000000 frames, 0x829 of them hv's")
    );
    // hv.toml's deposit limit, 1 MiB here, sizes the deposit pool.
    let mut limited = platform();
    limited.boot.hv.deposit_limit = 0x10_0000;
    let pool = replayed(&limited).census.map(|census| census.pool.capacity);
    assert_eq!(pool, Some(0x100));
}

#[test]
fn caps_the_frame_table_at_the_root_epts_width() {
    let mut platform = platform();
    nested(&mut platform);
    let replay = replayed(&platform);
    assert_eq!(replay.census, census(1 << 36));
    let table = detail(&replay, "frame-table").unwrap();
    assert!(table.starts_with("root EPT: 48-bit addresses;"), "{table}");
    // With multi-key memory encryption on (CPUID.(EAX=07H,ECX=0):ECX[13], IA32_TME_ACTIVATE), 6 of
    // the 52 bits choose the key, so the table ends where the addresses of key ID 0 do.
    platform.cpuid[2].ecx |= 1 << 13;
    platform.vmx.push(Reading {
        space: Reading::MSR,
        index: 0x982,
        value: 6 << 32 | 0b11,
    });
    let replay = replayed(&platform);
    assert_eq!(replay.census, census(1 << 34));
    let table = detail(&replay, "frame-table").unwrap();
    assert!(table.starts_with("root EPT: 46-bit addresses;"), "{table}");
    // Without a reading of IA32_VMX_BASIC, which the processor enumerates, the width is unknown.
    platform.vmx.retain(|recorded| recorded.index != 0x480);
    let replay = replayed(&platform);
    let table = replay.checks.iter().find(|check| check.id == "frame-table");
    assert_eq!(table.map(|check| check.verdict), Some(Verdict::Unknown));
    assert_eq!(replay.census, None);
}

#[test]
fn leaves_out_what_holds_no_memory_past_the_frame_table() {
    // The root's EPT ends at 48 address bits, and so does the frame table, on a processor with 52.
    let listed = |kind| {
        let mut platform = platform();
        nested(&mut platform);
        platform.map.extend(descriptor((kind, 1 << 48, 0x100)));
        platform.boot.memory_map.size = platform.map.len() as u64;
        let replay = replayed(&platform);
        let table = replay.checks.iter().find(|check| check.id == "frame-table");
        (table.map(|check| check.verdict), replay.census)
    };
    // MMIO, as some firmware lists a PCI host bridge's.
    assert_eq!(listed(11), (Some(Verdict::Pass), census(1 << 36)));
    // Persistent memory. RAM there wouldn't get this far: the entry identity map can't reach it.
    assert_eq!(listed(14), (Some(Verdict::Refuse), None));
}

#[test]
fn reads_the_root_mtrrs_from_the_record() {
    // A native boot's record of a processor with VMX and MTRRs: the root's checks read only the
    // processor's records.
    let root_mtrrs = |change: Change| {
        let mut platform = platform();
        nested(&mut platform);
        platform.native = true;
        platform.cpuid[1].edx |= 1 << 12;
        change(&mut platform);
        let replay = replayed(&platform);
        let check = replay.checks.iter().find(|check| check.id == "root-mtrrs");
        check.map(|check| check.verdict)
    };
    // 16 variable ranges, as many as the root has.
    assert_eq!(
        root_mtrrs(|p| p.mtrrs[0].value = 0xd10),
        Some(Verdict::Pass)
    );
    assert_eq!(root_mtrrs(|p| p.mtrrs.clear()), Some(Verdict::Unknown));
}

/// Gives `platform` a processor with nested VMX under QEMU/WHPX, as hv-vmx's fixtures have it,
/// with 52-bit physical addresses.
fn nested(platform: &mut Platform) {
    platform.cpuid = vec![
        leaf(0, 0, [0x16, 0, 0, 0]),
        leaf(1, 0, [0, 0, 0xf7fa_3223, 1 << 19]),
        leaf(7, 0, [1, 0x219c_27ab, 0, 0xac10_4410]),
        leaf(7, 1, [0x810, 0, 0, 0]),
        leaf(0x8000_0000, 0, [0x8000_0008, 0, 0, 0]),
        leaf(0x8000_0001, 0, [0, 0, 0, 0x2c10_0800]),
        leaf(0x8000_0008, 0, [0x3034, 0, 0, 0]),
    ];
    let msrs = [
        (0x480, 0x01d8_1000_0000_0001),
        (0x481, 0x0000_003f_0000_0016),
        (0x482, 0xf7f9_fffe_2401_e5f2),
        (0x483, 0x103f_ffff_0003_6fff),
        (0x484, 0x0010_f3ff_0000_11ff),
        (0x485, 0x60),
        (0x486, 0x8000_0021),
        (0x487, 0xffff_ffff),
        (0x488, 0x2000),
        (0x489, 0x00b7_2fff),
        (0x48b, 0x0650_18ae_0000_0000),
        (0x48c, 0x0000_0f01_06f3_4041),
        (0x48d, 0x0000_003f_0000_0016),
        (0x48e, 0xf7f9_fffe_2400_65f2),
        (0x48f, 0x103f_ffff_0003_6ffb),
        (0x490, 0x0010_f3ff_0000_11fb),
        (0x10a, 1 << 6),
    ];
    let reading = |(index, value)| Reading {
        space: Reading::MSR,
        index,
        value,
    };
    platform.vmx = msrs.into_iter().map(reading).collect();
}

/// A change to a platform.
type Change = fn(&mut Platform);

#[test]
fn stops_at_the_refusal_that_hv_logs() {
    let cases: [(Change, &str, &str); 23] = [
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
            |p| set(p, Reading::HOST_BRIDGE, 0, 0x1234_8086),
            "locks-host-bridge",
            "hv refuses to start: hv doesn't know the lock bits of host bridge 8086:1234",
        ),
        (
            |p| set(p, Reading::HOST_BRIDGE, 0x50, 0),
            "locks-closed",
            "hv refuses to start: firmware left GGC.GGCLCK open on host bridge 8086:4610: \
             configuration offset 0x50 reads 0x0",
        ),
        (
            // The table's first lock is open, so a later reading that the record lacks can't
            // change hv's refusal.
            |p| {
                set(p, Reading::MSR, 0x151, 0);
                p.locks
                    .retain(|r| (r.space, r.index) != (Reading::MSR, 0xfe));
            },
            "locks-closed",
            "hv refuses to start: firmware left MSR_BIOS_DONE's IA_UNTRUSTED on every thread open \
             on host bridge 8086:4610: MSR 0x151 reads 0x0",
        ),
        (
            // Without SMRR, which IA32_MTRRCAP reports, hv's RDMSR of SMRR's MSRs faults.
            |p| set(p, Reading::MSR, 0xfe, 0x50a),
            "locks-closed",
            "hv refuses to start: firmware left IA32_SMRR_PHYSMASK's valid range open on host \
             bridge 8086:4610: MSR 0x1f3 faults on RDMSR",
        ),
        (
            |p| set(p, Reading::MSR, 0x1f2, 0x7a00_0006),
            "locks-smrr-tseg",
            "hv refuses to start: SMRR doesn't cover TSEG, 0x7b800000 to 0x7c000000: \
             IA32_SMRR_PHYSBASE reads 0x7a000006, IA32_SMRR_PHYSMASK reads 0xff800800",
        ),
        (
            |p| p.dmar = None,
            "dmar-present",
            "hv refuses to start: the firmware lists no DMAR",
        ),
        (
            |p| p.dmar.as_mut().unwrap()[9] ^= 1,
            "dmar-table",
            "hv refuses to start: the DMAR: Checksum",
        ),
        (
            |p| p.dmar = Some(dmar(&[drhd(0, 0xfed9_0000)])),
            "dmar-units",
            "hv refuses to start: the DMAR's units: NoCatchAll",
        ),
        (
            // One unit more than the 1024 whose status words fit in hv's frame.
            |p| {
                let units = (0..=1024).map(|i| drhd(u8::from(i == 0), 0x8000_0000 + i * 0x1000));
                p.dmar = Some(dmar(&units.collect::<Vec<_>>()));
            },
            "dmar-unit-count",
            "hv refuses to start: more than 1024 VT-d units",
        ),
        (
            |p| p.dmar = Some(dmar(&[drhd(1, 0x1_0000_0000)])),
            "dmar-unit-window",
            "hv refuses to start: the VT-d unit at 0x100000000 lies beyond the entry identity map",
        ),
        (
            |p| graphics(p, 0xfed9_1000),
            "dmar-own-units",
            "hv refuses to start: nothing translates the DMA of the graphics (00:02.0): the DMAR \
             leaves out GFXVTBAR's VT-d unit, at 0xfed91000",
        ),
        (
            |p| {
                p.dmar = Some(dmar(&[
                    drhd(1, 0xfed9_0000),
                    rmrr(0xfed9_0000, 0xfed9_0fff),
                ]))
            },
            "frame-table",
            "hv refuses to start: the DMAR's RMRR 0xfed90000..=0xfed90fff shares a frame with the \
             registers of the remapping unit at 0xfed90000",
        ),
        (
            // The units reach 16 MiB, short of the boot pool's end at 20 MiB.
            |p| set_haw(p, 23),
            "vtd-pool-reach",
            "hv refuses to start: the boot pool lies beyond VT-d's reach",
        ),
        (
            |p| p.cpuid[1].edx &= !(1 << 19),
            "vtd-clflush",
            "hv refuses to start: the processor has no CLFLUSH for VT-d's tables",
        ),
        (
            // A guest address width of 31 bits, short of the identity domain's 4 GiB.
            |p| p.vtd[0].cap = (p.vtd[0].cap & !(0x3f << 16)) | (30 << 16),
            "vtd-units",
            "hv refuses to start: VT-d: GuestWidth",
        ),
        (
            // hv takes the last unit over first, and names it by its place in the DMAR.
            |p| {
                p.dmar = Some(dmar(&[drhd(1, 0xfed9_0000), drhd(0, 0xfed9_1000)]));
                p.vtd[0].ecap &= !2;
                p.vtd.push(unit(0xfed9_1000));
                p.vtd[1].cap |= 1 << 4;
            },
            "vtd-takeover",
            "hv refuses to start: VT-d: Unit(1, Unsupported(WriteBufferFlush))",
        ),
        (
            |p| {
                nested(p);
                p.cpuid[1].edx |= 1 << 12;
                p.mtrrs[0].value = 0xd11;
            },
            "root-mtrrs",
            "hv refuses to start: 17 variable MTRRs, more than the root's 16",
        ),
        (
            |p| {
                nested(p);
                p.cpuid[6].eax = 0x301f;
            },
            "root-maxphyaddr",
            "hv refuses to start: MAXPHYADDR is 31 bits",
        ),
        (
            // With IA32_SPEC_CTRL and without IBRS, hv's line is the same whatever the other CPUs
            // have.
            |p| p.vmx[0].value &= !IBRS_ALL,
            "mitigations",
            "hv refuses to start: CPU 0 lacks IBRS or Automatic IBRS, against branch target \
             injection; hv loads no microcode, so only newer firmware, a newer CPU, or the \
             hypervisor below hv, if any, may provide them",
        ),
    ];
    for (change, id, line) in cases {
        let mut platform = platform();
        change(&mut platform);
        let replay = replayed(&platform);
        let refused = replay.checks.last().unwrap();
        let found = (refused.id, refused.verdict, refused.message.as_deref());
        assert_eq!(found, (id, Verdict::Refuse, Some(line)));
        // hv builds its frame table before VT-d's checks, the root's, and the mitigations'.
        let late = ["vtd-", "root-", "mitigations"]
            .iter()
            .any(|late| id.starts_with(late));
        assert_eq!(replay.census.is_some(), late);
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
    // A native boot's record, and one without the command line, decide neither the frame table
    // nor the VT-d checks that need BootInfo's boot pool or the table.
    let mut native = platform();
    native.native = true;
    let mut no_cmdline = platform();
    no_cmdline.cmdline = None;
    for platform in [native, no_cmdline] {
        let decided = CHECKS.iter().map(|&id| match id {
            "bootinfo" | "frame-table" | "vtd-pool-reach" | "vtd-units" | "vtd-domain-pool"
            | "mitigations" => (id, Verdict::Unknown),
            _ => (id, Verdict::Pass),
        });
        assert_eq!(verdicts(&replayed(&platform)), decided.collect::<Vec<_>>());
    }
    // hvloader doesn't sample MSR_BIOS_DONE under a hypervisor, though hv reads it.
    let mut unsampled = platform();
    unsampled
        .locks
        .retain(|r| (r.space, r.index) != (Reading::MSR, 0x151));
    let closed = (replayed(&unsampled).checks.into_iter()).find(|check| check.id == "locks-closed");
    let why = "the record has no reading of MSR 0x151, which hv reads: hvloader doesn't sample it \
               under a hypervisor, or where SMRR is elsewhere";
    let closed = closed.map(|check| (check.verdict, check.detail));
    assert_eq!(closed, Some((Verdict::Unknown, Some(why.into()))));
    // Under hv.toml's unsafe_unlocked_platform, hv only warns about an open lock, and runs on.
    let mut unlocked = platform();
    unlocked.boot.unsafe_settings.flags = UnsafeSettings::UNLOCKED_PLATFORM;
    set(&mut unlocked, Reading::HOST_BRIDGE, 0x50, 0);
    let warned = replayed(&unlocked);
    let closed = warned
        .checks
        .iter()
        .find(|check| check.id == "locks-closed");
    let closed = closed.map(|check| (check.verdict, check.stops, check.message.as_deref()));
    assert_eq!(closed, Some((Verdict::Refuse, false, None)));
    assert_eq!(warned.checks.len(), CHECKS.len());
    // A native boot's record can't place the entry identity map's end, which lies between 4 GiB
    // and the end of the lower half.
    for (base, verdict) in [
        (0x1_0000_0000, Verdict::Unknown),
        (1 << 47, Verdict::Refuse),
    ] {
        let mut high = platform();
        high.native = true;
        high.dmar = Some(dmar(&[drhd(1, base)]));
        let replay = replayed(&high);
        let window = (replay.checks.iter()).find(|check| check.id == "dmar-unit-window");
        assert_eq!(window.map(|check| check.verdict), Some(verdict));
    }
    // Units on both sides: hv refuses one with any valid map, but the record can't say which.
    let mut both = platform();
    both.native = true;
    both.dmar = Some(dmar(&[drhd(1, 0x1_0000_0000), drhd(0, 1 << 47)]));
    let replay = replayed(&both);
    let window = (replay.checks.iter()).find(|check| check.id == "dmar-unit-window");
    let window = window.map(|check| (check.verdict, check.message.as_deref()));
    assert_eq!(window, Some((Verdict::Refuse, None)));
}

/// The verdict on the processor's own VT-d units in `platform`'s record, whether hv stops if it
/// refuses them, and the detail.
fn own_units(platform: &Platform) -> (Verdict, bool, Option<String>) {
    let checks = replayed(platform).checks;
    let check = checks
        .into_iter()
        .find(|check| check.id == "dmar-own-units");
    check.map(|c| (c.verdict, c.stops, c.detail)).unwrap()
}

#[test]
fn compares_the_dmar_with_the_registers_that_the_record_shows() {
    let mut listed = platform();
    listed.dmar = Some(dmar(&[drhd(0, 0xfed9_1000), drhd(1, 0xfed9_0000)]));
    graphics(&mut listed, 0xfed9_1000);
    let detail = "the DMAR lists the units of the processor's own devices";
    let pass = (Verdict::Pass, true, Some(detail.to_owned()));
    assert_eq!(own_units(&listed), pass);
    // A note has what hvloader read, on a refusal, too.
    let mut left_out = platform();
    graphics(&mut left_out, 0xfed9_1000);
    let note = "the registers that place the processor's own VT-d units: MCHBAR + 5410h reads \
                0xfed90001, MCHBAR + 5400h reads 0xfed91001, 00:02.0 + 0h reads 0x46808086, \
                00:05.0 + 0h reads 0xffffffff";
    for platform in [&listed, &left_out] {
        assert!(replayed(platform).notes.iter().any(|found| found == note));
    }
    // Where IPUVTDBAR says that the imaging unit's unit is off, hv takes the DMAR's word, if a scope
    // of its names 00:05.0.
    let mut word = platform();
    word.bases[3].value = 0x465d_8086;
    for offset in [0xf0, 0xf4] {
        (word.bases).push(base(Reading::CONFIG, IMAGING + offset, 0));
    }
    let mut unit = drhd(0, 0xfed9_2000);
    unit[2] = 24;
    unit.extend([1, 8, 0, 0, 0, 0, 5, 0]);
    let (unnamed, _, _) = own_units(&word);
    word.dmar = Some(dmar(&[unit, drhd(1, 0xfed9_0000)]));
    let detail = "IPUVTDBAR reads 0x0, so hv takes the DMAR's word on the imaging unit's VT-d unit";
    let named = (Verdict::Pass, true, Some(detail.to_owned()));
    assert_eq!((unnamed, own_units(&word)), (Verdict::Refuse, named));
    // hvloader's record lacks the section if it's an older one's.
    let mut older = platform();
    older.bases.clear();
    let why = "the record lacks MCHBAR + 5410h, which hv reads";
    let unknown = |why: &str| (Verdict::Unknown, true, Some(why.to_owned()));
    assert_eq!(own_units(&older), unknown(why));
    // A native boot's record can't say whether the entry identity map reaches a window above 4 GiB.
    let mut high = platform();
    high.native = true;
    set(&mut high, Reading::HOST_BRIDGE, 0x4c, 1);
    let why = "MCHBAR's window lies above 4 GiB, and the entry identity map's end is BootInfo's";
    assert_eq!(own_units(&high), unknown(why));
    // With the graphics' unit left out, hv refuses wherever that map ends, but its line varies.
    graphics(&mut high, 0xfed9_1000);
    let refused = replayed(&high).checks.pop().unwrap();
    let found = (refused.id, refused.verdict, refused.stops, refused.message);
    let stops = ("dmar-own-units", Verdict::Refuse, true, None);
    assert_eq!(found, stops);
    let detail = refused.detail.unwrap();
    let line = "hv logs: hv refuses to start: nothing translates the DMA of the graphics";
    assert!(detail.contains(line), "{detail}");
    // Under hv.toml's unsafe_vtd_without_catch_all, hv only warns.
    let mut allowed = platform();
    allowed.boot.unsafe_settings.flags = UnsafeSettings::VTD_WITHOUT_CATCH_ALL;
    graphics(&mut allowed, 0xfed9_1000);
    let warning = "VT-d: nothing translates the DMA of the graphics (00:02.0): the DMAR leaves out \
                   GFXVTBAR's VT-d unit, at 0xfed91000";
    let warned = (Verdict::Refuse, false, Some(warning.to_owned()));
    assert_eq!(own_units(&allowed), warned);
}

#[test]
fn decides_the_mitigations_that_the_record_shows() {
    let found = |platform: &Platform| {
        let mut replay = replayed(platform);
        let check = replay.checks.pop().unwrap();
        assert_eq!(check.id, "mitigations");
        (check.verdict, check.stops, check.message, check.detail)
    };
    // Under hv.toml's unsafe_missing_microcode, hv only warns of what the processor lacks, and a
    // note says why.
    let mut allowed = platform();
    allowed.boot.unsafe_settings.flags = UnsafeSettings::MISSING_MICROCODE;
    allowed.cpuid[2].edx &= !IBRS_IBPB;
    allowed.cpuid[5].ebx = AMD_IBPB | AMD_IBRS;
    allowed.vmx[0].value &= !IBRS_ALL;
    let ibrs = "the bootstrap processor lacks IBRS or Automatic IBRS, against branch target \
                injection";
    assert_eq!(
        found(&allowed),
        (Verdict::Refuse, false, None, Some(ibrs.into()))
    );
    let note = "hv.toml's unsafe_missing_microcode is set: hv only warns of missing fixes";
    assert!(replayed(&allowed).notes.iter().any(|found| found == note));
    // With IBRS, hv's line also names it if another CPU lacks it.
    let refuses = |platform: &Platform, lacks: &str| {
        let (verdict, stops, message, detail) = found(platform);
        assert_eq!((verdict, stops, message), (Verdict::Refuse, true, None));
        let detail = detail.unwrap();
        let more = ", and maybe more, by the other CPUs or what hv's own writes find";
        assert!(
            detail.starts_with(lacks) && detail.ends_with(more),
            "{detail}"
        );
    };
    let mut flush = platform();
    flush.cpuid[2].edx &= !L1D_FLUSH;
    flush.vmx[0].value &= !RDCL_NO;
    refuses(
        &flush,
        "the bootstrap processor lacks L1D_FLUSH, against L1TF",
    );
    // Without IA32_SPEC_CTRL, it leaves IBRS out where another CPU has it.
    let ibpb = "the bootstrap processor lacks IBPB, against Spectre v2 across partitions";
    let mut old = platform();
    old.cpuid[2].edx &= !SPEC_CTRL_MSR;
    refuses(&old, ibpb);
    // Whether a Zen 3's IBPB drops the branch types' predictions takes hv's write of SBPB.
    let mut amd = platform();
    amd.cpuid = vec![
        leaf(0, 0, [0x10, 0x6874_7541, 0x444d_4163, 0x6974_6e65]),
        leaf(1, 0, [0x00a2_0f10, 0, 0, (1 << 19) | (1 << 12)]),
        leaf(7, 0, [0; 4]),
        leaf(0x8000_0000, 0, [0x8000_0021, 0, 0, 0]),
        leaf(0x8000_0001, 0, [0; 4]),
        leaf(0x8000_0008, 0, [0x3027, AMD_IBPB | AMD_IBRS, 0, 0]),
        leaf(0x8000_0021, 0, [AMD_LFENCE_SERIALIZING, 0, 0, 0]),
    ];
    assert_eq!(found(&amd).0, Verdict::Unknown);
    // Whether one without IA32_SPEC_CTRL lacks IBRS is up to the CPUs that have it.
    amd.cpuid[5].ebx = AMD_IBPB;
    assert_eq!(found(&amd).0, Verdict::Unknown);
    // Where hv refuses however its writes end, its line may still depend on one of them: DE_CFG's,
    // where CPUID doesn't say that LFENCE serializes; SBPB; or EFER's, for Automatic IBRS.
    for (extended, features, lacks) in [
        (AMD_STIBP, 0, ibrs),
        (AMD_STIBP | AMD_IBPB, AMD_LFENCE_SERIALIZING, ibrs),
        (AMD_STIBP, AMD_LFENCE_SERIALIZING | AMD_AUTO_IBRS, ibpb),
    ] {
        (amd.cpuid[5].ebx, amd.cpuid[6].eax) = (extended, features);
        refuses(&amd, lacks);
    }
}

#[test]
fn decides_vtds_checks_that_need_neither_the_pool_nor_the_table() {
    // A width that reaches no frame refuses every pool, before CLFLUSH; a unit without 4-level
    // tables doesn't fit the domain, before hv takes it over; a guest width of 29 bits falls short
    // of the first 4 GiB, which the domain's bound always covers here; and one of 32 bits may fall
    // short of the bound, here past an RMRR above 4 GiB, so the takeover's line is uncertain.
    let cases: [(Change, &str, Option<&str>); 4] = [
        (
            |p| {
                set_haw(p, 10);
                p.cpuid[1].edx &= !(1 << 19);
            },
            "vtd-pool-reach",
            Some("hv refuses to start: the boot pool lies beyond VT-d's reach"),
        ),
        (
            |p| p.vtd[0].cap &= !(1 << 10),
            "vtd-units",
            Some("hv refuses to start: VT-d: Unfit"),
        ),
        (
            |p| p.vtd[0].cap = (p.vtd[0].cap & !(0x3f << 16)) | (28 << 16),
            "vtd-units",
            Some("hv refuses to start: VT-d: GuestWidth"),
        ),
        (
            |p| {
                p.dmar = Some(dmar(&[drhd(1, 0xfed9_0000), rmrr(1 << 32, 0x1_0000_0fff)]));
                p.vtd[0].cap = (p.vtd[0].cap & !(0x3f << 16)) | (31 << 16);
                p.vtd[0].ecap &= !2;
            },
            "vtd-takeover",
            None,
        ),
    ];
    for (change, id, line) in cases {
        // A native boot's record, and one without the command line.
        for native in [true, false] {
            let mut platform = platform();
            change(&mut platform);
            if native {
                platform.native = true;
            } else {
                platform.cmdline = None;
            }
            let replay = replayed(&platform);
            let last = replay.checks.last().unwrap();
            let found = (last.id, last.verdict, last.message.as_deref());
            assert_eq!(found, (id, Verdict::Refuse, line));
        }
    }
}

#[test]
fn counts_vtds_frames_and_leaves_firmwares_queue_to_the_hardware() {
    let found = |platform: &Platform, id: &str| {
        let replay = replayed(platform);
        let check = replay.checks.into_iter().find(|check| check.id == id);
        check.map(|check| (check.verdict, check.message, check.detail))
    };
    // QEMU's unit takes 1 GiB pages, so the identity domain over 4 GiB needs few tables. The
    // frame table's codes take 0x200 of the boot pool's 0x400 frames.
    let why = "VT-d's status words, queues, and tables take 0xd of the 0x200 frames that the boot \
               pool can spare at most beside the frame table's codes";
    let unknown = Some((Verdict::Unknown, None, Some(why.into())));
    assert_eq!(found(&platform(), "vtd-domain-pool"), unknown);
    // A boot pool of 0x208 frames leaves VT-d too few for its tables.
    let mut small = platform();
    small.boot.hv.pool.size = 0x20_8000;
    let refused = found(&small, "vtd-domain-pool").map(|(verdict, message, _)| (verdict, message));
    assert_eq!(refused, Some((Verdict::Refuse, None)));
    // One of 0x201 frames can't spare the frames that hv's glue takes before the units' check, so
    // hv stops before it, even for a unit that it refuses.
    small.boot.hv.pool.size = 0x20_1000;
    small.vtd[0].cap = (small.vtd[0].cap & !(0x3f << 16)) | (30 << 16);
    let units = found(&small, "vtd-units").map(|(verdict, ..)| verdict);
    assert_eq!(units, Some(Verdict::Unknown));
    let refused = found(&small, "vtd-domain-pool").map(|(verdict, message, _)| (verdict, message));
    assert_eq!(refused, Some((Verdict::Refuse, None)));
    // Even without the units' registers, which those frames don't depend on.
    small.vtd.clear();
    let refused = found(&small, "vtd-domain-pool").map(|(verdict, message, _)| (verdict, message));
    assert_eq!(refused, Some((Verdict::Refuse, None)));
    // Firmware left the unit's invalidation queue on, with descriptors to fetch: ExitBootServices
    // may turn it off, or the unit may fetch them.
    let mut queued = platform();
    queued.vtd[0].gsts = 1 << 26;
    queued.queues = vec![VtdQueue {
        base: 0xfed9_0000,
        iqh: 0x40,
        iqt: 0x60,
        iqa: 0x7f8e_0000,
    }];
    let why = "firmware left unit 0's invalidation queue on, with descriptors unfetched: if they \
               stay so, hv logs \"hv refuses to start: VT-d unit 0 keeps firmware's invalidation \
               queue on; it hasn't fetched the descriptors from 0x40 up to 0x60\"";
    let unknown = Some((Verdict::Unknown, None, Some(why.into())));
    assert_eq!(found(&queued, "vtd-takeover"), unknown);
    // A unit that hv takes over after the queue's fails: hv refuses either way.
    queued.dmar = Some(dmar(&[drhd(0, 0xfed8_0000), drhd(1, 0xfed9_0000)]));
    queued.vtd.push(unit(0xfed8_0000));
    queued.vtd[1].cap |= 1 << 4;
    let why = "firmware left unit 1's invalidation queue on, with descriptors unfetched: if they \
               stay so, hv logs \"hv refuses to start: VT-d unit 1 keeps firmware's invalidation \
               queue on; it hasn't fetched the descriptors from 0x40 up to 0x60\"; at the latest, \
               hv logs \"hv refuses to start: VT-d: Unit(0, Unsupported(WriteBufferFlush))\"";
    let refused = Some((Verdict::Refuse, None, Some(why.into())));
    assert_eq!(found(&queued, "vtd-takeover"), refused);
    // Where the record can't place the bound, the queue's unit, of a 32-bit guest width, may
    // refuse at vtd-units first.
    queued.cmdline = None;
    queued.vtd[0].cap = (queued.vtd[0].cap & !(0x3f << 16)) | (31 << 16);
    let detail = found(&queued, "vtd-takeover").and_then(|(_, _, detail)| detail);
    let detail = detail.unwrap();
    let caveat = detail.contains("; at the latest, hv logs") && detail.ends_with("vtd-units first");
    assert!(caveat, "{detail}");
    // Firmware enabled the unit's protected memory regions, and PRS hasn't shown it yet. Once it
    // has, hv turns them off itself.
    let mut regions = platform();
    regions.vtd[0].pmen = 1 << 31;
    let why = "firmware left a change of unit 0's protected memory regions pending: if it stays \
               so, hv logs \"hv refuses to start: VT-d: Unit(0, Timeout)\"";
    let unknown = Some((Verdict::Unknown, None, Some(why.into())));
    assert_eq!(found(&regions, "vtd-takeover"), unknown);
    regions.vtd[0].pmen |= 1;
    let verdict = found(&regions, "vtd-takeover").map(|(verdict, ..)| verdict);
    assert_eq!(verdict, Some(Verdict::Pass));
}
