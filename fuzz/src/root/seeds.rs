// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The seed corpus, fuzz/corpus/root/: the root policies' tests, as runs. The CPUID seeds are the
//! rows of hv-partition's fixtures (crates/hv-partition/tests/fixtures/): a nested-VMX CPUID dump,
//! and the rules one by one. The MSR, MTRR, and I/O seeds are the cases of its MSR, MTRR, and I/O
//! tests, and each range of the MSR policy's tables, Intel's and AMD's.
//!
//! [`Input::to_bytes`] gives the bytes that libFuzzer passes for an input ([`Encoder`]). `cargo run
//! --manifest-path fuzz/Cargo.toml --no-default-features --example seeds` writes the corpus, and
//! the tests check that it decodes into these inputs and is up to date.

use std::ops::Range;

use hv_partition::root::cr::{CR4_FRED, CR4_SMXE, CR4_UINTR};
use hv_partition::root::msr::{AMD, TABLE};

use super::io::{Com, Function, Hidden, Latch, Pm1, Port, Ports, Size};
use super::msrs::{Boot, Env, Msr};
use super::{Access, Config, Input, Instruction, Leaf, Subleaf};
use crate::encode::Encoder;

/// The fixtures' rows: flags, topology, the root's CR4, leaf, subleaf, and the CPU's EAX, EBX, ECX,
/// and EDX, then the view's, which the target checks in its own terms instead.
const NESTED_PROBE: &str =
    include_str!("../../../crates/hv-partition/tests/fixtures/nested-probe-cpuid.txt");
const RULES: &str =
    include_str!("../../../crates/hv-partition/tests/fixtures/root-cpuid-rules.txt");

/// Every feature that the backend can enable, enabled, with the CPU's own topology counts.
const ALL: Config = Config {
    hide_monitor: true,
    rdtscp: true,
    invpcid: true,
    xsaves: true,
    user_wait: true,
    hide_cet: false,
    hide_tsc_msrs: false,
    hide_rdseed: false,
    cap_addresses: false,
    topology: [0; 6],
    ext_topology: [0; 4],
};

fn hex(field: &str) -> u32 {
    u32::from_str_radix(field.trim_start_matches("0x"), 16).unwrap()
}

/// The CPUID accesses of `fixture`'s rows.
fn fixture(fixture: &str) -> Input {
    let rows = fixture
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'));
    let accesses = rows.map(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let (flags, topology) = (fields[0], fields[1]);
        let (topology, ext) = topology.split_once('/').unwrap_or((topology, "0,0,0,0"));
        let counts = |field: &str| -> Vec<u16> {
            field
                .split(',')
                .map(|count| count.parse().unwrap())
                .collect()
        };
        Access::Cpuid {
            config: Config {
                hide_monitor: flags.contains('m'),
                rdtscp: flags.contains('r'),
                invpcid: flags.contains('i'),
                xsaves: flags.contains('x'),
                user_wait: flags.contains('w'),
                hide_cet: flags.contains('c'),
                hide_tsc_msrs: flags.contains('t'),
                hide_rdseed: flags.contains('s'),
                cap_addresses: flags.contains('a'),
                topology: counts(topology).try_into().expect("six topology counts"),
                ext_topology: counts(ext)
                    .try_into()
                    .expect("four extended topology counts"),
            },
            leaf: Leaf::Any(hex(fields[3])),
            subleaf: Subleaf::Low(u8::try_from(hex(fields[4])).expect("a small subleaf")),
            native: [5, 6, 7, 8].map(|i| hex(fields[i])),
            cr4: u64::from(hex(fields[2])),
        }
    });
    Input {
        accesses: accesses.collect(),
    }
}

/// XSETBV of each of `values` to the XCR that `ecx` names, on a CPU with the XCR0 states `native`.
fn xsetbv(ecx: u32, values: &[u64], native: u64) -> impl Iterator<Item = Access> {
    values.iter().map(move |&value| Access::Xsetbv {
        config: ALL,
        ecx,
        value,
        native,
    })
}

/// The CPU under nested VMX of hv-partition's MSR tests (tests/root_msr.rs).
pub(crate) const NESTED: Env = Env {
    feature_control: 0x5,
    arch_capabilities: 0,
    core_capabilities: None,
    misc_enable: 0x85_1889,
    apic_base: 0xfee0_0d00,
    xss: Some(0x1800),
    spec_ctrl: true,
    forward_tpr: false,
    amd: false,
    debugctl: 0x3,
};

/// The MTRRs that OVMF leaves under QEMU, as hv-partition's MTRR tests have them
/// (tests/root_mtrr.rs): 8 variable ranges, fixed ranges, and WC, and MAXPHYADDR 40.
fn qemu() -> Boot {
    let mut fixed = [0x0606_0606_0606_0606; 11];
    fixed[2] = 0;
    for rom in &mut fixed[3..] {
        *rom = 0x0505_0505_0505_0505;
    }
    let mut variable = [0; 32];
    (variable[0], variable[1]) = (0x6, 0xff_8000_0800);
    Boot {
        cap: 0x1d08,
        def_type: 0xc00,
        fixed,
        variable,
        maxphyaddr: 40,
    }
}

/// MTRRs with no fixed ranges or variable ranges, and capabilities `cap`.
fn bare(cap: u64, maxphyaddr: u8) -> Access {
    Access::Mtrrs(Box::new(Boot {
        cap,
        def_type: 0,
        fixed: [0; 11],
        variable: [0; 32],
        maxphyaddr,
    }))
}

fn read(msr: u32) -> Access {
    let msr = Msr::Any(msr);
    Access::Msr { msr, value: None }
}

fn write(msr: u32, value: u64) -> Access {
    let msr = Msr::Any(msr);
    Access::Msr {
        msr,
        value: Some(value),
    }
}

/// The MSR seeds: each of the policies' ranges, read and written, Intel's on an Intel CPU and
/// AMD's on an AMD CPU; the MSRs that Intel's denies; and the handlers, as hv-partition's MSR
/// tests check them.
fn msrs() -> [(&'static str, Vec<Access>); 5] {
    let ranges = |vendor: Range<usize>| {
        vendor.flat_map(|i| {
            let range = u8::try_from(i).expect("at most 256 ranges, as `Msr::Listed` reaches");
            let msr = Msr::Listed { range, offset: 0 };
            [None, Some(0)].map(|value| Access::Msr { msr, value })
        })
    };
    let table = ranges(0..TABLE.len());
    let amd_table = ranges(TABLE.len()..TABLE.len() + AMD.len());
    let unlisted = [
        0x0,
        0x6,
        0x11,
        0x9b,
        0x480,
        0x493,
        0x560,
        0x570,
        0x600,
        0x3f1,
        0x1d0,
        0x17d0,
        0x2000,
        0x4000_0000,
        0xc000_0000,
        0xc000_0104,
        0xc001_0000,
        u32::MAX,
    ];
    let unlisted = unlisted
        .into_iter()
        .flat_map(|msr| [read(msr), write(msr, 0)]);
    let boot = NESTED.misc_enable;
    let all = Env {
        feature_control: !0,
        arch_capabilities: !0,
        core_capabilities: Some(!0),
        ..NESTED
    };
    let handlers = [
        // Feature control, the capabilities, and the x2APIC lock.
        vec![
            Access::Msrs(NESTED),
            read(0x3a),
            read(0x10a),
            read(0xbd),
            read(0xcf),
        ],
        vec![write(0x3a, 0), write(0x10a, 0), write(0xbd, 0)],
        vec![
            Access::Msrs(all),
            read(0x3a),
            read(0x10a),
            read(0xcf),
            write(0xcf, 0),
        ],
        // IA32_MISC_ENABLE, IA32_APIC_BASE, microcode, IA32_DEBUGCTL, and IA32_XSS.
        vec![
            Access::Msrs(NESTED),
            write(0x1a0, boot),
            write(0x1a0, boot & !1),
        ],
        [1 << 38, 1 << 18, 1 << 22, 1 << 34]
            .map(|bit| write(0x1a0, boot ^ bit))
            .to_vec(),
        [
            0xfee0_0d00,
            0xfee0_0c00,
            0xfee0_0900,
            0xfee0_0100,
            0xfec0_0d00,
            0x1_fee0_0d00,
        ]
        .map(|value| write(0x1b, value))
        .to_vec(),
        [0x3, 0x4, 0x40, 0x80, 0x800, 0x4000]
            .map(|bits| write(0x1d9, bits))
            .to_vec(),
        // What Linux writes, the freeze of the counters on a PMI, and BTS, where the CPUs take one
        // freeze, both, and every bit.
        [0x4003, 0x4803, !0]
            .into_iter()
            .flat_map(|debugctl| {
                let cpu = Env { debugctl, ..NESTED };
                let writes = [0x4000, 0x801, 0x4801, 0x1000, 0x80].map(|bits| write(0x1d9, bits));
                [vec![Access::Msrs(cpu)], writes.to_vec()].concat()
            })
            .chain([Access::Msrs(NESTED)])
            .collect(),
        vec![
            write(0x79, 0x1234_5000),
            write(0xda0, 0x800),
            write(0xda0, 0x100),
        ],
        vec![
            Access::Msrs(Env {
                xss: None,
                ..NESTED
            }),
            write(0xda0, 0),
        ],
        vec![
            Access::Msrs(Env {
                xss: Some(0),
                ..NESTED
            }),
            write(0xda0, 0),
        ],
        vec![write(0xda0, 0x800)],
        // IA32_SPEC_CTRL, where hv switches it and where it doesn't.
        vec![read(0x48), write(0x48, 1)],
        vec![
            Access::Msrs(Env {
                spec_ctrl: false,
                ..NESTED
            }),
            read(0x48),
            write(0x48, 1),
        ],
        // The MTRRs, the ICR, and denied MSRs.
        vec![
            read(0x2ff),
            write(0x200, 6),
            write(0x830, 0xc4500),
            read(0x480),
        ],
        [0x480, 0x570, 0x600, 0x982]
            .map(|msr| write(msr, 0))
            .to_vec(),
    ];
    let msrs = |accesses: Vec<Access>| [vec![Access::Msrs(NESTED)], accesses].concat();
    let amd = Env {
        amd: true,
        ..NESTED
    };
    let on_amd = |accesses: Vec<Access>| [vec![Access::Msrs(amd)], accesses].concat();
    // AMD's handlers: forwarded reads and writes, dropped and denied writes, IA32_DEBUGCTL's BTF,
    // HostOnly, Intel's MSRs, which AMD's table denies, and the x2APIC TPR's writes, which hv makes
    // for the root under another hypervisor but KVM.
    let amd_handlers = vec![
        read(0xc001_0015),
        write(0xc001_0015, 1 << 30),
        write(0xc001_001f, 1 << 46),
        read(0xc001_0020),
        write(0xc001_0020, 0),
        write(0xc001_001a, 0),
        read(0xc000_2001),
        write(0xc000_2001, 0),
        write(0xc001_0000, 0x43_0076),
        write(0xc001_0200, 1 << 41),
        write(0xc001_0201, 0),
        write(0xc001_0064, 0),
        write(0x1d9, 0x2),
        write(0x1d9, 0x1),
        read(0x3a),
        write(0x79, 0),
        read(0x1a0),
        write(0x808, 0x10),
        Access::Msrs(Env {
            forward_tpr: true,
            ..amd
        }),
        write(0x808, 0x10),
        read(0x808),
        write(0x80b, 0),
    ];
    [
        ("msr-table", msrs(table.collect())),
        ("msr-table-amd", on_amd(amd_table.collect())),
        ("msr-unlisted", msrs(unlisted.collect())),
        ("msr-handlers", handlers.concat()),
        ("msr-amd", on_amd(amd_handlers)),
    ]
}

/// QEMU's q35, as hv-partition's I/O tests have it (tests/root_io.rs): hv's console on COM1,
/// PM1a_CNT at 604H (2 bytes), no PM1b, \_S5_ = (0, 0), no SMI command port, and no hidden
/// function.
pub(crate) const Q35: Ports = Ports {
    console: Some(Com::Com1),
    pm1a: Some(Pm1 {
        port: 0x604,
        len: 2,
    }),
    pm1b: None,
    s5: Some((0, 0)),
    smi: None,
    hidden: Hidden::None,
};

/// q35 with the functions that hv-partition's I/O tests hide, AMD's IOMMU at 00:00.2 and QEMU's
/// amd-iommu at 00:02.0 (`Hidden::Two`).
pub(crate) const IOMMUS: Ports = Ports {
    hidden: Hidden::Two,
    ..Q35
};

/// CONFIG_ADDRESS as hv holds it before the root writes it: 0.
const RESET: Latch = Latch {
    enable: false,
    function: Function::Any(0),
    rest: 0,
};

/// An access of `size` bytes at `port` on `ports`: an IN if `write` is `None`, an OUT of `write`
/// otherwise.
fn io(ports: Ports, port: u16, size: u32, write: Option<u32>, string: bool) -> Access {
    latched(ports, port, size, write, string, RESET)
}

/// An access as `io` makes it, while hv holds CONFIG_ADDRESS as `latch`.
fn latched(
    ports: Ports,
    port: u16,
    size: u32,
    write: Option<u32>,
    string: bool,
    latch: Latch,
) -> Access {
    let size = match size {
        1 => Size::Byte,
        2 => Size::Word,
        _ => Size::Dword,
    };
    let port = Port::Any(port);
    Access::Io {
        ports,
        port,
        size,
        write,
        string,
        latch,
    }
}

/// The configuration seeds, as hv-partition's I/O tests check the policy and its glue: which
/// configuration ports exit, where hv hides functions and where it doesn't, and what the glue does
/// with them while CONFIG_ADDRESS names a hidden function, or another, or has no enable bit.
fn configuration() -> Vec<Access> {
    // CONFIG_ADDRESS, enabled, for register 0 of 00:02.0, the second function that `IOMMUS` hides.
    let iommu = Latch {
        enable: true,
        function: Function::Hidden(1),
        rest: 0,
    };
    let filter = [
        0xcf8, 0xcfc, 0xcfd, 0xcfe, 0xcff, 0xcf7, 0xcf9, 0xcfa, 0xcfb, 0xd00,
    ];
    let filter = filter
        .into_iter()
        .flat_map(|p| [io(IOMMUS, p, 1, None, false), io(Q35, p, 1, None, false)]);
    let other = Latch {
        function: Function::Any(0x0008),
        ..iommu
    };
    let disabled = Latch {
        enable: false,
        ..iommu
    };
    let extended = Latch {
        rest: 0x0f00_00fc,
        ..iommu
    };
    let glue = [
        latched(IOMMUS, 0xcf8, 4, Some(0x8000_1000), false, RESET),
        latched(IOMMUS, 0xcf8, 4, None, false, iommu),
        latched(IOMMUS, 0xcfc, 4, None, false, iommu),
        latched(IOMMUS, 0xcfe, 2, None, false, iommu),
        latched(IOMMUS, 0xcff, 1, None, false, iommu),
        latched(IOMMUS, 0xcfc, 4, Some(0), false, Latch { rest: 4, ..iommu }),
        latched(IOMMUS, 0xcfc, 4, None, false, extended),
        latched(IOMMUS, 0xcfc, 4, Some(0), false, other),
        latched(IOMMUS, 0xcfc, 4, Some(0), false, disabled),
        latched(IOMMUS, 0xcf8, 1, Some(0), false, iommu),
        latched(IOMMUS, 0xcf8, 2, Some(0), false, iommu),
        io(IOMMUS, 0xcf9, 1, Some(0x06), false),
        io(IOMMUS, 0xcfc, 4, None, true),
    ];
    filter.chain(glue).collect()
}

/// The I/O seeds, as hv-partition's I/O tests check the policy: the filter, the console's UART on
/// COM1 and on COM2, the sleep and S4BIOS requests, string I/O, accesses that wrap past FFFFh, and
/// the configuration ports.
fn ports() -> [(&'static str, Vec<Access>); 7] {
    let ins = (0x3f8..=0x3ff).chain([0x0, 0x2f8, 0x3f7, 0x400, 0x600, 0x603, 0x604, 0x605]);
    let ins = ins
        .chain([0x606, 0xcf8, 0xffff])
        .map(|p| io(Q35, p, 1, None, false));
    let serial_free = Ports {
        console: None,
        ..Q35
    };
    let filter = ins.chain([io(serial_free, 0x3f8, 1, None, false)]);
    // hv's console on COM2: its UART is hv's, and COM1 is the root's.
    let com2 = Ports {
        console: Some(Com::Com2),
        ..Q35
    };
    let console = [
        io(Q35, 0x3fd, 1, None, false),
        io(Q35, 0x3fe, 2, None, false),
        io(Q35, 0x3f6, 4, None, false),
        io(Q35, 0x3f8, 1, Some(0x41), false),
        io(Q35, 0x3f8, 1, Some(0x41), true),
        io(com2, 0x2fd, 1, None, false),
        io(com2, 0x2f6, 4, None, false),
        io(com2, 0x2f8, 1, Some(0x41), false),
        io(com2, 0x2f8, 1, Some(0x41), true),
        io(com2, 0x3f8, 1, Some(0x41), false),
        io(com2, 0x3fd, 1, None, false),
    ];
    let q35 = [
        (0x604, 2, 0x2000),
        (0x604, 2, 0x2401),
        (0x604, 2, 0x2801),
        (0x605, 1, 0x24),
        (0x604, 1, 0x01),
        (0x604, 2, 0x0401),
        (0x602, 4, 0x2400_0000),
        (0x600, 4, 0x2400_0000),
        (0x604, 1, 0x20),
        (0x604, 1, 0x24),
        (0x604, 2, 0x0034),
        (0x603, 2, 0x2400),
        (0x601, 4, 0x2400_0000),
        (0x604, 1, 0x1c),
        (0x606, 1, 0x24),
    ];
    let unknown = Ports { s5: None, ..Q35 };
    let pch = Ports {
        pm1b: Some(Pm1 {
            port: 0x804,
            len: 2,
        }),
        s5: Some((7, 5)),
        ..Q35
    };
    let others = [
        (unknown, 0x604, 0x2000),
        (unknown, 0x604, 0x0001),
        (pch, 0x604, 0x3c00),
        (pch, 0x804, 0x3c00),
        (pch, 0x804, 0x3400),
    ];
    let sleep = q35.map(|(port, size, value)| io(Q35, port, size, Some(value), false));
    let others = others.map(|(ports, port, value)| io(ports, port, 2, Some(value), false));
    // A PM1_CNT_LEN below 2, which the model takes as 2, and a string access across its first port.
    let short = Ports {
        console: None,
        pm1a: Some(Pm1 {
            port: 0x604,
            len: 0,
        }),
        ..Q35
    };
    let string = [
        io(Q35, 0x604, 2, None, false),
        io(Q35, 0x604, 2, Some(0x2000), true),
        io(Q35, 0x60, 1, None, true),
        io(short, 0x603, 2, None, true),
    ];
    // With a PM1 control register at port 0, a plain OUT that wraps would reach its SLP_EN byte.
    let low = Ports {
        pm1a: Some(Pm1 { port: 0, len: 2 }),
        ..Q35
    };
    let wraps = [
        io(Q35, 0xffff, 2, None, true),
        io(Q35, 0xfffd, 4, Some(0), true),
        io(Q35, 0xfffc, 4, None, true),
        io(Q35, 0xffff, 2, None, false),
        io(Q35, 0xfffc, 4, Some(0), false),
        io(low, 0xfffe, 4, Some(0x2400_0000), false),
        io(low, 0, 2, Some(0x2400), false),
    ];
    // The APM control port at B2H, where S4BIOS_REQ is F2H; ACPI_ENABLE (F0H) and every other
    // command pass.
    let smm = Ports {
        smi: Some((0xb2, 0xf2)),
        ..Q35
    };
    let commands = [
        (0xb2, 1, 0xf2),
        (0xb2, 1, 0xf0),
        (0xb2, 2, 0x00f2),
        (0xb2, 2, 0xf200),
        (0xb1, 2, 0xf200),
        (0xb0, 4, 0x00f2_0000),
        (0xb3, 1, 0xf2),
    ];
    let commands = commands.map(|(port, size, value)| io(smm, port, size, Some(value), false));
    let s4bios = Access::Io {
        ports: smm,
        port: Port::Smi(4),
        size: Size::Byte,
        write: Some(0xf2),
        string: false,
        latch: RESET,
    };
    let smi = [
        io(smm, 0xb2, 1, None, false),
        io(Q35, 0xb2, 1, None, false),
        io(smm, 0xb2, 1, Some(0xf0), true),
        s4bios,
    ];
    [
        ("io-filter", filter.collect()),
        ("io-console", console.to_vec()),
        ("io-sleep", sleep.into_iter().chain(others).collect()),
        ("io-string", string.to_vec()),
        ("io-wraps", wraps.to_vec()),
        ("io-s4bios", commands.into_iter().chain(smi).collect()),
        ("io-config", configuration()),
    ]
}

/// The MTRR seeds, as hv-partition's MTRR tests check the shadow: its reads, valid writes,
/// invalid ones, and the capabilities' limits.
fn mtrrs() -> [(&'static str, Vec<Access>); 3] {
    let reads = [
        0xfe, 0x2ff, 0x250, 0x259, 0x26f, 0x200, 0x201, 0x20f, 0x210, 0x251,
    ]
    .map(read);
    let valid = [
        (0x2ff, 0xc00),
        (0x2ff, 0x806),
        (0x202, 0xe000_0001),
        (0x203, 0xff_f000_0800),
        (0x268, 0x0001_0406_0500_0600),
    ];
    let invalid = [
        (0xfe, 0x508),
        (0x2ff, 0xc02),
        (0x2ff, 0x1c00),
        (0x2ff, 0x300),
        (0x250, 0x0606_0606_0606_0703),
        (0x200, 0x106),
        (0x200, 0x100_0000_0006),
        (0x201, 0x400),
        (0x201, 0x100_0000_0800),
        (0x210, 0x6),
        (0x251, 0),
    ];
    let writes = |cases: &[(u32, u64)]| {
        let writes = cases.iter().map(|&(msr, value)| write(msr, value));
        writes.collect::<Vec<_>>()
    };
    let booted = || vec![Access::Mtrrs(Box::new(qemu()))];
    let caps = [
        bare(0x08, 40),
        write(0x200, 0x1),
        read(0x250),
        write(0x250, 0),
        bare(0x20, 40),
        read(0xfe),
        bare(0x08, 53),
        write(0x2ff, 0x6),
    ];
    let invalid = [booted(), writes(&invalid), vec![read(0x2ff), read(0x200)]];
    [
        (
            "mtrr-valid",
            [booted(), reads.to_vec(), writes(&valid)].concat(),
        ),
        ("mtrr-invalid", invalid.concat()),
        ("mtrr-caps", caps.to_vec()),
    ]
}

/// The seeds, by name.
pub fn seeds() -> Vec<(&'static str, Input)> {
    let cr = [
        (0x6000_0010, 0),
        (0x8005_0033, 0x0037_0ee0),
        (0x8005_0033, CR4_SMXE),
        (0x8005_0033, CR4_UINTR),
        (0x8005_0033, CR4_FRED),
        (!0, !0),
    ];
    let instructions = [
        Instruction::Getsec,
        Instruction::Vmx,
        Instruction::Invd,
        Instruction::Hlt,
        Instruction::Monitor,
        Instruction::Mwait,
        Instruction::TripleFault,
    ];
    // x87, SSE, AVX, AVX-512, PKRU, and AMX: all the states that the view keeps.
    let all = 0x6_02e7;
    let valid = [0x1, 0x3, 0x7, 0x2e7, all];
    let faulting = [0x1f, 0x8_0007, 0x6, 0x5, 0x27, 0xe3, 0x2_02e7, 0x4_02e7];
    let xsetbvs = xsetbv(0, &valid, all)
        .chain(xsetbv(0, &faulting, all))
        .chain(xsetbv(1, &[0x7], all))
        .chain(xsetbv(0, &[0x2e7], 0x7));
    // Subleaves past FFH: leaf 0DH's read as zero, and leaf 07H's past 1 are the CPU's own.
    let high = [
        (0xd, 0x100),
        (0xd, 0x101),
        (0xd, u32::MAX),
        (0x7, 0x100),
        (0x7, 0x101),
    ];
    let subleaves = high.map(|(leaf, subleaf)| Access::Cpuid {
        config: ALL,
        leaf: Leaf::Any(leaf),
        subleaf: Subleaf::Any(subleaf),
        native: [u32::MAX; 4],
        cr4: 0,
    });
    let cpu = vec![
        ("cpuid-nested-probe", fixture(NESTED_PROBE)),
        ("cpuid-rules", fixture(RULES)),
        (
            "cpuid-subleaves",
            Input {
                accesses: subleaves.to_vec(),
            },
        ),
        (
            "cr",
            Input {
                accesses: cr.map(|(cr0, cr4)| Access::Cr { cr0, cr4 }).to_vec(),
            },
        ),
        (
            "instructions",
            Input {
                accesses: instructions.map(Access::Instruction).to_vec(),
            },
        ),
        (
            "xsetbv",
            Input {
                accesses: xsetbvs.collect(),
            },
        ),
    ];
    let msrs = msrs().into_iter().chain(mtrrs()).chain(ports());
    cpu.into_iter()
        .chain(msrs.map(|(name, accesses)| (name, Input { accesses })))
        .collect()
}

/// The number of `Access`'s variants, and of `Instruction`'s.
const ACCESSES: u64 = 8;
const INSTRUCTIONS: u64 = 7;

impl Input {
    /// The bytes that libFuzzer passes for this input.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Encoder::default();
        out.items(&self.accesses, Access::encode);
        out.0
    }
}

impl Access {
    fn encode(&self, out: &mut Encoder) {
        match self {
            Access::Cpuid {
                config,
                leaf,
                subleaf,
                native,
                cr4,
            } => {
                out.variant(0, ACCESSES);
                config.encode(out);
                leaf.encode(out);
                match subleaf {
                    Subleaf::Low(n) => {
                        out.variant(0, 2);
                        out.u8(*n);
                    }
                    Subleaf::Any(subleaf) => {
                        out.variant(1, 2);
                        out.u32(*subleaf);
                    }
                }
                for register in native {
                    out.u32(*register);
                }
                out.u64(*cr4);
            }
            Access::Cr { cr0, cr4 } => {
                out.variant(1, ACCESSES);
                out.u64(*cr0);
                out.u64(*cr4);
            }
            Access::Instruction(instruction) => {
                out.variant(2, ACCESSES);
                out.variant(*instruction as u64, INSTRUCTIONS);
            }
            Access::Xsetbv {
                config,
                ecx,
                value,
                native,
            } => {
                out.variant(3, ACCESSES);
                config.encode(out);
                out.u32(*ecx);
                out.u64(*value);
                out.u64(*native);
            }
            Access::Msrs(env) => {
                out.variant(4, ACCESSES);
                env.encode(out);
            }
            Access::Mtrrs(boot) => {
                out.variant(5, ACCESSES);
                boot.encode(out);
            }
            Access::Msr { msr, value } => {
                out.variant(6, ACCESSES);
                msr.encode(out);
                out.option(value, |value, out| out.u64(*value));
            }
            Access::Io {
                ports,
                port,
                size,
                write,
                string,
                latch,
            } => {
                out.variant(7, ACCESSES);
                ports.encode(out);
                port.encode(out);
                out.variant(*size as u64, 3);
                out.option(write, |value, out| out.u32(*value));
                out.bool(*string);
                latch.encode(out);
            }
        }
    }
}

impl Ports {
    pub(crate) fn encode(&self, out: &mut Encoder) {
        out.option(&self.console, |&com, out| out.variant(com as u64, 4));
        for register in [self.pm1a, self.pm1b] {
            out.option(&register, |r, out| {
                out.u16(r.port);
                out.u8(r.len);
            });
        }
        out.option(&self.s5, |&(a, b), out| {
            out.u8(a);
            out.u8(b);
        });
        out.option(&self.smi, |&(port, s4bios), out| {
            out.u16(port);
            out.u8(s4bios);
        });
        out.variant(self.hidden as u64, 3);
    }
}

impl Port {
    pub(crate) fn encode(&self, out: &mut Encoder) {
        let (index, n) = match *self {
            Port::Console(n) => (0, n),
            Port::Pm1a(n) => (1, n),
            Port::Pm1b(n) => (2, n),
            Port::Smi(n) => (3, n),
            Port::Config(n) => (4, n),
            Port::Any(port) => {
                out.variant(5, 6);
                out.u16(port);
                return;
            }
        };
        out.variant(index, 6);
        out.u8(n);
    }
}

impl Latch {
    fn encode(&self, out: &mut Encoder) {
        out.bool(self.enable);
        match self.function {
            Function::Hidden(i) => {
                out.variant(0, 2);
                out.u8(i);
            }
            Function::Any(function) => {
                out.variant(1, 2);
                out.u16(function);
            }
        }
        out.u32(self.rest);
    }
}

impl Env {
    pub(crate) fn encode(&self, out: &mut Encoder) {
        out.u64(self.feature_control);
        out.u64(self.arch_capabilities);
        out.option(&self.core_capabilities, |value, out| out.u64(*value));
        out.u64(self.misc_enable);
        out.u64(self.apic_base);
        out.option(&self.xss, |value, out| out.u64(*value));
        out.bool(self.spec_ctrl);
        out.bool(self.forward_tpr);
        out.bool(self.amd);
        out.u64(self.debugctl);
    }
}

impl Boot {
    fn encode(&self, out: &mut Encoder) {
        out.u64(self.cap);
        out.u64(self.def_type);
        for value in self.fixed.iter().chain(&self.variable) {
            out.u64(*value);
        }
        out.u8(self.maxphyaddr);
    }
}

impl Msr {
    pub(crate) fn encode(&self, out: &mut Encoder) {
        match self {
            Msr::Listed { range, offset } => {
                out.variant(0, 3);
                out.u8(*range);
                out.u32(*offset);
            }
            Msr::Mtrr(n) => {
                out.variant(1, 3);
                out.u8(*n);
            }
            Msr::Any(msr) => {
                out.variant(2, 3);
                out.u32(*msr);
            }
        }
    }
}

impl Config {
    pub(crate) fn encode(&self, out: &mut Encoder) {
        out.bool(self.hide_monitor);
        out.bool(self.rdtscp);
        out.bool(self.invpcid);
        out.bool(self.xsaves);
        out.bool(self.user_wait);
        out.bool(self.hide_cet);
        out.bool(self.hide_tsc_msrs);
        out.bool(self.hide_rdseed);
        out.bool(self.cap_addresses);
        for count in self.topology {
            out.u16(count);
        }
        for count in self.ext_topology {
            out.u16(count);
        }
    }
}

impl Leaf {
    fn encode(&self, out: &mut Encoder) {
        match self {
            Leaf::Basic(n) => {
                out.variant(0, 4);
                out.u8(*n);
            }
            Leaf::Hypervisor(n) => {
                out.variant(1, 4);
                out.u8(*n);
            }
            Leaf::Extended(n) => {
                out.variant(2, 4);
                out.u8(*n);
            }
            Leaf::Any(leaf) => {
                out.variant(3, 4);
                out.u32(*leaf);
            }
        }
    }
}
