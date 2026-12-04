// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The seed corpus, fuzz/corpus/root/: the root policies' tests, as runs. The CPUID seeds are the
//! rows of hv-partition's fixtures (crates/hv-partition/tests/fixtures/): a nested-VMX CPUID dump,
//! and the rules one by one. The MSR and MTRR seeds are the cases of its MSR and MTRR tests, and
//! each of the MSR policy's ranges.
//!
//! [`Input::to_bytes`] gives the bytes that libFuzzer passes for an input ([`Encoder`]). `cargo run
//! --manifest-path fuzz/Cargo.toml --no-default-features --example seeds` writes the corpus, and
//! the tests check that it decodes into these inputs and is up to date.

use hv_partition::root::cr::{CR4_FRED, CR4_SMXE, CR4_UINTR};
use hv_partition::root::msr::TABLE;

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
    topology: [0; 6],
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
        let (flags, counts) = (fields[0], fields[1].split(','));
        let counts: Vec<u16> = counts.map(|count| count.parse().unwrap()).collect();
        Access::Cpuid {
            config: Config {
                hide_monitor: flags.contains('m'),
                rdtscp: flags.contains('r'),
                invpcid: flags.contains('i'),
                xsaves: flags.contains('x'),
                user_wait: flags.contains('w'),
                topology: counts.try_into().expect("six topology counts"),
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
const NESTED: Env = Env {
    feature_control: 0x5,
    arch_capabilities: 0,
    core_capabilities: None,
    misc_enable: 0x85_1889,
    apic_base: 0xfee0_0d00,
    xss: Some(0x1800),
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

/// The MSR seeds: each of the policy's ranges, read and written; the MSRs that it denies; and its
/// handlers, as hv-partition's MSR tests check them.
fn msrs() -> [(&'static str, Vec<Access>); 3] {
    let table = (0..TABLE.len()).flat_map(|i| {
        let range = u8::try_from(i).expect("at most 256 ranges, as `Msr::Listed` reaches");
        let msr = Msr::Listed { range, offset: 0 };
        [None, Some(0)].map(|value| Access::Msr { msr, value })
    });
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
    [
        ("msr-table", msrs(table.collect())),
        ("msr-unlisted", msrs(unlisted.collect())),
        ("msr-handlers", handlers.concat()),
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
    let msrs = msrs().into_iter().chain(mtrrs());
    cpu.into_iter()
        .chain(msrs.map(|(name, accesses)| (name, Input { accesses })))
        .collect()
}

/// The number of `Access`'s variants, and of `Instruction`'s.
const ACCESSES: u64 = 7;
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
        }
    }
}

impl Env {
    fn encode(&self, out: &mut Encoder) {
        out.u64(self.feature_control);
        out.u64(self.arch_capabilities);
        out.option(&self.core_capabilities, |value, out| out.u64(*value));
        out.u64(self.misc_enable);
        out.u64(self.apic_base);
        out.option(&self.xss, |value, out| out.u64(*value));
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
    fn encode(&self, out: &mut Encoder) {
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
        for count in self.topology {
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
