// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The seed corpus, fuzz/corpus/root/: the root policies' tests, as runs. The CPUID seeds are the
//! rows of hv-partition's fixtures (crates/hv-partition/tests/fixtures/): a nested-VMX CPUID dump,
//! and the rules one by one.
//!
//! [`Input::to_bytes`] gives the bytes that libFuzzer passes for an input ([`Encoder`]). `cargo run
//! --manifest-path fuzz/Cargo.toml --no-default-features --example seeds` writes the corpus, and
//! the tests check that it decodes into these inputs and is up to date.

use hv_partition::root::cr::{CR4_FRED, CR4_SMXE, CR4_UINTR};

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
    vec![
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
    ]
}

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
                out.variant(0, 4);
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
                out.variant(1, 4);
                out.u64(*cr0);
                out.u64(*cr4);
            }
            Access::Instruction(instruction) => {
                out.variant(2, 4);
                out.variant(*instruction as u64, 7);
            }
            Access::Xsetbv {
                config,
                ecx,
                value,
                native,
            } => {
                out.variant(3, 4);
                config.encode(out);
                out.u32(*ecx);
                out.u64(*value);
                out.u64(*native);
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
