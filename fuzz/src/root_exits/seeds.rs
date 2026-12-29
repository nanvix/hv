// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The seed corpus, fuzz/corpus/root-exits/: hv-vp's tests of the root's exits
//! (crates/hv-vp/src/root/tests.rs), as runs, on the root VP and the policies that they use.
//!
//! [`Input::to_bytes`] gives the bytes that libFuzzer passes for an input ([`Encoder`]). `cargo run
//! --manifest-path fuzz/Cargo.toml --no-default-features --example seeds` writes the corpus, and
//! the tests check that it decodes into these inputs and is up to date.

use super::{EVENTS, INSTRUCTIONS, Input, Kind, Op, Policies, Start, Step, Width};
use crate::encode::Encoder;
use crate::root::Config;
use crate::root::io::{Port, Ports};
use crate::root::msrs::Msr;
use crate::root::seeds::{IOMMUS, NESTED, Q35};

/// The root VP of hv-vp's tests: in 64-bit mode, in an STI shadow.
const ROOT: Start = Start {
    rip: 0xffff_ffff_8100_0000,
    rflags: 0x246,
    cr0: 0x8005_0033,
    cr4: 0x0034_06f0,
    efer: 0xd01,
    cs: 0xa09b,
    gprs: [0; 4],
    debugctl: 0,
    pending: 0,
    shadow: true,
    nmi_blocked: false,
};

/// The policies of hv-vp's tests: the root's MSRs under nested VMX and q35's ports, as
/// hv-partition's tests have them, on a CPU that supports all the XCR0 states that the root may
/// see.
fn policies() -> Policies {
    let mut discovery = [[0; 4]; 7];
    discovery[0] = [0x4000_0005, 0x766e_614e, 0x6820_7869, 0x76];
    Policies {
        cpuid: Config {
            hide_monitor: false,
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
        },
        msr: NESTED,
        io: Q35,
        xcr0: 0x2e7,
        supported: 0x6_02e7,
        discovery,
        halt_state: true,
    }
}

/// An exit of `kind`, `len` bytes long, after the root sets RAX, RCX, and RDX to `operands`, on a
/// CPU that answers CPUID with all ones, takes WRMSRs, and reads 1234_5678H.
fn step(operands: Option<[u64; 3]>, kind: Kind, len: u8) -> Step {
    Step {
        operands,
        kind,
        len,
        native: [u32::MAX; 4],
        taken: true,
        input: 0x1234_5678,
    }
}

fn rax(value: u64) -> Option<[u64; 3]> {
    Some([value, 0, 0])
}

fn msr(msr: u32, write: bool) -> Kind {
    let msr = Msr::Any(msr);
    Kind::Msr { msr, write }
}

fn io(port: u16, size: Width, write: bool, string: bool) -> Kind {
    let port = Port::Any(port);
    let rep = false;
    Kind::Io {
        port,
        size,
        write,
        string,
        rep,
    }
}

/// The seeds, by name.
pub fn seeds() -> Vec<(&'static str, Input)> {
    let cpuid = vec![
        step(rax(0xdead_beef_0000_0001), Kind::Cpuid, 2),
        step(rax(0x4000_0000), Kind::Cpuid, 2),
        step(rax(0x4000_0006), Kind::Cpuid, 2),
        step(Some([7, 0, 0]), Kind::Cpuid, 2),
        step(Some([0xd, 1, 0]), Kind::Cpuid, 2),
    ];
    let xsetbv = vec![
        step(rax(0x7), Kind::Xsetbv, 3),
        step(rax(0x2e7), Kind::Xsetbv, 3),
        step(rax(0x1f), Kind::Xsetbv, 3),
        step(Some([0x7, 1, 0]), Kind::Xsetbv, 3),
    ];
    let events = (0..EVENTS.len() as u8).map(|n| step(None, Kind::Event(n), 3));
    let instructions = (0..INSTRUCTIONS.len() as u8).map(|n| step(None, Kind::Instruction(n), 3));
    let cr = |cr, op| step(None, Kind::Cr { cr, op }, 3);
    let crs = vec![
        cr(4, Op::Write(0)),
        cr(3, Op::Read(0)),
        cr(0, Op::Write(1)),
        cr(0, Op::Clts),
        cr(0, Op::Lmsw(0x1)),
    ];
    // MOV to CR0 from RAX or RCX of `value`, as hv-vp's tests of CR0 writes have them.
    let to_cr0 = |gpr: u8, value: u64| {
        let mut operands = [0; 3];
        operands[usize::from(gpr)] = value;
        let op = Op::Write(gpr);
        step(Some(operands), Kind::Cr { cr: 0, op }, 3)
    };
    // From real mode: #GP for PG without PE, NW without CD, and NE clear; LMSW, which sets PE but
    // never clears it; then protected mode, and paging on and off.
    let real_to_paging = vec![
        to_cr0(0, 0x8000_0030),
        to_cr0(0, 0x2000_0031),
        to_cr0(0, 0x11),
        cr(0, Op::Lmsw(0xb)),
        cr(0, Op::Lmsw(0x4)),
        to_cr0(0, 0x31),
        to_cr0(1, 0xffff_ffff_8000_0031),
        to_cr0(0, 0x31),
    ];
    // From 32-bit code, with CR4.PAE and IA32_EFER.LME set: IA-32e mode on, and off again from
    // compatibility mode.
    let long_mode = vec![to_cr0(1, 0xffff_ffff_8000_0031), to_cr0(0, 0x31)];
    // HLT is `INSTRUCTIONS`' fourth, and the VMX instructions its third.
    let hlt = || step(None, Kind::Instruction(3), 1);
    let once = || vec![step(None, Kind::Cpuid, 2), hlt()];
    // A root AP's vCPU after its SIPI, in real mode, where #GP pushes no error code.
    let real = Start {
        cr0: 0x6000_0010,
        efer: 0,
        cs: 0x9b,
        ..ROOT
    };
    let wrapped = Start {
        efer: 0,
        rip: 0xffff_fffe,
        ..ROOT
    };
    let traced = Start {
        rflags: 0x346,
        pending: 0x2,
        ..ROOT
    };
    let branches = Start {
        rflags: 0x346,
        debugctl: 0x2,
        ..ROOT
    };
    let stepping = Start {
        rflags: 0x346,
        ..ROOT
    };
    let rf = Start {
        rflags: 0x1_0246,
        ..ROOT
    };
    // A root AP after its SIPI, as hv-vp's tests have it: in real mode, with CD, NW, and NE set.
    let ap = Start {
        rip: 0x20,
        rflags: 0x2,
        cr0: 0x6000_0030,
        cr4: 0,
        efer: 0,
        cs: 0x93,
        shadow: false,
        ..ROOT
    };
    // The AP in 32-bit protected mode, with CR4 `cr4` and IA32_EFER `efer`.
    let protected = |cr4, efer| Start {
        cr0: 0x31,
        cr4,
        efer,
        cs: 0xc09b,
        ..ap.clone()
    };
    let (trampoline, pae, no_pae) = (
        protected(0x20, 0x100),
        protected(0x20, 0),
        protected(0, 0x100),
    );
    let run = |vp: Start, steps: Vec<Step>| Input {
        vp,
        policies: policies(),
        steps,
    };
    let active = Input {
        policies: Policies {
            halt_state: false,
            ..policies()
        },
        ..run(ROOT, vec![hlt()])
    };
    let faults = vec![
        step(rax(0x1f), Kind::Xsetbv, 3),
        step(None, Kind::Instruction(2), 3),
        step(None, msr(0x480, false), 2),
        step(None, io(0x3f8, Width::Byte, true, true), 1),
    ];
    let refused = Step {
        taken: false,
        ..step(rax(0x800), msr(0xda0, true), 2)
    };
    let msrs = vec![
        step(Some([0, 0x3a, 0]), msr(0x3a, false), 2),
        step(rax(3), msr(0x1d9, true), 2),
        step(rax(4), msr(0x1d9, true), 2),
        refused,
        step(rax(0x800), msr(0xda0, true), 2),
        step(Some([0x4500, 0, 1]), msr(0x830, true), 2),
        step(None, msr(0x2ff, false), 2),
        step(None, msr(0x10, false), 2),
        step(None, msr(0x480, false), 2),
    ];
    let ports = vec![
        step(
            rax(0xaaaa_aaaa_aaaa_aa00),
            io(0x3f8, Width::Byte, false, false),
            1,
        ),
        step(rax(0x3400), io(0x604, Width::Word, true, false), 1),
        step(rax(0x1400), io(0x604, Width::Word, true, false), 1),
        step(rax(!0), io(0x604, Width::Dword, false, false), 1),
        step(None, io(0x3f8, Width::Byte, true, true), 1),
        step(None, io(0x60, Width::Byte, false, true), 1),
        step(None, io(0x60, Width::Odd(3), false, false), 1),
        step(None, io(0xffff, Width::Word, false, false), 1),
    ];
    // The configuration ports, where hv hides the functions that hv-partition's I/O tests hide
    // (`IOMMUS`): a dword OUT to CONFIG_ADDRESS, a word IN from CONFIG_DATA's upper half, a byte
    // OUT to CONFIG_DATA, and string I/O there, which raises #GP.
    let config = vec![
        step(
            rax(0xaaaa_aaaa_8000_1000),
            io(0xcf8, Width::Dword, true, false),
            1,
        ),
        step(
            rax(0xaaaa_aaaa_aaaa_aaaa),
            io(0xcfe, Width::Word, false, false),
            2,
        ),
        step(rax(0x5a), io(0xcfc, Width::Byte, true, false), 1),
        step(None, io(0xcfc, Width::Dword, false, true), 1),
    ];
    let config = Input {
        policies: Policies {
            io: IOMMUS,
            ..policies()
        },
        ..run(ROOT, config)
    };
    // The SMI command port: a byte OUT with parameters in RCX and RDX, whose handler sets CF, a byte
    // IN, whose handler clears it, the S4BIOS request, which hv drops, and string I/O, which raises
    // #GP.
    let smi = vec![
        step(Some([0xf0, 1, 2]), io(0xb2, Width::Byte, true, false), 2),
        Step {
            native: [1, 2, 3, 4],
            taken: false,
            ..step(None, io(0xb2, Width::Byte, false, false), 2)
        },
        step(rax(0xf2), io(0xb2, Width::Byte, true, false), 2),
        step(None, io(0xb2, Width::Byte, true, true), 1),
    ];
    let smi = Input {
        policies: Policies {
            io: Ports {
                smi: Some((0xb2, 0xf2)),
                ..Q35
            },
            ..policies()
        },
        ..run(ROOT, smi)
    };
    // The caller completes an ICR write the same way, single step included.
    let icr = [once(), vec![step(rax(0x4500), msr(0x830, true), 2)]].concat();
    // WRMSRs to IA32_DEBUGCTL under RFLAGS.TF, each stepping by the BTF that it replaces: the one
    // that sets BTF still raises the single-step trap, and the one that clears it raises none.
    let debugctl = vec![
        step(rax(0x2), msr(0x1d9, true), 2),
        step(rax(0), msr(0x1d9, true), 2),
    ];
    vec![
        ("cpuid", run(ROOT, cpuid)),
        ("rip-wraps", run(wrapped, once())),
        ("xsetbv", run(ROOT, xsetbv)),
        ("real-mode", run(real, faults)),
        ("events", run(ROOT, events.collect())),
        ("instructions", run(ROOT, instructions.collect())),
        ("control-registers", run(ROOT, crs)),
        ("msrs", run(ROOT, msrs)),
        ("port-io", run(ROOT, ports)),
        ("port-io-config", config),
        ("smi-commands", smi),
        ("single-step", run(traced, icr)),
        ("single-step-btf", run(branches, once())),
        ("single-step-debugctl", run(stepping, debugctl)),
        ("rf", run(rf, once())),
        ("hlt-active", active),
        ("cr0-real-mode", run(ap, real_to_paging)),
        ("cr0-long-mode", run(trampoline, long_mode)),
        // PG with CR4.PAE but without IA32_EFER.LME, which would switch to PAE paging or keep it,
        // and with LME but without PAE; and PG cleared in 64-bit mode.
        (
            "cr0-pae-paging",
            run(pae.clone(), vec![to_cr0(0, 0x8000_0031)]),
        ),
        (
            "cr0-keep-pae-paging",
            run(
                Start {
                    cr0: 0x8000_0031,
                    ..pae
                },
                vec![to_cr0(0, 0xe000_0031)],
            ),
        ),
        ("cr0-without-pae", run(no_pae, vec![to_cr0(0, 0x8000_0031)])),
        ("cr0-64-bit-mode", run(ROOT, vec![to_cr0(0, 0x33)])),
    ]
}

impl Input {
    /// The bytes that libFuzzer passes for this input.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Encoder::default();
        self.vp.encode(&mut out);
        self.policies.encode(&mut out);
        out.items(&self.steps, Step::encode);
        out.0
    }
}

impl Start {
    fn encode(&self, out: &mut Encoder) {
        for value in [self.rip, self.rflags, self.cr0, self.cr4, self.efer] {
            out.u64(value);
        }
        out.u16(self.cs);
        for value in self.gprs.into_iter().chain([self.debugctl]) {
            out.u64(value);
        }
        out.u8(self.pending);
        out.bool(self.shadow);
        out.bool(self.nmi_blocked);
    }
}

impl Policies {
    fn encode(&self, out: &mut Encoder) {
        self.cpuid.encode(out);
        self.msr.encode(out);
        self.io.encode(out);
        out.u64(self.xcr0);
        out.u64(self.supported);
        for value in self.discovery.as_flattened() {
            out.u32(*value);
        }
        out.bool(self.halt_state);
    }
}

impl Step {
    fn encode(&self, out: &mut Encoder) {
        out.option(&self.operands, |operands, out| {
            for value in operands {
                out.u64(*value);
            }
        });
        match self.kind {
            Kind::Cpuid => out.variant(0, KINDS),
            Kind::Xsetbv => out.variant(1, KINDS),
            Kind::Event(n) => {
                out.variant(2, KINDS);
                out.u8(n);
            }
            Kind::Instruction(n) => {
                out.variant(3, KINDS);
                out.u8(n);
            }
            Kind::Cr { cr, op } => {
                out.variant(4, KINDS);
                out.u8(cr);
                match op {
                    Op::Write(gpr) => {
                        out.variant(0, 4);
                        out.u8(gpr);
                    }
                    Op::Read(gpr) => {
                        out.variant(1, 4);
                        out.u8(gpr);
                    }
                    Op::Clts => out.variant(2, 4),
                    Op::Lmsw(source) => {
                        out.variant(3, 4);
                        out.u16(source);
                    }
                }
            }
            Kind::Msr { msr, write } => {
                out.variant(5, KINDS);
                msr.encode(out);
                out.bool(write);
            }
            Kind::Io {
                port,
                size,
                write,
                string,
                rep,
            } => {
                out.variant(6, KINDS);
                port.encode(out);
                match size {
                    Width::Byte => out.variant(0, 4),
                    Width::Word => out.variant(1, 4),
                    Width::Dword => out.variant(2, 4),
                    Width::Odd(n) => {
                        out.variant(3, 4);
                        out.u8(n);
                    }
                }
                for flag in [write, string, rep] {
                    out.bool(flag);
                }
            }
        }
        out.u8(self.len);
        for value in self.native {
            out.u32(value);
        }
        out.bool(self.taken);
        out.u32(self.input);
    }
}

/// The number of `Kind`'s variants.
const KINDS: u64 = 7;
