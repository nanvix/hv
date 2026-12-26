// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The seed corpus, fuzz/corpus/vmcall/: the scenarios of hv-hypercall's and hv-partition's
//! dispatcher tests, as the root's VMCALLs.
//!
//! [`Input::to_bytes`] gives the bytes that libFuzzer passes for an input ([`Encoder`]). `cargo run
//! --manifest-path fuzz/Cargo.toml --no-default-features --example seeds` writes the corpus, and
//! the tests check that it decodes into these inputs and is up to date.

use hv_abi_verus::diag::StatsScope;
use hv_abi_verus::event::InterruptType;
use hv_abi_verus::event::interrupt_type::{FIXED, NMI};
use hv_abi_verus::hypercall::CallCode as C;
use hv_abi_verus::memory::{Access, GpaPagesHeader};
use hv_abi_verus::partition::create_partition_input::FLAG_APIC;
use hv_abi_verus::policy::cpuid_entry::SUBLEAF_SIGNIFICANT;
use hv_abi_verus::register::register_name::{APIC_BASE, CR8, INITIAL_APIC_ID, RIP};
use hv_abi_verus::vp::state_type::{APIC, XSAVE};
use hv_partition::partition::TSC_OFFSET;

use super::{Answer, Code, Control, Faults, Input, Privilege, Register, Vmcall};
use crate::doubles::vps::HIDDEN_LEAF;
use crate::encode::Encoder;
use crate::partitions::Frame;

/// The frames of the input and output pages, in the root's RAM.
const INPUT: u16 = 0x10;
const OUTPUT: u16 = 0x11;

/// The first child's identifier.
const CHILD: u64 = 1;

/// A property call's second word: the TSC offset's code, and the reserved 32 bits.
const TSC: u64 = TSC_OFFSET as u64;

const READ: u64 = Access::READ.0;
const READ_WRITE: u64 = Access::READ.0 | Access::WRITE.0;
const LARGE: u64 = GpaPagesHeader::LARGE_PAGE;

/// A run with 4 slots, the root's included, and a pool of 16 frames that holds 8 at boot, on a
/// platform without stage B.
fn run(calls: Vec<Vmcall>) -> Input {
    Input {
        slots: 3,
        capacity: 15,
        boot_pool: 8,
        stage_b: false,
        calls,
    }
}

/// Call `code` from ring 0, with the fast flag that its form asks for, and with `reps`: its input
/// page, which starts with `input`, at frame `INPUT`, and its output page at frame `OUTPUT`.
fn call(code: C, reps: Option<(u16, u16)>, input: &[u64]) -> Vmcall {
    Vmcall {
        control: Control::Call {
            code: Code::Class {
                class: (code.0 >> 8) as u8,
                number: (code.0 & 0xff) as u8 - 1,
            },
            flip_fast: false,
            reps,
        },
        rdx: Register::Page(Frame::Ram(INPUT)),
        r8: Register::Page(Frame::Ram(OUTPUT)),
        privilege: Privilege::Kernel,
        input: input.to_vec(),
        deadline: None,
        faults: None,
        answer: Answer::default(),
    }
}

/// A simple call, whose input page starts with `input`.
fn simple(code: C, input: &[u64]) -> Vmcall {
    call(code, None, input)
}

/// A fast call with RDX `rdx` and R8 `r8`.
fn fast(code: C, rdx: u8, r8: u8) -> Vmcall {
    Vmcall {
        rdx: Register::Small(rdx),
        r8: Register::Small(r8),
        ..call(code, None, &[])
    }
}

/// A rep call's reps `start..count`, whose input page starts with `input`.
fn reps(code: C, count: u16, start: u16, input: &[u64]) -> Vmcall {
    call(code, Some((count, start)), input)
}

/// The Stats call's input: `partition`, VP 0, and `scope`.
fn stats(partition: u64, scope: StatsScope) -> Vmcall {
    simple(C::STATS, &[partition, u64::from(scope.0) << 32])
}

/// An input page's 8-byte word that holds two 32-bit fields: `low`, then `high`.
fn pair(low: u32, high: u32) -> u64 {
    u64::from(low) | (u64::from(high) << 32)
}

/// AssertVirtualInterrupt of child `p`: an edge-triggered interrupt of type `kind` to physical
/// destination `dest`, with vector `vector`.
fn virtual_interrupt(p: u64, kind: InterruptType, dest: u64, vector: u32) -> Vmcall {
    simple(
        C::ASSERT_VIRTUAL_INTERRUPT,
        &[p, kind.0.into(), dest, vector.into()],
    )
}

/// `call`, to which the interrupt ports answer `Answer { wake, empty }`.
fn answered(call: Vmcall, wake: u8, empty: bool) -> Vmcall {
    Vmcall {
        answer: Answer { wake, empty },
        ..call
    }
}

/// The seeds, by name.
pub fn seeds() -> Vec<(&'static str, Input)> {
    let create = || simple(C::CREATE_PARTITION, &[]);
    let create_with = |flags: u64| simple(C::CREATE_PARTITION, &[flags]);
    let (ss, rip) = (SUBLEAF_SIGNIFICANT, u64::from(RIP.0));
    let (base, id, cr8) = (
        u64::from(APIC_BASE.0),
        u64::from(INITIAL_APIC_ID.0),
        u64::from(CR8.0),
    );
    let deposit = |frames: &[u64]| {
        let input: Vec<u64> = [0].iter().chain(frames).copied().collect();
        reps(C::DEPOSIT_MEMORY, frames.len() as u16, 0, &input)
    };
    let with_faults = |faults: Faults| Vmcall {
        faults: Some(faults),
        ..deposit(&[0x20, 0x21])
    };
    vec![
        (
            "malformed",
            run(vec![
                Vmcall {
                    control: Control::Raw(u64::from(C::CREATE_PARTITION.0) | 1 << 17),
                    ..create()
                },
                Vmcall {
                    control: Control::Call {
                        code: Code::Class {
                            class: 0,
                            number: 0,
                        },
                        flip_fast: true,
                        reps: None,
                    },
                    ..create()
                },
                call(C::CREATE_PARTITION, Some((1, 0)), &[]),
                reps(C::DEPOSIT_MEMORY, 0, 0, &[0]),
                reps(C::DEPOSIT_MEMORY, 2, 2, &[0, 0x20, 0x21]),
                Vmcall {
                    control: Control::Call {
                        code: Code::Any(0x0006),
                        flip_fast: false,
                        reps: None,
                    },
                    ..create()
                },
                Vmcall {
                    rdx: Register::Any(u64::from(INPUT) << 12 | 8),
                    ..create()
                },
                Vmcall {
                    r8: Register::Page(Frame::Ram(INPUT)),
                    ..create()
                },
                Vmcall {
                    rdx: Register::Page(Frame::Hv(0)),
                    ..create()
                },
                simple(C::CREATE_PARTITION, &[1]),
            ]),
        ),
        (
            "user-mode",
            run(vec![
                Vmcall {
                    privilege: Privilege::Above(2),
                    ..create()
                },
                Vmcall {
                    privilege: Privilege::Above(0),
                    ..fast(C::DISPATCH_VP, 1, 0)
                },
            ]),
        ),
        (
            "dispatch-vp",
            run(vec![create(), fast(C::DISPATCH_VP, 1, 0)]),
        ),
        (
            "lifecycle",
            run(vec![
                create(),
                simple(C::GET_PARTITION_PROPERTY, &[CHILD, TSC]),
                simple(C::SET_PARTITION_PROPERTY, &[CHILD, TSC, 0x1000]),
                simple(C::GET_PARTITION_PROPERTY, &[CHILD, TSC]),
                fast(C::FINALIZE_PARTITION, 1, 0),
                fast(C::DELETE_PARTITION, 1, 0),
                fast(C::DELETE_PARTITION, 1, 0),
            ]),
        ),
        (
            "deposit-withdraw",
            run(vec![
                deposit(&[0x20, 0x21, 0x22]),
                reps(C::WITHDRAW_MEMORY, 2, 0, &[0]),
            ]),
        ),
        (
            "continue",
            run(vec![
                Vmcall {
                    deadline: Some(0),
                    ..deposit(&[0x20, 0x21, 0x22, 0x23])
                },
                Vmcall {
                    deadline: Some(1),
                    ..reps(C::WITHDRAW_MEMORY, 4, 0, &[0])
                },
                reps(C::DEPOSIT_MEMORY, 3, 1, &[0, 0x20, 0x21, 0x22]),
            ]),
        ),
        ("rep-fails", run(vec![deposit(&[0x20, 0x150, 0x21])])),
        (
            "map-query-protect-unmap",
            run(vec![
                create(),
                reps(C::MAP_GPA_PAGES, 2, 0, &[CHILD, 0, READ_WRITE, 0x30, 0x31]),
                reps(C::QUERY_GPA_PAGES, 3, 0, &[CHILD, 0, 0]),
                reps(C::PROTECT_GPA_PAGES, 2, 0, &[CHILD, 0, READ]),
                reps(C::UNMAP_GPA_PAGES, 2, 0, &[CHILD, 0, 0]),
                fast(C::DELETE_PARTITION, 1, 0),
            ]),
        ),
        (
            "large-pages",
            run(vec![
                create(),
                reps(
                    C::MAP_GPA_PAGES,
                    1,
                    0,
                    &[CHILD, 0x200, READ_WRITE | LARGE, 0x400],
                ),
                reps(C::QUERY_GPA_PAGES, 2, 0, &[CHILD, 0x3ff, 0]),
                reps(C::PROTECT_GPA_PAGES, 1, 0, &[CHILD, 0x200, READ | LARGE]),
                reps(C::UNMAP_GPA_PAGES, 1, 0, &[CHILD, 0x200, LARGE]),
            ]),
        ),
        (
            "diagnostics",
            run(vec![
                simple(C::LOG_READ, &[0]),
                simple(C::LOG_READ, &[8]),
                simple(C::LOG_READ, &[0x1000]),
                stats(0, StatsScope::HV),
                stats(0, StatsScope::EXITS),
                stats(0, StatsScope::FRAMES),
                create(),
                stats(CHILD, StatsScope::PARTITION),
                stats(CHILD, StatsScope::VP),
                stats(0, StatsScope(5)),
            ]),
        ),
        (
            "vp-calls",
            run(vec![
                create(),
                // The policy calls, and a hypercall policy that reads its codes from an MSR
                // policy's ranges, which hv has no fast path with hypercalls to take.
                simple(C::SET_MSR_POLICY, &[CHILD, 0]),
                simple(C::SET_HYPERCALL_POLICY, &[CHILD, 0]),
                simple(
                    C::SET_HYPERCALL_POLICY,
                    &[CHILD, 2, pair(0x174, 0x176), pair(0xc000_0080, 0xc000_0080)],
                ),
                // VP 0, with its run page in root frames 30h and 31h.
                simple(C::CREATE_VP, &[CHILD, 0, 0x30, 0x31]),
                // A CPUID entry for a leaf that hv hides, then one for each of leaf 7's first two
                // subleaves.
                simple(
                    C::SET_VP_CPUID,
                    &[CHILD, pair(0, 1), HIDDEN_LEAF.into(), 0, 0, 0],
                ),
                simple(
                    C::SET_VP_CPUID,
                    &[
                        CHILD,
                        pair(0, 2),
                        7,
                        ss.into(),
                        0,
                        0,
                        pair(7, 1),
                        pair(ss, 5),
                        0,
                        0,
                    ],
                ),
                simple(C::ASSERT_INTERRUPT, &[CHILD, pair(0, NMI.0), 0]),
                simple(C::SET_VP_REGISTERS, &[CHILD, pair(0, 1), rip, 0, 0x1000, 0]),
                simple(C::GET_VP_REGISTERS, &[CHILD, pair(0, 1), rip]),
                // GetVpState reports the state's size even without pages to hold it, then writes
                // it to root frame 40h, from which SetVpState takes it back.
                simple(C::GET_VP_STATE, &[CHILD, pair(0, XSAVE.0), 0]),
                simple(C::GET_VP_STATE, &[CHILD, pair(0, XSAVE.0), 1, 0x40]),
                simple(C::SET_VP_STATE, &[CHILD, pair(0, XSAVE.0), 1, 0x40]),
                simple(C::TRANSLATE_GVA, &[CHILD, 0, 0, 5]),
                simple(C::GET_SUPPORTED_CPUID, &[1, 7]),
                stats(CHILD, StatsScope::VP),
                fast(C::DELETE_VP, 1, 0),
                fast(C::DELETE_VP, 1, 0),
            ]),
        ),
        (
            "root-maps-full",
            run(vec![
                with_faults(Faults {
                    ept_full: true,
                    ..Faults::default()
                }),
                with_faults(Faults {
                    iommu_full: true,
                    ..Faults::default()
                }),
                deposit(&[0x20, 0x21]),
            ]),
        ),
        (
            "drain-times-out",
            run(vec![
                with_faults(Faults {
                    drain_times_out: true,
                    ..Faults::default()
                }),
                create(),
            ]),
        ),
        (
            "stage-b",
            Input {
                stage_b: true,
                ..run(vec![
                    deposit(&[0x20, 0x21, 0x22, 0x23]),
                    // Child 1, a stage B one; a reserved flag; child 2, a stage A one.
                    create_with(FLAG_APIC),
                    create_with(FLAG_APIC | 2),
                    create_with(0),
                    // Before child 1 has VPs, no destination names one, which the double counts.
                    virtual_interrupt(CHILD, FIXED, 0, 0x40),
                    // VPs 0 and 1, and VP 1's APIC ID, 5, which only setup takes.
                    simple(C::CREATE_VP, &[CHILD, 0, 0x30, 0x31]),
                    simple(C::CREATE_VP, &[CHILD, 1, 0x32, 0x33]),
                    simple(C::SET_VP_REGISTERS, &[CHILD, pair(1, 1), id, 0, 5, 0]),
                    // VP 0, the BSP, in x2APIC mode, with a task-priority class of 3.
                    simple(
                        C::SET_VP_REGISTERS,
                        &[CHILD, pair(0, 2), base, 0, 0xfee0_0d00, 0, cr8, 0, 3, 0],
                    ),
                    simple(
                        C::GET_VP_REGISTERS,
                        &[CHILD, pair(0, 3), pair(APIC_BASE.0, INITIAL_APIC_ID.0), cr8],
                    ),
                    // VP 0's `APIC` state, to root frame 40h and back.
                    simple(C::GET_VP_STATE, &[CHILD, pair(0, APIC.0), 1, 0x40]),
                    simple(C::SET_VP_STATE, &[CHILD, pair(0, APIC.0), 1, 0x40]),
                    simple(C::ASSERT_INTERRUPT, &[CHILD, pair(0, FIXED.0), 0x30]),
                    simple(C::ASSERT_INTERRUPT, &[CHILD, pair(0, NMI.0), 0]),
                    // A leaf 1 entry for every subleaf with CPUID.01H:ECX's TSC-deadline mode,
                    // which only a stage B child takes.
                    simple(
                        C::SET_VP_CPUID,
                        &[CHILD, pair(0, 1), 1, 0, pair(0, 1 << 24), 0],
                    ),
                    // Interrupts to VP 1's APIC ID, which wakes it: the ports' setup delivery, then
                    // their scan.
                    answered(virtual_interrupt(CHILD, FIXED, 5, 0x40), 0b10, false),
                    answered(virtual_interrupt(CHILD, NMI, 5, 0), 0b10, false),
                    fast(C::FINALIZE_PARTITION, 1, 0),
                    answered(virtual_interrupt(CHILD, FIXED, 5, 0x41), 0b10, false),
                    simple(C::GET_VP_REGISTERS, &[CHILD, pair(1, 1), id]),
                    stats(CHILD, StatsScope::PARTITION),
                    // Child 2 has no stage B.
                    virtual_interrupt(2, FIXED, 0, 0x40),
                    fast(C::DELETE_VP, 1, 0),
                    fast(C::DELETE_VP, 1, 1),
                    fast(C::DELETE_PARTITION, 1, 0),
                ])
            },
        ),
        (
            "stage-a-refuses-the-flag",
            run(vec![
                create_with(FLAG_APIC),
                create_with(0),
                // Child 1 has no stage B.
                virtual_interrupt(CHILD, FIXED, 0, 0x40),
            ]),
        ),
        (
            "port-answers",
            Input {
                stage_b: true,
                ..run(vec![
                    deposit(&[0x20, 0x21, 0x22, 0x23, 0x24, 0x25]),
                    create_with(FLAG_APIC),
                    // Before child 1 has VPs, the destination names none of them, whatever the
                    // answer, and the double counts it.
                    answered(virtual_interrupt(CHILD, FIXED, 0, 0x40), 0xff, false),
                    // VPs 0, 1, and 200, whose bit in the wake set is in its 26th byte.
                    simple(C::CREATE_VP, &[CHILD, 0, 0x30, 0x31]),
                    simple(C::CREATE_VP, &[CHILD, 1, 0x32, 0x33]),
                    simple(C::CREATE_VP, &[CHILD, 200, 0x34, 0x35]),
                    // In setup: VPs 0 and 200 wake; none wakes, of those that the destination
                    // names; the destination names none, which the double counts; and VP 1
                    // wakes, so the destination names it.
                    answered(virtual_interrupt(CHILD, FIXED, 0, 0x40), 0b101, false),
                    answered(virtual_interrupt(CHILD, FIXED, 0, 0x41), 0, false),
                    answered(virtual_interrupt(CHILD, NMI, 0, 0), 0, true),
                    answered(virtual_interrupt(CHILD, FIXED, 1, 0x42), 0b10, true),
                    stats(CHILD, StatsScope::PARTITION),
                    fast(C::FINALIZE_PARTITION, 1, 0),
                    // Finalized: every VP wakes; then the destination names none, which the
                    // double doesn't count for a finalized child.
                    answered(virtual_interrupt(CHILD, FIXED, 0, 0x43), 0b111, false),
                    answered(virtual_interrupt(CHILD, FIXED, 7, 0x44), 0, true),
                    stats(CHILD, StatsScope::PARTITION),
                ])
            },
        ),
    ]
}

impl Input {
    /// The bytes that libFuzzer passes for this input.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Encoder::default();
        out.u8(self.slots);
        out.u8(self.capacity);
        out.u8(self.boot_pool);
        out.bool(self.stage_b);
        out.items(&self.calls, Vmcall::encode);
        out.0
    }
}

impl Vmcall {
    fn encode(&self, out: &mut Encoder) {
        self.control.encode(out);
        self.rdx.encode(out);
        self.r8.encode(out);
        self.privilege.encode(out);
        out.items(&self.input, |word, out| out.u64(*word));
        out.option(&self.deadline, |at, out| out.u8(*at));
        out.option(&self.faults, Faults::encode);
        out.u8(self.answer.wake);
        out.bool(self.answer.empty);
    }
}

impl Control {
    fn encode(&self, out: &mut Encoder) {
        match self {
            Control::Call {
                code,
                flip_fast,
                reps,
            } => {
                out.variant(0, 2);
                code.encode(out);
                out.bool(*flip_fast);
                out.option(reps, |(count, start), out| {
                    out.u16(*count);
                    out.u16(*start);
                });
            }
            Control::Raw(rcx) => {
                out.variant(1, 2);
                out.u64(*rcx);
            }
        }
    }
}

impl Code {
    fn encode(&self, out: &mut Encoder) {
        match self {
            Code::Class { class, number } => {
                out.variant(0, 2);
                out.u8(*class);
                out.u8(*number);
            }
            Code::Any(code) => {
                out.variant(1, 2);
                out.u16(*code);
            }
        }
    }
}

impl Register {
    fn encode(&self, out: &mut Encoder) {
        match self {
            Register::Page(frame) => {
                out.variant(0, 3);
                frame.encode(out);
            }
            Register::Small(value) => {
                out.variant(1, 3);
                out.u8(*value);
            }
            Register::Any(value) => {
                out.variant(2, 3);
                out.u64(*value);
            }
        }
    }
}

impl Privilege {
    fn encode(&self, out: &mut Encoder) {
        match self {
            Privilege::Kernel => out.variant(0, 2),
            Privilege::Above(n) => {
                out.variant(1, 2);
                out.u8(*n);
            }
        }
    }
}

impl Faults {
    fn encode(&self, out: &mut Encoder) {
        out.bool(self.ept_full);
        out.bool(self.iommu_full);
        out.bool(self.drain_times_out);
    }
}
