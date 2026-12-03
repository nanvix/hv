// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The seed corpus, fuzz/corpus/hypercalls/: the scenarios of hv-partition's tests, as inputs.
//!
//! [`Input::to_bytes`] gives the bytes that libFuzzer passes for an input: the inverse of the
//! decoding that `arbitrary` 1.5 derives, where an integer is its little-endian bytes, a `bool`
//! its low bit, an enum's variant the `u32` that scales to the variant's index, and a `Vec` its
//! elements, each after a `true`, then a `false`. `cargo run --manifest-path fuzz/Cargo.toml
//! --no-default-features --example seeds` writes the corpus, and the tests check that it decodes
//! into these inputs and is up to date.

use super::{Call, Frame, Gfn, Input, Partition, Property, Rep};

const ROOT: Partition = Partition::Slot(0);
const READ: u8 = 1;
const WRITE: u8 = 2;
const EXECUTE: u8 = 4;
const READ_WRITE: u8 = READ | WRITE;
const READ_EXECUTE: u8 = READ | EXECUTE;
const ALL: u8 = READ | WRITE | EXECUTE;

/// The `n`th child, in the order that creation hands out the slots.
fn child(n: u8) -> Partition {
    Partition::Slot(n)
}

/// A run with 4 slots, the root's included, and a pool of 16 frames that holds 8 at boot.
fn run(calls: Vec<Call>) -> Input {
    Input {
        slots: 3,
        capacity: 15,
        boot_pool: 8,
        calls,
    }
}

fn reps(reps: Vec<Rep>) -> Call {
    Call::Reps {
        reps,
        drain_times_out: false,
    }
}

/// The root's RAM frame `frame`, below 0x100 or from 0x400 on.
fn ram(frame: u16) -> Frame {
    match frame.checked_sub(0x400) {
        Some(high) => Frame::Ram(0x100 + high),
        None => Frame::Ram(frame),
    }
}

fn map(p: Partition, gfn: u16, frame: u16, rights: u8) -> Rep {
    Rep::MapGpaPages {
        p,
        gfn: Gfn::Low(gfn),
        frame: ram(frame),
        rights,
        large: false,
    }
}

fn unmap(p: Partition, gfn: u16) -> Rep {
    Rep::UnmapGpaPages {
        p,
        gfn: Gfn::Low(gfn),
        large: false,
    }
}

fn protect(p: Partition, gfn: u16, rights: u8) -> Rep {
    Rep::ProtectGpaPages {
        p,
        gfn: Gfn::Low(gfn),
        rights,
        large: false,
    }
}

fn map_large(p: Partition, gfn: Gfn, frame: Frame, rights: u8) -> Rep {
    Rep::MapGpaPages {
        p,
        gfn,
        frame,
        rights,
        large: true,
    }
}

/// Maps the large page of child `p` from guest frame 0x200 on to frames 0x400..0x600, as
/// hv-partition's tests do.
fn large_page(p: Partition) -> Rep {
    map_large(p, Gfn::Run(1), Frame::Large(2), READ_WRITE)
}

fn unmap_large(p: Partition, gfn: Gfn) -> Rep {
    Rep::UnmapGpaPages {
        p,
        gfn,
        large: true,
    }
}

fn protect_large(p: Partition, gfn: Gfn, rights: u8) -> Rep {
    Rep::ProtectGpaPages {
        p,
        gfn,
        rights,
        large: true,
    }
}

fn deposit(frame: u16) -> Rep {
    Rep::DepositMemory { frame: ram(frame) }
}

fn set(p: Partition, value: u64) -> Call {
    Call::SetPartitionProperty {
        p,
        property: Property::TscOffset,
        value,
    }
}

fn get(p: Partition, property: Property) -> Call {
    Call::GetPartitionProperty { p, property }
}

/// From now on, the root's EPT fails its hides and splits if `ept`, and its IOMMU domain its hides
/// if `iommu`.
fn full(ept: bool, iommu: bool) -> Call {
    Call::RootMapsFull { ept, iommu }
}

/// The root writes MTRR value `mtrrs`, whose memory types cut a large page if `splits`.
fn retype(mtrrs: u8, splits: bool) -> Call {
    Call::RetypeRoot { mtrrs, splits }
}

/// The seeds, each with its file name.
pub fn seeds() -> Vec<(&'static str, Input)> {
    use Call::{CreatePartition, DeletePartition, FinalizePartition, QueryGpaPages, RootRam};
    let c1 = child(1);
    let c2 = child(2);
    vec![
        (
            "lifecycle",
            run(vec![
                CreatePartition,
                set(c1, 0x1000),
                get(c1, Property::TscOffset),
                FinalizePartition { p: c1 },
                set(c1, 5),
                FinalizePartition { p: c1 },
                get(c1, Property::Any(2)),
                DeletePartition { p: c1 },
            ]),
        ),
        (
            "full-table",
            Input {
                slots: 1,
                ..run(vec![
                    CreatePartition,
                    CreatePartition,
                    DeletePartition { p: c1 },
                    CreatePartition,
                ])
            },
        ),
        (
            "root-and-missing",
            run(vec![
                CreatePartition,
                set(ROOT, 1),
                FinalizePartition { p: ROOT },
                DeletePartition { p: ROOT },
                FinalizePartition { p: child(5) },
                DeletePartition { p: child(5) },
                QueryGpaPages {
                    p: ROOT,
                    gfn: Gfn::Low(0x10),
                },
                QueryGpaPages {
                    p: child(5),
                    gfn: Gfn::Low(0),
                },
                get(Partition::Any(u64::MAX), Property::TscOffset),
                reps(vec![
                    map(ROOT, 0, 0x10, READ_WRITE),
                    map(child(5), 0, 0x10, READ_WRITE),
                ]),
            ]),
        ),
        (
            "map-protect-unmap",
            run(vec![
                CreatePartition,
                reps(vec![
                    map(c1, 0x10, 0x10, READ_WRITE),
                    map(c1, 0x11, 0x11, ALL),
                ]),
                QueryGpaPages {
                    p: c1,
                    gfn: Gfn::Low(0x10),
                },
                reps(vec![protect(c1, 0x10, READ)]),
                reps(vec![unmap(c1, 0x10), unmap(c1, 0x11), unmap(c1, 0x12)]),
                DeletePartition { p: c1 },
            ]),
        ),
        (
            "pending-invalidation",
            run(vec![
                CreatePartition,
                CreatePartition,
                reps(vec![map(c1, 0x20, 0x20, READ_WRITE)]),
                reps(vec![
                    protect(c1, 0x20, READ),
                    map(c2, 0x20, 0x21, READ_WRITE),
                ]),
                reps(vec![unmap(c1, 0x20), unmap(c2, 0x20)]),
            ]),
        ),
        (
            "map-refusals",
            run(vec![
                CreatePartition,
                reps(vec![
                    map(c1, 0x10, 0x10, WRITE),
                    Rep::MapGpaPages {
                        p: c1,
                        gfn: Gfn::Top(0),
                        frame: ram(0x10),
                        rights: READ_WRITE,
                        large: false,
                    },
                    Rep::MapGpaPages {
                        p: c1,
                        gfn: Gfn::Low(0x10),
                        frame: Frame::Hv(0),
                        rights: READ_WRITE,
                        large: false,
                    },
                    Rep::MapGpaPages {
                        p: c1,
                        gfn: Gfn::Low(0x11),
                        frame: Frame::Any(u64::MAX),
                        rights: READ_WRITE,
                        large: false,
                    },
                    map(c1, 0x12, 0x80, READ_WRITE),
                    protect(c1, 0x13, READ),
                ]),
                CreatePartition,
                reps(vec![
                    map(c1, 0x14, 0x30, READ_WRITE),
                    map(c2, 0x14, 0x30, READ_WRITE),
                    map(c1, 0x15, 0x30, READ_WRITE),
                ]),
            ]),
        ),
        (
            "delete-while-mapped",
            run(vec![
                CreatePartition,
                reps(vec![map(c1, 0x40, 0x40, READ_WRITE)]),
                DeletePartition { p: c1 },
                reps(vec![unmap(c1, 0x40)]),
                DeletePartition { p: c1 },
            ]),
        ),
        (
            "deposit-withdraw",
            run(vec![
                reps(vec![deposit(0x20), deposit(0x21), deposit(0x22)]),
                CreatePartition,
                reps(vec![map(c1, 0x10, 0x23, READ_WRITE)]),
                reps(vec![
                    deposit(0x23),
                    Rep::DepositMemory {
                        frame: Frame::Hv(0),
                    },
                    deposit(0x20),
                ]),
                reps(vec![Rep::WithdrawMemory; 12]),
                RootRam { frame: ram(0x20) },
                RootRam { frame: ram(0x23) },
                RootRam { frame: ram(0x80) },
            ]),
        ),
        (
            "no-table-for-a-split",
            run(vec![
                full(true, false),
                reps(vec![deposit(0x30)]),
                RootRam { frame: ram(0x30) },
                full(false, true),
                reps(vec![deposit(0x30)]),
                RootRam { frame: ram(0x30) },
                full(false, false),
                reps(vec![deposit(0x30)]),
                RootRam { frame: ram(0x30) },
                reps(vec![Rep::WithdrawMemory]),
                RootRam { frame: ram(0x30) },
            ]),
        ),
        (
            "drain-times-out",
            run(vec![
                Call::Reps {
                    reps: vec![deposit(0x30)],
                    drain_times_out: true,
                },
                CreatePartition,
            ]),
        ),
        (
            "large-map-protect-unmap",
            run(vec![
                CreatePartition,
                CreatePartition,
                reps(vec![large_page(c1)]),
                QueryGpaPages {
                    p: c1,
                    gfn: Gfn::Low(0x3ff),
                },
                reps(vec![protect_large(c1, Gfn::Run(1), READ_EXECUTE)]),
                reps(vec![unmap(c1, 0x200), protect(c1, 0x201, READ)]),
                reps(vec![unmap_large(c1, Gfn::Run(1))]),
                DeletePartition { p: c1 },
            ]),
        ),
        (
            "large-map-refusals",
            run(vec![
                CreatePartition,
                CreatePartition,
                reps(vec![
                    map_large(c1, Gfn::Low(0x201), Frame::Large(2), READ_WRITE),
                    map_large(c1, Gfn::Run(1), ram(0x401), READ_WRITE),
                    map_large(c1, Gfn::Top(0), Frame::Large(2), READ_WRITE),
                    map_large(c1, Gfn::Run(1), Frame::Large(2), EXECUTE),
                    map_large(child(3), Gfn::Run(1), Frame::Large(2), READ_WRITE),
                ]),
                reps(vec![
                    map(c1, 0x3ff, 0x20, READ_WRITE),
                    large_page(c1),
                    map(c2, 0x10, 0x5ff, READ_WRITE),
                    map_large(c1, Gfn::Run(2), Frame::Large(2), READ_WRITE),
                ]),
                reps(vec![
                    map_large(c1, Gfn::Run(2), Frame::Large(0), READ_WRITE),
                    map_large(c1, Gfn::Run(2), Frame::Large(1), READ_WRITE),
                    map_large(c1, Gfn::Run(2), Frame::Any(0x800), READ_WRITE),
                    map_large(c1, Gfn::Run(2), Frame::Any(1 << 24), READ_WRITE),
                    map_large(c1, Gfn::Run(2), Frame::Any(u64::MAX - 0x1ff), READ_WRITE),
                ]),
            ]),
        ),
        (
            "large-map-needs-the-pool",
            Input {
                boot_pool: 1,
                ..run(vec![
                    CreatePartition,
                    reps(vec![large_page(c1)]),
                    reps(vec![deposit(0x20), large_page(c1)]),
                ])
            },
        ),
        (
            "large-protect-refusals",
            run(vec![
                CreatePartition,
                CreatePartition,
                reps(vec![large_page(c1), map(c1, 0x400, 0x20, READ_WRITE)]),
                reps(vec![
                    protect_large(c1, Gfn::Low(0x201), READ_EXECUTE),
                    protect_large(c1, Gfn::Low(0x3ff), READ_EXECUTE),
                    protect_large(c1, Gfn::Run(2), READ_EXECUTE),
                    protect_large(c1, Gfn::Run(3), READ_EXECUTE),
                    protect_large(c1, Gfn::Run(1), EXECUTE),
                    protect_large(child(3), Gfn::Run(1), READ_EXECUTE),
                ]),
            ]),
        ),
        (
            "large-unmap-of-4k-pages",
            run(vec![
                CreatePartition,
                CreatePartition,
                reps(vec![
                    map(c1, 0x200, 0x20, READ_WRITE),
                    map(c1, 0x3ff, 0x21, READ_WRITE),
                    map(c1, 0x400, 0x22, READ_WRITE),
                ]),
                reps(vec![unmap_large(c1, Gfn::Run(1))]),
                reps(vec![
                    unmap_large(c1, Gfn::Run(1)),
                    unmap_large(c1, Gfn::Any(0xffff_ffff_ffff_fe00)),
                    unmap_large(c1, Gfn::Low(0x401)),
                    unmap_large(child(3), Gfn::Run(2)),
                ]),
                QueryGpaPages {
                    p: c1,
                    gfn: Gfn::Run(2),
                },
            ]),
        ),
        (
            "retype-root",
            run(vec![
                CreatePartition,
                retype(0, false),
                retype(7, true),
                full(true, false),
                retype(9, true),
                retype(9, false),
                full(false, false),
                retype(9, true),
            ]),
        ),
        (
            "retype-after-a-failed-deposit",
            Input {
                boot_pool: 1,
                ..run(vec![
                    CreatePartition,
                    full(true, false),
                    reps(vec![deposit(0x400)]),
                    full(false, false),
                    retype(7, false),
                    RootRam { frame: ram(0x400) },
                ])
            },
        ),
        (
            "root-ram",
            run(vec![
                CreatePartition,
                reps(vec![map(c1, 0x10, 0x30, READ_WRITE)]),
                RootRam { frame: ram(0x30) },
                RootRam { frame: ram(0x31) },
                RootRam { frame: ram(0x80) },
                RootRam { frame: ram(0x7ff) },
                RootRam {
                    frame: Frame::Hv(0),
                },
                RootRam {
                    frame: Frame::Large(1),
                },
                RootRam {
                    frame: Frame::Any(1 << 24),
                },
                RootRam {
                    frame: Frame::Any(u64::MAX),
                },
            ]),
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
        out.items(&self.calls, Call::encode);
        out.0
    }
}

impl Call {
    const VARIANTS: u64 = 10;

    fn encode(&self, out: &mut Encoder) {
        let variant = |out: &mut Encoder, index| out.variant(index, Self::VARIANTS);
        match self {
            Call::CreatePartition => variant(out, 0),
            Call::GetPartitionProperty { p, property } => {
                variant(out, 1);
                p.encode(out);
                property.encode(out);
            }
            Call::SetPartitionProperty { p, property, value } => {
                variant(out, 2);
                p.encode(out);
                property.encode(out);
                out.u64(*value);
            }
            Call::FinalizePartition { p } => {
                variant(out, 3);
                p.encode(out);
            }
            Call::DeletePartition { p } => {
                variant(out, 4);
                p.encode(out);
            }
            Call::QueryGpaPages { p, gfn } => {
                variant(out, 5);
                p.encode(out);
                gfn.encode(out);
            }
            Call::Reps {
                reps,
                drain_times_out,
            } => {
                variant(out, 6);
                out.items(reps, Rep::encode);
                out.bool(*drain_times_out);
            }
            Call::RootMapsFull { ept, iommu } => {
                variant(out, 7);
                out.bool(*ept);
                out.bool(*iommu);
            }
            Call::RootRam { frame } => {
                variant(out, 8);
                frame.encode(out);
            }
            Call::RetypeRoot { mtrrs, splits } => {
                variant(out, 9);
                out.u8(*mtrrs);
                out.bool(*splits);
            }
        }
    }
}

impl Rep {
    const VARIANTS: u64 = 5;

    fn encode(&self, out: &mut Encoder) {
        let variant = |out: &mut Encoder, index| out.variant(index, Self::VARIANTS);
        match self {
            Rep::MapGpaPages {
                p,
                gfn,
                frame,
                rights,
                large,
            } => {
                variant(out, 0);
                p.encode(out);
                gfn.encode(out);
                frame.encode(out);
                out.u8(*rights);
                out.bool(*large);
            }
            Rep::UnmapGpaPages { p, gfn, large } => {
                variant(out, 1);
                p.encode(out);
                gfn.encode(out);
                out.bool(*large);
            }
            Rep::ProtectGpaPages {
                p,
                gfn,
                rights,
                large,
            } => {
                variant(out, 2);
                p.encode(out);
                gfn.encode(out);
                out.u8(*rights);
                out.bool(*large);
            }
            Rep::DepositMemory { frame } => {
                variant(out, 3);
                frame.encode(out);
            }
            Rep::WithdrawMemory => variant(out, 4),
        }
    }
}

impl Partition {
    fn encode(&self, out: &mut Encoder) {
        match self {
            Partition::Slot(slot) => {
                out.variant(0, 2);
                out.u8(*slot);
            }
            Partition::Any(id) => {
                out.variant(1, 2);
                out.u64(*id);
            }
        }
    }
}

impl Property {
    fn encode(&self, out: &mut Encoder) {
        match self {
            Property::TscOffset => out.variant(0, 2),
            Property::Any(code) => {
                out.variant(1, 2);
                out.u32(*code);
            }
        }
    }
}

impl Gfn {
    fn encode(&self, out: &mut Encoder) {
        match self {
            Gfn::Low(gfn) => {
                out.variant(0, 4);
                out.u16(*gfn);
            }
            Gfn::Run(run) => {
                out.variant(1, 4);
                out.u8(*run);
            }
            Gfn::Top(offset) => {
                out.variant(2, 4);
                out.0.extend(offset.to_le_bytes());
            }
            Gfn::Any(gfn) => {
                out.variant(3, 4);
                out.u64(*gfn);
            }
        }
    }
}

impl Frame {
    fn encode(&self, out: &mut Encoder) {
        match self {
            Frame::Ram(frame) => {
                out.variant(0, 4);
                out.u16(*frame);
            }
            Frame::Hv(frame) => {
                out.variant(1, 4);
                out.u8(*frame);
            }
            Frame::Large(page) => {
                out.variant(2, 4);
                out.u8(*page);
            }
            Frame::Any(frame) => {
                out.variant(3, 4);
                out.u64(*frame);
            }
        }
    }
}

/// The bytes that `arbitrary`'s derived decoding reads back as what was written.
#[derive(Default)]
struct Encoder(Vec<u8>);

impl Encoder {
    fn u8(&mut self, value: u8) {
        self.0.push(value);
    }

    fn u16(&mut self, value: u16) {
        self.0.extend(value.to_le_bytes());
    }

    fn u32(&mut self, value: u32) {
        self.0.extend(value.to_le_bytes());
    }

    fn u64(&mut self, value: u64) {
        self.0.extend(value.to_le_bytes());
    }

    fn bool(&mut self, value: bool) {
        self.u8(u8::from(value));
    }

    /// Variant `index` of an enum of `count` variants: the least `u32` that the derived decoding
    /// scales to it, `(u32 * count) >> 32`.
    fn variant(&mut self, index: u64, count: u64) {
        let value = (index << 32).div_ceil(count);
        self.u32(u32::try_from(value).expect("a variant's index is below the count"));
    }

    /// `items`, each after a `true`, then a `false`.
    fn items<T>(&mut self, items: &[T], encode: impl Fn(&T, &mut Self)) {
        for item in items {
            self.bool(true);
            encode(item, self);
        }
        self.bool(false);
    }
}
