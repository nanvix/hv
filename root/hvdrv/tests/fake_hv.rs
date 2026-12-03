// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A fake hv, which replaces `cpu.rs` in hvdrv's test build (`--cfg hvdrv_fake`), so that the
//! user-space test can drive `/dev/hv` on a root without hv (docs/hvdrv.md, "Testing"). Its
//! discovery leaves describe an hv v0 with the values below, and it answers the calls that hvdrv
//! makes as hv's ABI says (docs/abi.md), with small fixed capacities.

pub(crate) use core::arch::x86_64::CpuidResult;

use core::{
    cell::UnsafeCell,
    hint,
    sync::atomic::{AtomicBool, Ordering},
};

use kernel::bindings;

use crate::hv_abi::{
    diag::{HvStats, LogReadHeader, LogReadInput, StatsInput, StatsScope},
    discovery::{
        LEAF_LIMITS, LEAF_MAX, LEAF_PRIVILEGES, LEAF_TSC_FREQUENCY, LEAF_VENDOR, Privileges,
        SIGNATURE,
    },
    hypercall::{CallCode, Control, Status},
    partition::{
        CreatePartitionInput, CreatePartitionOutput, GetPropertyInput, PartitionId, Property,
        PropertyOutput, SetPropertyInput,
    },
};

/// The most VPs that a partition can have.
const MAX_VPS: u32 = 8;
/// The width of a child's guest-physical addresses, in bits.
const GPA_WIDTH: u32 = 40;
/// The TSC's frequency, in Hz: 1 GHz.
const TSC_FREQUENCY: u32 = 1_000_000_000;
/// The most partitions that the fake hv holds at once, the root's included.
const MAX_PARTITIONS: u32 = 9;
/// The children that its table holds: one more fails with `NO_RESOURCES`.
const PARTITIONS: usize = MAX_PARTITIONS as usize - 1;
/// The fake hv's log.
const LOG: &[u8] = b"fake hv\n";

/// The fake hv's answer to CPUID for `leaf`: its discovery leaves, and zeros elsewhere.
pub(crate) fn cpuid(leaf: u32) -> CpuidResult {
    let [ebx, ecx, edx] = SIGNATURE;
    let (eax, ebx, ecx, edx) = match leaf {
        LEAF_VENDOR => (LEAF_MAX, ebx, ecx, edx),
        LEAF_PRIVILEGES => (Privileges::ROOT.0, 0, 0, 0),
        LEAF_LIMITS => (MAX_VPS, GPA_WIDTH, MAX_PARTITIONS, 0),
        LEAF_TSC_FREQUENCY => (TSC_FREQUENCY, 0, 0, 0),
        _ => (0, 0, 0, 0),
    };
    CpuidResult { eax, ebx, ecx, edx }
}

/// The fake hv's answer to a hypercall, as `cpu::hypercall`'s.
///
/// # Safety
///
/// As for `cpu::hypercall`.
pub(crate) unsafe fn hypercall(control: u64, input: u64, output: u64) -> (u64, u64, u64) {
    let control = Control(control);
    let status = HV.with(|hv| match control.code() {
        CallCode::CREATE_PARTITION => {
            // SAFETY: The caller vouches for the input page.
            let request: CreatePartitionInput = unsafe { read(input) };
            let free = hv.partitions.iter_mut().find(|slot| slot.id == 0);
            match (request.flags, free) {
                (0, Some(slot)) => {
                    *slot = Partition {
                        id: hv.next_id,
                        ..Partition::FREE
                    };
                    hv.next_id += 1;
                    let reply = CreatePartitionOutput {
                        partition: PartitionId(slot.id),
                    };
                    // SAFETY: The caller vouches for the output page.
                    unsafe { write(output, reply) };
                    Status::SUCCESS
                }
                (0, None) => Status::NO_RESOURCES,
                _ => Status::INVALID_PARAMETER,
            }
        }
        CallCode::DELETE_PARTITION => match hv.partition(input) {
            Some(slot) => {
                *slot = Partition::FREE;
                Status::SUCCESS
            }
            None => Status::INVALID_PARTITION_ID,
        },
        CallCode::FINALIZE_PARTITION => match hv.partition(input) {
            Some(slot) if slot.finalized => Status::INVALID_PARTITION_STATE,
            Some(slot) => {
                slot.finalized = true;
                Status::SUCCESS
            }
            None => Status::INVALID_PARTITION_ID,
        },
        CallCode::GET_PARTITION_PROPERTY => {
            // SAFETY: The caller vouches for the input page.
            let request: GetPropertyInput = unsafe { read(input) };
            let value = match request.partition {
                PartitionId::ROOT => Some(0),
                id => hv.partition(id.0).map(|slot| slot.tsc_offset),
            };
            match (request.reserved, request.property, value) {
                (1.., ..) => Status::INVALID_PARAMETER,
                (_, _, None) => Status::INVALID_PARTITION_ID,
                (_, Property::TSC_OFFSET, Some(value)) => {
                    // SAFETY: The caller vouches for the output page.
                    unsafe { write(output, PropertyOutput { value }) };
                    Status::SUCCESS
                }
                _ => Status::UNKNOWN_PROPERTY,
            }
        }
        CallCode::SET_PARTITION_PROPERTY => {
            // SAFETY: The caller vouches for the input page.
            let request: SetPropertyInput = unsafe { read(input) };
            match (request.reserved, hv.partition(request.partition.0)) {
                (1.., _) => Status::INVALID_PARAMETER,
                (_, None) => Status::INVALID_PARTITION_ID,
                (_, Some(slot)) if slot.finalized => Status::INVALID_PARTITION_STATE,
                (_, Some(slot)) if request.property == Property::TSC_OFFSET => {
                    slot.tsc_offset = request.value;
                    Status::SUCCESS
                }
                _ => Status::UNKNOWN_PROPERTY,
            }
        }
        CallCode::LOG_READ => {
            // SAFETY: The caller vouches for the input page.
            let request: LogReadInput = unsafe { read(input) };
            let text = LOG.get(request.position as usize..).unwrap_or_default();
            let header = LogReadHeader {
                next: LOG.len() as u64,
                lost: 0,
                length: text.len() as u32,
                reserved: 0,
            };
            // SAFETY: The caller vouches for the output page, which has room for the log.
            unsafe {
                write(output, header);
                let bytes = virt(output).add(size_of::<LogReadHeader>());
                bytes.copy_from_nonoverlapping(text.as_ptr(), text.len());
            }
            Status::SUCCESS
        }
        CallCode::STATS => {
            // SAFETY: The caller vouches for the input page.
            let request: StatsInput = unsafe { read(input) };
            match (request.scope, request.partition, request.vp.0) {
                (StatsScope::HV, PartitionId::ROOT, 0) => {
                    let partitions = hv.partitions.iter().filter(|slot| slot.id != 0).count();
                    let stats = HvStats {
                        partitions: partitions as u64,
                        log_bytes: LOG.len() as u64,
                        ..HvStats::default()
                    };
                    // SAFETY: The caller vouches for the output page.
                    unsafe { write(output, stats) };
                    Status::SUCCESS
                }
                _ => Status::INVALID_PARAMETER,
            }
        }
        _ => Status::INVALID_HYPERCALL_CODE,
    });
    (status.0.into(), input, output)
}

/// A child partition of the fake hv's.
#[derive(Clone, Copy)]
struct Partition {
    /// Its ID, or zero for a free slot.
    id: u64,
    finalized: bool,
    tsc_offset: u64,
}

impl Partition {
    const FREE: Self = Self {
        id: 0,
        finalized: false,
        tsc_offset: 0,
    };
}

struct State {
    partitions: [Partition; PARTITIONS],
    next_id: u64,
}

impl State {
    fn partition(&mut self, id: u64) -> Option<&mut Partition> {
        self.partitions
            .iter_mut()
            .find(|slot| id != 0 && slot.id == id)
    }
}

/// The fake hv, behind a spinlock: hvdrv calls it from any CPU, but never from an interrupt.
struct Hv {
    locked: AtomicBool,
    state: UnsafeCell<State>,
}

// SAFETY: Only the holder of `locked` accesses `state`.
unsafe impl Sync for Hv {}

impl Hv {
    fn with<R>(&self, f: impl FnOnce(&mut State) -> R) -> R {
        while (self.locked)
            .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            hint::spin_loop();
        }
        // SAFETY: This holds `locked`.
        let result = f(unsafe { &mut *self.state.get() });
        self.locked.store(false, Ordering::Release);
        result
    }
}

static HV: Hv = Hv {
    locked: AtomicBool::new(false),
    state: UnsafeCell::new(State {
        partitions: [Partition::FREE; PARTITIONS],
        next_id: 1,
    }),
};

/// The kernel's mapping of the root RAM at guest-physical address `gpa`: for the root, that's the
/// physical address, which the kernel's direct map maps from `page_offset_base` on.
fn virt(gpa: u64) -> *mut u8 {
    // SAFETY: The kernel sets `page_offset_base` before modules load, and never changes it.
    let base = unsafe { bindings::page_offset_base };
    (base + gpa as usize) as *mut u8
}

/// Reads a `T` at guest-physical address `gpa`.
///
/// # Safety
///
/// `gpa` must be root RAM that holds a `T`.
unsafe fn read<T: Copy>(gpa: u64) -> T {
    // SAFETY: The caller vouches for the memory.
    unsafe { virt(gpa).cast::<T>().read_unaligned() }
}

/// Writes `value` at guest-physical address `gpa`.
///
/// # Safety
///
/// `gpa` must be root RAM with room for a `T`, which nothing else uses.
unsafe fn write<T>(gpa: u64, value: T) {
    // SAFETY: The caller vouches for the memory.
    unsafe { virt(gpa).cast::<T>().write_unaligned(value) }
}
