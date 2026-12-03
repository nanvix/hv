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
    hypercall::{CallCode, CallResult, Control, Status},
    memory::{DEPOSIT_MAX_REPS, DepositHeader, WITHDRAW_MAX_REPS, WithdrawHeader},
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
const MAX_PARTITIONS: u32 = PARTITIONS as u32 + 1;
/// The most children that the fake hv holds at once, whose metadata fills its pool. Beyond them,
/// `CreatePartition` fails with `NO_RESOURCES`.
const PARTITIONS: usize = POOL_FRAMES / PARTITION_FRAMES;
/// The most frames that the fake hv's pool holds: a deposit beyond them fails with
/// `INSUFFICIENT_MEMORY`.
const POOL_FRAMES: usize = 128;
/// The pool frames that a partition's metadata takes.
const PARTITION_FRAMES: usize = 16;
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
    let mut reps = 0;
    let status = HV.with(|hv| match control.code() {
        CallCode::CREATE_PARTITION => {
            // SAFETY: The caller vouches for the input page.
            let request: CreatePartitionInput = unsafe { read(input) };
            let free = hv.partitions.iter_mut().find(|slot| slot.id == 0);
            match (request.flags, free) {
                (0, Some(slot)) if hv.pool.free() >= PARTITION_FRAMES => {
                    *slot = Partition {
                        id: hv.next_id,
                        ..Partition::FREE
                    };
                    hv.next_id += 1;
                    hv.pool.used += PARTITION_FRAMES;
                    let reply = CreatePartitionOutput {
                        partition: PartitionId(slot.id),
                    };
                    // SAFETY: The caller vouches for the output page.
                    unsafe { write(output, reply) };
                    Status::SUCCESS
                }
                (0, Some(_)) => Status::INSUFFICIENT_MEMORY,
                // No deposit frees a slot.
                (0, None) => Status::NO_RESOURCES,
                _ => Status::INVALID_PARAMETER,
            }
        }
        CallCode::DELETE_PARTITION => match hv.partition(input) {
            Some(slot) => {
                *slot = Partition::FREE;
                hv.pool.used -= PARTITION_FRAMES;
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
                        pool_frames: hv.pool.len as u64,
                        pool_free: hv.pool.free() as u64,
                        log_bytes: LOG.len() as u64,
                    };
                    // SAFETY: The caller vouches for the output page.
                    unsafe { write(output, stats) };
                    Status::SUCCESS
                }
                _ => Status::INVALID_PARAMETER,
            }
        }
        CallCode::DEPOSIT_MEMORY => {
            // SAFETY: The caller vouches for the input page.
            let (status, done) = unsafe { hv.pool.deposit(control, input) };
            reps = done;
            status
        }
        CallCode::WITHDRAW_MEMORY => {
            // SAFETY: The caller vouches for the input and output pages.
            let (status, done) = unsafe { hv.pool.withdraw(control, input, output) };
            reps = done;
            status
        }
        _ => Status::INVALID_HYPERCALL_CODE,
    });
    let result = CallResult::new(status, reps).unwrap_or(CallResult(status.0.into()));
    (result.0, input, output)
}

/// The fake hv's pool: the frames that the root deposited, which partitions' metadata takes.
struct Pool {
    /// The frames, in `frames[..len]`.
    frames: [u64; POOL_FRAMES],
    len: usize,
    /// How many of them partitions' metadata takes.
    used: usize,
}

impl Pool {
    fn free(&self) -> usize {
        self.len - self.used
    }

    /// `DEPOSIT_MEMORY`.
    ///
    /// # Safety
    ///
    /// `input` must be root RAM that holds the call's input.
    unsafe fn deposit(&mut self, control: Control, input: u64) -> (Status, u16) {
        // SAFETY: The caller vouches for the input page.
        let header: DepositHeader = unsafe { read(input) };
        if !valid_rep(control, DEPOSIT_MAX_REPS) {
            return (Status::INVALID_HYPERCALL_INPUT, 0);
        }
        if header.flags != 0 {
            return (Status::INVALID_PARAMETER, 0);
        }
        for rep in control.rep_start()..control.rep_count() {
            let offset = size_of::<DepositHeader>() + usize::from(rep) * size_of::<u64>();
            // SAFETY: The caller vouches for the input page, which holds a frame for each rep.
            let frame: u64 = unsafe { read(input + offset as u64) };
            if self.len == POOL_FRAMES {
                return (Status::INSUFFICIENT_MEMORY, rep);
            }
            if self.frames[..self.len].contains(&frame) {
                return (Status::OBJECT_IN_USE, rep);
            }
            self.frames[self.len] = frame;
            self.len += 1;
        }
        (Status::SUCCESS, control.rep_count())
    }

    /// `WITHDRAW_MEMORY`: returns the frames that metadata doesn't take, last deposited first.
    ///
    /// # Safety
    ///
    /// `input` must be root RAM that holds the call's input, and `output` root RAM with room for
    /// its output, which nothing else uses.
    unsafe fn withdraw(&mut self, control: Control, input: u64, output: u64) -> (Status, u16) {
        // SAFETY: The caller vouches for the input page.
        let header: WithdrawHeader = unsafe { read(input) };
        if !valid_rep(control, WITHDRAW_MAX_REPS) {
            return (Status::INVALID_HYPERCALL_INPUT, 0);
        }
        if header.flags != 0 {
            return (Status::INVALID_PARAMETER, 0);
        }
        for rep in control.rep_start()..control.rep_count() {
            if self.free() == 0 {
                return (Status::NO_RESOURCES, rep);
            }
            self.len -= 1;
            let offset = usize::from(rep) * size_of::<u64>();
            // SAFETY: The caller vouches for the output page, which has room for every rep.
            unsafe { write(output + offset as u64, self.frames[self.len]) };
        }
        (Status::SUCCESS, control.rep_count())
    }
}

/// `control` is a well-formed rep call of at most `max` reps.
fn valid_rep(control: Control, max: u16) -> bool {
    let count = control.rep_count();
    !control.is_fast() && count <= max && control.rep_start() < count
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
    pool: Pool,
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
        pool: Pool {
            frames: [0; POOL_FRAMES],
            len: 0,
            used: 0,
        },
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
