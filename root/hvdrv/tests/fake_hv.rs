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
    mem::offset_of,
    sync::atomic::{AtomicBool, Ordering},
};

use kernel::bindings;

use crate::hv_abi::{
    diag::{HvStats, LogReadHeader, LogReadInput, StatsInput, StatsScope, VpStats},
    discovery::{
        FastPaths, Features, LEAF_FAST_PATHS, LEAF_FEATURES, LEAF_LIMITS, LEAF_PRIVILEGES,
        LEAF_TSC_FREQUENCY, LEAF_VENDOR, Privileges, SIGNATURE,
    },
    event::{AssertInterruptInput, AssertVirtualInterruptInput, InterruptControl, InterruptType},
    hypercall::{CallCode, CallResult, Control, Status},
    memory::{
        Access, DEPOSIT_MAX_REPS, DepositHeader, GpaPagesHeader, LARGE_PAGE_PAGES,
        MAP_GPA_MAX_REPS, WITHDRAW_MAX_REPS, WithdrawHeader,
    },
    message::{MessageHeader, MessageType},
    partition::{
        CreatePartitionInput, CreatePartitionOutput, GetPropertyInput, PartitionId, Property,
        PropertyOutput, SetPropertyInput,
    },
    run_page::{ControlPage, RegisterPage},
    vp::{
        CreateVpInput, DispatchOutcome, StateType, VP_STATE_MAX_PAGES, VpRegistersHeader,
        VpStateHeader, VpStateOutput, WakeSet,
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
/// The guest pages that the fake hv can map for a partition: 16 MiB, in 2 MiB chunks. Mapping a
/// guest page beyond them fails with `INVALID_PARAMETER`.
const GUEST_PAGES: usize = 4096;
const CHUNK_PAGES: usize = LARGE_PAGE_PAGES as usize;
const CHUNKS: usize = GUEST_PAGES / CHUNK_PAGES;
/// The pool frames of the table that a chunk needs while it holds 4 KiB mappings.
const TABLE_FRAMES: usize = 16;
/// The pool frames that a VP's metadata takes.
const VP_FRAMES: usize = 8;
/// A new VP's RIP and RFLAGS, as its reset state has them.
const RESET_RIP: u64 = 0xfff0;
const RESET_RFLAGS: u64 = 2;
/// The RAX with which a VP spins: every dispatch of it is interrupted, so only a signal or
/// `immediate_exit` ends its run.
const SPIN: u64 = 0x5350_494e;
/// The RAX with which a VP of a stage B partition halts: every dispatch of it returns `HALTED`,
/// until its deadline passes.
const HALT: u64 = 0x544c_4148;
/// The RAX with which a VP of a stage B partition wakes others: its dispatch is interrupted, with
/// RBX's bits as the run page's wake set, whatever VPs they name, and its RAX becomes 0.
const WAKE: u64 = 0x454b_4157;
/// The same wake set, but the sending VP shuts down before the dispatch returns.
const SHUT: u64 = 0x5455_4853;
/// The RAX with which a VP of a stage B partition sets a deadline RBX cycles of the root's TSC
/// ahead, saturating, and halts. The first dispatch once it has passed, which expires the timer,
/// exits to the VMM with a halt if the run page's `armed` is 0, as hvdrv leaves it for a deadline
/// that has passed, and with an unrecoverable exception otherwise. The VP's RAX then becomes 0.
const TIMER: u64 = 0x524d_4954;
/// The same, with a deadline that passes right after hv's last check, before hvdrv can arm its
/// timer: hv reports it as it is.
const PAST: u64 = 0x5453_4150;
/// The same, with a deadline that has passed at hv's last check, which hv reports as 1.
const LATE: u64 = 0x4554_414c;
/// The RAX with which a VP of a stage B partition runs on and ticks: every dispatch is interrupted,
/// and its deadlines come RBX cycles apart, of which a dispatch that finds one passed sets the next,
/// as hv's does for a periodic count. Once three in a row have come a period apart, hvdrv knows their
/// pace. A dispatch for a tick that's less than a quarter of a period late then finds the run page's
/// `armed` at most [`NEAR`] before the next deadline. If one doesn't, the VP exits to the VMM with an
/// unrecoverable exception, that `armed` in its RCX, and 0 in its RAX. A tick doesn't count if its
/// deadline passed before the run page had it, or after hvdrv had armed its timer for it, on the way
/// here.
///
/// After [`TICKS`] that count, the VP sets no other deadline. Half a period later, it halts, with
/// [`HALT`] in its RAX, and its dispatches until then in its RCX. By then, hvdrv's timer for the next
/// tick is the only one that can wake its thread: the VP set its last deadline just a fiftieth of a
/// period ahead, so a timer for that one has fired, though late, since the CPU's TSC is faster than
/// the fake hv says. If it passes before the run page has it, as where the VP's thread is held up,
/// hvdrv sees a gap of two periods, and two of those in a row are a slower pace. So the VP then sets
/// its deadlines at once again, for three more ticks that count.
const TICK: u64 = 0x4b43_4954;
const TICKS: u8 = 20;
/// 10 us, at the fake hv's 1 GHz.
const NEAR: u64 = 10_000;
/// The run page's deadline for one that has passed.
const PASSED: u64 = 1;
/// The size of a VP's XSAVE state, which spans two pages.
const XSAVE_SIZE: usize = 5096;
const PAGE: usize = 4096;
/// The fake hv's log.
const LOG: &[u8] = b"fake hv\n";

/// The fast paths that the fake hv reports, though it has none of them: only GET_INFO_EX shows
/// them.
const FAST_PATHS: FastPaths = FastPaths(FastPaths::HYPERCALL_PAGE.0 | FastPaths::IPI.0);

/// The features that the fake hv offers: all of hv-abi's.
const FEATURES: Features = Features(
    Features::APIC.0
        | Features::HELD_EVENTS.0
        | Features::APIC_FREQUENCY.0
        | Features::LATCHED_INIT_SIPI.0,
);

/// The fake hv's answer to CPUID for `leaf`: its discovery leaves, up to the fast paths' leaf, and
/// zeros elsewhere. It offers stage B.
pub(crate) fn cpuid(leaf: u32) -> CpuidResult {
    let [ebx, ecx, edx] = SIGNATURE;
    let (eax, ebx, ecx, edx) = match leaf {
        LEAF_VENDOR => (LEAF_FAST_PATHS, ebx, ecx, edx),
        LEAF_FEATURES => (FEATURES.0, 0, 0, 0),
        LEAF_PRIVILEGES => (Privileges::ROOT.0, 0, 0, 0),
        LEAF_LIMITS => (MAX_VPS, GPA_WIDTH, MAX_PARTITIONS, 0),
        LEAF_TSC_FREQUENCY => (TSC_FREQUENCY, 0, 0, 0),
        LEAF_FAST_PATHS => (FAST_PATHS.0, 0, 0, 0),
        _ => (0, 0, 0, 0),
    };
    CpuidResult { eax, ebx, ecx, edx }
}

/// The fake hv takes its calls without an instruction, so it has none to choose, as
/// `cpu::choose_hypercall` does.
pub(crate) fn choose_hypercall() {}

/// The fake hv's answer to a hypercall, as `cpu::hypercall`'s.
///
/// # Safety
///
/// As for `cpu::hypercall`.
pub(crate) unsafe fn hypercall(control: u64, input: u64, output: u64) -> (u64, u64, u64) {
    let control = Control(control);
    let (mut reps, mut rdx) = (0, input);
    let status = HV.with(|hv| match control.code() {
        CallCode::CREATE_PARTITION => {
            // SAFETY: The caller vouches for the input page.
            let request: CreatePartitionInput = unsafe { read(input) };
            let free = hv.partitions.iter_mut().find(|slot| slot.id == 0);
            let valid = request.flags & CreatePartitionInput::FLAGS_RESERVED == 0;
            match (valid, free) {
                (true, Some(slot)) if hv.pool.free() >= PARTITION_FRAMES => {
                    *slot = Partition {
                        id: hv.next_id,
                        stage_b: request.flags == CreatePartitionInput::FLAG_APIC,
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
                (true, Some(_)) => Status::INSUFFICIENT_MEMORY,
                // No deposit frees a slot.
                (true, None) => Status::NO_RESOURCES,
                _ => Status::INVALID_PARAMETER,
            }
        }
        CallCode::DELETE_PARTITION => match hv.partition(input) {
            Some(slot) if slot.mapped() > 0 || slot.vps.iter().any(Option::is_some) => {
                Status::OBJECT_IN_USE
            }
            Some(slot) => {
                *slot = Partition::FREE;
                hv.pool.used -= PARTITION_FRAMES;
                Status::SUCCESS
            }
            None => Status::INVALID_PARTITION_ID,
        },
        CallCode::CREATE_VP => {
            // SAFETY: The caller vouches for the input page.
            let request: CreateVpInput = unsafe { read(input) };
            hv.create_vp(request)
        }
        CallCode::DELETE_VP => hv.delete_vp(input, output),
        code @ (CallCode::GET_VP_STATE | CallCode::SET_VP_STATE) => {
            // SAFETY: The caller vouches for the input and output pages.
            unsafe { hv.vp_state(code == CallCode::SET_VP_STATE, input, output) }
        }
        CallCode::DISPATCH_VP => {
            let (status, outcome) = hv.dispatch_vp(input, output);
            rdx = outcome.0;
            status
        }
        CallCode::ASSERT_INTERRUPT => {
            // SAFETY: The caller vouches for the input page.
            let request: AssertInterruptInput = unsafe { read(input) };
            let valid = match request.kind {
                InterruptType::FIXED => (16..=255).contains(&request.vector),
                InterruptType::NMI => request.vector == 0,
                _ => false,
            };
            match hv.vp(request.partition.0, request.vp.0.into()) {
                Err(status) => status,
                Ok(_) if !valid || request.reserved != 0 => Status::INVALID_PARAMETER,
                // The fake hv's VPs take no interrupts.
                Ok(_) => Status::SUCCESS,
            }
        }
        CallCode::ASSERT_VIRTUAL_INTERRUPT => {
            // SAFETY: The caller vouches for the input page.
            let request: AssertVirtualInterruptInput = unsafe { read(input) };
            let (status, wake) = match hv.assert_virtual_interrupt(request) {
                Ok(wake) => (Status::SUCCESS, wake),
                // hv writes no output for a failed call. The fake writes ones, which name every
                // VP, so that hvdrv's tests see it wake VPs only after a success.
                Err(status) => (status, WakeSet([u8::MAX; 32])),
            };
            // SAFETY: The caller vouches for the output page.
            unsafe { write(output, wake) };
            status
        }
        CallCode::SET_VP_REGISTERS => {
            // SAFETY: The caller vouches for the input page.
            let header: VpRegistersHeader = unsafe { read(input) };
            // The fake hv's VPs keep no registers but those in the register page, which it
            // doesn't change, and it takes any names and values.
            match hv.vp(header.partition.0, header.vp.0.into()) {
                Err(status) => status,
                Ok(_) => Status::SUCCESS,
            }
        }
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
                (StatsScope::VP, id, vp) => match hv.vp(id.0, vp.into()) {
                    Ok(vp) => {
                        // SAFETY: The caller vouches for the output page.
                        unsafe { write(output, vp.stats) };
                        Status::SUCCESS
                    }
                    Err(status) => status,
                },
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
        code @ (CallCode::MAP_GPA_PAGES | CallCode::UNMAP_GPA_PAGES) => {
            // SAFETY: The caller vouches for the input page.
            let (status, done) = unsafe { hv.gpa_pages(code, control, input) };
            reps = done;
            status
        }
        _ => Status::INVALID_HYPERCALL_CODE,
    });
    let result = CallResult::new(status, reps).unwrap_or(CallResult(status.0.into()));
    (result.0, rdx, output)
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
    /// `CREATE_PARTITION` took stage B's flag.
    stage_b: bool,
    finalized: bool,
    tsc_offset: u64,
    /// The frame that each guest page maps, or zero.
    frames: [u64; GUEST_PAGES],
    /// Each chunk is one large mapping.
    large: [bool; CHUNKS],
    /// How many 4 KiB mappings each chunk holds: a chunk with any has a table.
    small: [u16; CHUNKS],
    /// The VPs.
    vps: [Option<Vp>; MAX_VPS as usize],
}

/// A VP of the fake hv's.
#[derive(Clone, Copy)]
struct Vp {
    run_page: [u64; 2],
    stats: VpStats,
    /// The first byte of the VP's XSAVE state, from which the rest follows ([`xsave`]).
    xsave: u8,
    /// Stage B: the deadline that [`TIMER`], [`PAST`], [`LATE`], or [`TICK`] set, in the root's TSC,
    /// or 0.
    deadline: u64,
    /// [`TICK`]: how many deadlines in a row came a period after the last, up to 2, and for how many
    /// ticks hvdrv expected the next one.
    paced: u8,
    ticks: u8,
    /// Stage B: its last dispatch returned `HALTED`.
    halted: bool,
}

/// Byte `index` of the fake hv's XSAVE state that starts with `first`.
fn xsave(first: u8, index: usize) -> u8 {
    first.wrapping_add(index as u8)
}

impl Vp {
    /// `DISPATCH_VP`: the VP exits to the VMM with a halt at every third dispatch, and the
    /// dispatches before it are interrupted. While its RAX is [`SPIN`], every dispatch is. In a
    /// stage B partition, [`HALT`], [`WAKE`], [`SHUT`], [`TIMER`], [`PAST`], [`LATE`], and [`TICK`]
    /// act as described above. Every stage B return rewrites the run page's deadline and wake set.
    fn dispatch(&mut self, stage_b: bool) -> DispatchOutcome {
        let [control, registers] = self.run_page.map(|frame| frame << 12);
        let gp = |k: usize| registers + (offset_of!(RegisterPage, gp) + k * 8) as u64;
        self.stats.dispatches += 1;
        // SAFETY: The register page is root RAM that the VP registered.
        let (rax, rbx) = unsafe { (read::<u64>(gp(0)), read::<u64>(gp(3))) };
        if stage_b {
            if rax == TIMER {
                self.deadline = rdtsc().saturating_add(rbx);
            }
            if rax == TICK {
                return self.tick(control, registers, rbx);
            }
            // hv expires the timer before it enters the VP; the fake hv's VP then goes on to exit.
            let expired =
                self.deadline != 0 && self.deadline != u64::MAX && rdtsc() >= self.deadline;
            if expired {
                self.deadline = 0;
            }
            let mut wake = WakeSet::default();
            let (next, outcome) = match rax {
                WAKE | SHUT => {
                    wake.0[..8].copy_from_slice(&rbx.to_le_bytes());
                    if rax == SHUT {
                        let kind = control + offset_of!(ControlPage, message.header.kind) as u64;
                        // SAFETY: The control page is root RAM that the VP registered.
                        unsafe { write(kind, MessageType::UNRECOVERABLE_EXCEPTION) };
                        self.stats.vmm_exits += 1;
                        (0, Some(DispatchOutcome::EXIT))
                    } else {
                        self.stats.interrupted += 1;
                        (0, Some(DispatchOutcome::INTERRUPTED))
                    }
                }
                HALT | TIMER if expired => {
                    let message = control + offset_of!(ControlPage, message.header.kind) as u64;
                    // SAFETY: The control page is root RAM that the VP registered.
                    unsafe {
                        let armed: u64 = read(control + offset_of!(ControlPage, armed) as u64);
                        let kind = match armed {
                            0 => MessageType::X64_HALT,
                            _ => MessageType::UNRECOVERABLE_EXCEPTION,
                        };
                        write(message, kind);
                    }
                    self.stats.vmm_exits += 1;
                    (0, Some(DispatchOutcome::EXIT))
                }
                HALT | TIMER => (HALT, Some(DispatchOutcome::HALTED)),
                PAST | LATE => {
                    self.deadline = if rax == LATE { PASSED } else { rdtsc() };
                    (HALT, Some(DispatchOutcome::HALTED))
                }
                other => (other, None),
            };
            // SAFETY: The run page is root RAM that the VP registered.
            unsafe {
                if next != rax {
                    write(gp(0), next);
                }
                write(
                    control + offset_of!(ControlPage, deadline) as u64,
                    self.deadline,
                );
                write(control + offset_of!(ControlPage, wake) as u64, wake);
            }
            if let Some(outcome) = outcome {
                return outcome;
            }
        }
        if rax == SPIN || !self.stats.dispatches.is_multiple_of(3) {
            self.stats.interrupted += 1;
            return DispatchOutcome::INTERRUPTED;
        }
        self.stats.vmm_exits += 1;
        let kind = control + offset_of!(MessageHeader, kind) as u64;
        // SAFETY: The control page is root RAM that the VP registered.
        unsafe { write(kind, MessageType::X64_HALT) };
        DispatchOutcome::EXIT
    }

    /// `DISPATCH_VP` of a stage B VP that ticks every `period` cycles ([`TICK`]).
    fn tick(&mut self, control: u64, registers: u64, period: u64) -> DispatchOutcome {
        let gp = |k: usize| registers + (offset_of!(RegisterPage, gp) + k * 8) as u64;
        let field = |offset: usize| control + offset as u64;
        let now = rdtsc();
        if self.deadline == 0 {
            (self.deadline, self.paced, self.ticks) = (now + period, 0, 0);
        }
        let mut outcome = DispatchOutcome::INTERRUPTED;
        if self.ticks == TICKS {
            if now >= self.deadline - period / 2 {
                self.deadline = 0;
                outcome = DispatchOutcome::HALTED;
                // SAFETY: The register page is root RAM that the VP registered.
                unsafe {
                    write(gp(1), self.stats.dispatches);
                    write(gp(0), HALT);
                }
            }
        } else if let Some(late) = now.checked_sub(self.deadline) {
            // SAFETY: The run page is root RAM that the VP registered.
            let (armed, told) = unsafe {
                (
                    read::<u64>(field(offset_of!(ControlPage, armed))),
                    read::<u64>(field(offset_of!(ControlPage, deadline))),
                )
            };
            let crossed = self.deadline.wrapping_sub(armed) <= NEAR;
            let told = told == self.deadline;
            let known = told && self.paced == 2 && late < period / 4;
            let periods = late / period + 1;
            self.deadline += periods * period;
            self.paced = if told && periods == 1 {
                2.min(self.paced + 1)
            } else {
                0
            };
            if !told {
                self.ticks = self.ticks.min(TICKS - 4);
            }
            if known && !crossed {
                if armed == 0 || self.deadline.wrapping_sub(armed) > NEAR {
                    // SAFETY: As above.
                    unsafe { write(gp(1), armed) };
                    outcome = DispatchOutcome::EXIT;
                } else {
                    self.ticks += 1;
                }
            }
        }
        let near = self.deadline.saturating_sub(now) <= period / 50;
        let set = match TICKS - self.ticks {
            0 => false,
            1 => near || outcome == DispatchOutcome::EXIT,
            _ => true,
        };
        // SAFETY: As above.
        unsafe {
            write(
                field(offset_of!(ControlPage, deadline)),
                if set { self.deadline } else { 0 },
            );
            write(field(offset_of!(ControlPage, wake)), WakeSet::default());
        }
        match outcome {
            DispatchOutcome::INTERRUPTED => self.stats.interrupted += 1,
            DispatchOutcome::EXIT => {
                let kind = field(offset_of!(ControlPage, message.header.kind));
                // SAFETY: As above.
                unsafe {
                    write(kind, MessageType::UNRECOVERABLE_EXCEPTION);
                    write(gp(0), 0u64);
                }
                self.deadline = 0;
                self.stats.vmm_exits += 1;
            }
            _ => {}
        }
        outcome
    }
}

impl Partition {
    const FREE: Self = Self {
        id: 0,
        stage_b: false,
        finalized: false,
        tsc_offset: 0,
        frames: [0; GUEST_PAGES],
        large: [false; CHUNKS],
        small: [0; CHUNKS],
        vps: [None; MAX_VPS as usize],
    };

    fn mapped(&self) -> usize {
        self.frames.iter().filter(|&&frame| frame != 0).count()
    }

    /// A guest page of the partition maps one of the `count` root frames from `frame`.
    fn maps(&self, frame: u64, count: u64) -> bool {
        let frames = frame..frame + count;
        self.frames
            .iter()
            .any(|&mapped| mapped != 0 && frames.contains(&mapped))
    }

    /// Maps guest page `page` to `frame`, or with `large` the chunk from it to the frames from
    /// `frame`, taking a table from `pool` for a chunk's first 4 KiB mapping.
    fn map(&mut self, pool: &mut Pool, page: u64, frame: u64, large: bool) -> Status {
        let Some((page, chunk)) = locate(page) else {
            return Status::INVALID_PARAMETER;
        };
        if large {
            if !page.is_multiple_of(CHUNK_PAGES) || !frame.is_multiple_of(LARGE_PAGE_PAGES) {
                return Status::INVALID_PARAMETER;
            }
            let pages = &mut self.frames[page..page + CHUNK_PAGES];
            if pages.iter().any(|&mapped| mapped != 0) {
                return Status::OBJECT_IN_USE;
            }
            (0..)
                .zip(pages.iter_mut())
                .for_each(|(k, mapped)| *mapped = frame + k);
            self.large[chunk] = true;
            return Status::SUCCESS;
        }
        if self.frames[page] != 0 {
            return Status::OBJECT_IN_USE;
        }
        if self.small[chunk] == 0 {
            if pool.free() < TABLE_FRAMES {
                return Status::INSUFFICIENT_MEMORY;
            }
            pool.used += TABLE_FRAMES;
        }
        self.small[chunk] += 1;
        self.frames[page] = frame;
        Status::SUCCESS
    }

    /// Unmaps guest page `page` if it's mapped, or with `large` the chunk from it however it's
    /// mapped, returning a chunk's table to `pool` with its last 4 KiB mapping.
    fn unmap(&mut self, pool: &mut Pool, page: u64, large: bool) -> Status {
        if large && !page.is_multiple_of(LARGE_PAGE_PAGES) {
            return Status::INVALID_PARAMETER;
        }
        // Nothing is mapped beyond the fake hv's guest pages.
        let Some((page, chunk)) = locate(page) else {
            return Status::SUCCESS;
        };
        if large {
            self.frames[page..page + CHUNK_PAGES].fill(0);
            self.large[chunk] = false;
            if self.small[chunk] > 0 {
                self.small[chunk] = 0;
                pool.used -= TABLE_FRAMES;
            }
            return Status::SUCCESS;
        }
        // A 4 KiB unmap would split a large mapping.
        if self.large[chunk] {
            return Status::INVALID_PARAMETER;
        }
        if self.frames[page] != 0 {
            self.frames[page] = 0;
            self.small[chunk] -= 1;
            if self.small[chunk] == 0 {
                pool.used -= TABLE_FRAMES;
            }
        }
        Status::SUCCESS
    }
}

/// The index of guest page `page`, and of its chunk, if the fake hv can map it.
fn locate(page: u64) -> Option<(usize, usize)> {
    let page = usize::try_from(page)
        .ok()
        .filter(|&page| page < GUEST_PAGES)?;
    Some((page, page / CHUNK_PAGES))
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

    /// `CREATE_VP`: the VP's register page shows its reset state.
    fn create_vp(&mut self, request: CreateVpInput) -> Status {
        let id = request.partition.0;
        let Some(slot) = self
            .partitions
            .iter_mut()
            .find(|slot| id != 0 && slot.id == id)
        else {
            return Status::INVALID_PARTITION_ID;
        };
        let [control, registers] = request.run_page;
        if request.flags != 0 || control == registers {
            return Status::INVALID_PARAMETER;
        }
        if slot.finalized {
            return Status::INVALID_PARTITION_STATE;
        }
        let vp = usize::try_from(request.vp.0).ok();
        let Some(run_page) = vp.and_then(|vp| slot.vps.get_mut(vp)) else {
            return Status::INVALID_VP_INDEX;
        };
        if run_page.is_some() {
            return Status::OBJECT_IN_USE;
        }
        if self.pool.free() < VP_FRAMES {
            return Status::INSUFFICIENT_MEMORY;
        }
        self.pool.used += VP_FRAMES;
        *run_page = Some(Vp {
            run_page: request.run_page,
            stats: VpStats::default(),
            xsave: 0,
            deadline: 0,
            paced: 0,
            ticks: 0,
            halted: false,
        });
        let field = |offset: usize| (registers << 12) + offset as u64;
        // SAFETY: The register page is root RAM that the call registers.
        unsafe {
            write(field(offset_of!(RegisterPage, version)), 1u16);
            write(field(offset_of!(RegisterPage, is_valid)), 1u8);
            write(field(offset_of!(RegisterPage, rip)), RESET_RIP);
            write(field(offset_of!(RegisterPage, rflags)), RESET_RFLAGS);
        }
        Status::SUCCESS
    }

    /// `DELETE_VP`.
    fn delete_vp(&mut self, partition: u64, vp: u64) -> Status {
        let found = self
            .partitions
            .iter_mut()
            .find(|slot| partition != 0 && slot.id == partition);
        let Some(slot) = found else {
            return Status::INVALID_PARTITION_ID;
        };
        match usize::try_from(vp).ok().and_then(|vp| slot.vps.get_mut(vp)) {
            Some(run_page @ Some(_)) => {
                *run_page = None;
                self.pool.used -= VP_FRAMES;
                Status::SUCCESS
            }
            _ => Status::INVALID_VP_INDEX,
        }
    }

    /// VP `vp` of `partition`, or the status of a call that names a VP that the fake hv lacks.
    fn vp(&mut self, partition: u64, vp: u64) -> Result<&mut Vp, Status> {
        let slot = self
            .partition(partition)
            .ok_or(Status::INVALID_PARTITION_ID)?;
        let vp = usize::try_from(vp).ok().and_then(|vp| slot.vps.get_mut(vp));
        vp.and_then(Option::as_mut).ok_or(Status::INVALID_VP_INDEX)
    }

    /// `DISPATCH_VP`.
    fn dispatch_vp(&mut self, partition: u64, vp: u64) -> (Status, DispatchOutcome) {
        let stage_b = match self.partition(partition) {
            Some(slot) if !slot.finalized => {
                return (Status::INVALID_PARTITION_STATE, DispatchOutcome(0));
            }
            slot => slot.is_some_and(|slot| slot.stage_b),
        };
        match self.vp(partition, vp) {
            Ok(vp) => {
                let outcome = vp.dispatch(stage_b);
                vp.halted = outcome == DispatchOutcome::HALTED;
                (Status::SUCCESS, outcome)
            }
            Err(status) => (status, DispatchOutcome(0)),
        }
    }

    /// `ASSERT_VIRTUAL_INTERRUPT`: the wake set of the VPs that take the interrupt and whose last
    /// dispatch halted. The fake's VPs keep x2APIC mode, with their indexes as their APIC IDs, and
    /// take every interrupt: a physical destination names the VP with that index, FFFF_FFFFh every
    /// VP but for a pulse, and a logical destination no VP; a lowest-priority interrupt goes to the
    /// first VP named.
    fn assert_virtual_interrupt(
        &mut self,
        request: AssertVirtualInterruptInput,
    ) -> Result<WakeSet, Status> {
        let control = request.control.0;
        let kind = InterruptType((control & InterruptControl::TYPE) as u32);
        let logical = control & InterruptControl::LOGICAL_DESTINATION != 0;
        let pulse = matches!(kind, InterruptType::LOCAL_INT0 | InterruptType::LOCAL_INT1);
        let valid = match kind {
            InterruptType::FIXED | InterruptType::LOWEST_PRIORITY => {
                (16..=255).contains(&request.vector)
            }
            InterruptType::NMI => true,
            _ => pulse && !logical,
        };
        let reserved = control & InterruptControl::RESERVED != 0 || request.reserved != [0; 3];
        if !valid || reserved || request.vtl != 0 {
            return Err(Status::INVALID_PARAMETER);
        }
        let slot = self
            .partition(request.partition.0)
            .ok_or(Status::INVALID_PARTITION_ID)?;
        if !slot.stage_b {
            return Err(Status::FEATURE_UNAVAILABLE);
        }
        let broadcast = !pulse && request.destination == u64::from(u32::MAX);
        let mut wake = WakeSet::default();
        for (index, vp) in slot.vps.iter().enumerate() {
            let named = !logical && (broadcast || request.destination == index as u64);
            if let (true, Some(vp)) = (named, vp) {
                if vp.halted {
                    wake.0[index / 8] |= 1 << (index % 8);
                }
                if kind == InterruptType::LOWEST_PRIORITY {
                    break;
                }
            }
        }
        Ok(wake)
    }

    /// `GET_VP_STATE`, or `SET_VP_STATE` with `set`, of the XSAVE state: [`XSAVE_SIZE`] bytes,
    /// each following from the first ([`xsave`]). A set state that doesn't is malformed.
    ///
    /// # Safety
    ///
    /// `input` must be root RAM that holds the call's input, and `output` root RAM with room for
    /// its output, which nothing else uses; so must the pages that the input names.
    unsafe fn vp_state(&mut self, set: bool, input: u64, output: u64) -> Status {
        // SAFETY: The caller vouches for the input page.
        let header: VpStateHeader = unsafe { read(input) };
        if header.reserved != 0 || header.count > VP_STATE_MAX_PAGES {
            return Status::INVALID_PARAMETER;
        }
        let vp = match self.vp(header.partition.0, header.vp.0.into()) {
            Ok(vp) => vp,
            Err(status) => return status,
        };
        match header.state {
            StateType::XSAVE => {}
            StateType::APIC => return Status::FEATURE_UNAVAILABLE,
            _ => return Status::INVALID_PARAMETER,
        }
        if !set {
            let reply = VpStateOutput {
                size: XSAVE_SIZE as u64,
            };
            // SAFETY: The caller vouches for the output page.
            unsafe { write(output, reply) };
        }
        if (header.count as usize) * PAGE < XSAVE_SIZE {
            return Status::INSUFFICIENT_BUFFER;
        }
        let byte = |index: usize| {
            let at = size_of::<VpStateHeader>() + index / PAGE * size_of::<u64>();
            // SAFETY: The caller vouches for the input page, which holds `count` page numbers.
            let frame: u64 = unsafe { read(input + at as u64) };
            (frame << 12) + (index % PAGE) as u64
        };
        // SAFETY: The caller vouches for the pages.
        let first = unsafe { read::<u8>(byte(0)) };
        for index in 0..XSAVE_SIZE {
            // SAFETY: The caller vouches for the pages, which have room for the state.
            unsafe {
                if !set {
                    write(byte(index), xsave(vp.xsave, index));
                } else if read::<u8>(byte(index)) != xsave(first, index) {
                    return Status::INVALID_PARAMETER;
                }
            }
        }
        if set {
            vp.xsave = first;
        }
        Status::SUCCESS
    }

    /// `MAP_GPA_PAGES` and `UNMAP_GPA_PAGES`.
    ///
    /// # Safety
    ///
    /// `input` must be root RAM that holds the call's input.
    unsafe fn gpa_pages(&mut self, code: CallCode, control: Control, input: u64) -> (Status, u16) {
        // SAFETY: The caller vouches for the input page.
        let header: GpaPagesHeader = unsafe { read(input) };
        let map = code == CallCode::MAP_GPA_PAGES;
        let max = if map {
            MAP_GPA_MAX_REPS
        } else {
            Control::MAX_REPS
        };
        if !valid_rep(control, max) {
            return (Status::INVALID_HYPERCALL_INPUT, 0);
        }
        let large = header.flags & GpaPagesHeader::LARGE_PAGE != 0;
        let access = Access(header.flags & !GpaPagesHeader::LARGE_PAGE);
        if (map && !access.is_valid()) || (!map && access.0 != 0) {
            return (Status::INVALID_PARAMETER, 0);
        }
        let Some(index) = self
            .partitions
            .iter()
            .position(|slot| header.partition.0 != 0 && slot.id == header.partition.0)
        else {
            return (Status::INVALID_PARTITION_ID, 0);
        };
        let step = if large { LARGE_PAGE_PAGES } else { 1 };
        for rep in control.rep_start()..control.rep_count() {
            let page = header.first.saturating_add(u64::from(rep) * step);
            let status = if map {
                let offset = size_of::<GpaPagesHeader>() + usize::from(rep) * size_of::<u64>();
                // SAFETY: The caller vouches for the input page, which holds a frame per rep.
                let frame: u64 = unsafe { read(input + offset as u64) };
                // hv maps a root frame at most once, into one child: a large page's frames too.
                if self.partitions.iter().any(|slot| slot.maps(frame, step)) {
                    Status::OBJECT_IN_USE
                } else {
                    self.partitions[index].map(&mut self.pool, page, frame, large)
                }
            } else {
                self.partitions[index].unmap(&mut self.pool, page, large)
            };
            if status != Status::SUCCESS {
                return (status, rep);
            }
        }
        (Status::SUCCESS, control.rep_count())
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

/// The root's TSC, in which hv reports deadlines.
fn rdtsc() -> u64 {
    let (low, high): (u32, u32);
    // SAFETY: RDTSC only reads the TSC.
    unsafe {
        core::arch::asm!("rdtsc", out("eax") low, out("edx") high, options(nomem, nostack, preserves_flags));
    }
    (u64::from(high) << 32) | u64::from(low)
}
