// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The dispatcher's checks and its own calls (docs/abi.md, "Calling convention"; `hypercall-core`).
//! hv refuses a VMCALL whose control word names no call, doesn't have the call's form, or sets a
//! reserved bit, and one whose pages are misaligned, the same page, or not the root's RAM, before
//! it reads any input: the call fails with a status that says why and has no effect, and a refused
//! rep call reports the rep that it would have started from. The diagnostics calls are the
//! dispatcher's own: LogRead reads hv's log ring, and Stats reads hv's counters, its VM exits by
//! reason, its frame table's census, and a child's counters.

use hv_abi::diag::{LOG_READ_MAX, StatsScope};
use hv_abi::hypercall::{CallCode, CallResult, Control, Status};
use hv_abi::memory::MAP_GPA_MAX_REPS;

use crate::catch::Exception;
use crate::harness::Harness;
use crate::hypercall::{self, Frames, Regs};

/// The page that the case deposits in hv's pool, to name a frame that isn't the root's RAM.
static POOL: Frames<1> = Frames::new();

/// A page-aligned address past every frame that hv's frame table holds: not the root's RAM.
const NOWHERE: u64 = !0xfff;
/// A partition ID above the most partitions that hv can hold, 16,384.
const NOBODY: u64 = 0xffff_ffff;
/// A bit of each of the control word's reserved fields: bits 31:17, 47:44, and 63:60.
const RESERVED_BITS: [u64; 4] = [1 << 17, 1 << 31, 1 << 44, 1 << 63];
/// How many LogRead calls the case makes to reach the end of the log: the ring holds 64 KiB, and a
/// call returns up to 4,072 bytes.
const LOG_READS: usize = 32;
/// The offset of the log bytes in LogRead's output, after its header.
const LOG_BYTES: usize = 24;
/// VMCALL's basic exit reason (Intel SDM Vol. 3C, Appendix C): its index in Stats' exits scope.
const VMCALL_EXIT: usize = 18;

pub fn run(h: &mut Harness) {
    if !hypercall::ready(h, "the dispatcher's checks") {
        return;
    }
    control_words(h);
    pages(h);
    log_read(h);
    stats(h);
    h.skip(
        "a VMCALL from the root's user mode raises #UD",
        "the payloads have no user mode",
    );
}

/// Control words that name no call, or that don't have the call's form.
fn control_words(h: &mut Harness) {
    let log_read = Control::simple(CallCode::LOG_READ);
    let (input, output) = (hypercall::write_input([0]), hypercall::output_page());
    let codes_fail = unknown_codes().all(|code| {
        refused(Control(code.into()), input, output) == Some((Status::INVALID_HYPERCALL_CODE, 0))
    });
    h.check(
        "a control word that names no call fails with INVALID_HYPERCALL_CODE",
        codes_fail,
    );
    let reserved_fail = RESERVED_BITS.iter().all(|&bit| {
        refused(Control(log_read.0 | bit), input, output)
            == Some((Status::INVALID_HYPERCALL_INPUT, 0))
            && refused(Control(0xffff | bit), input, output)
                == Some((Status::INVALID_HYPERCALL_INPUT, 0))
    });
    h.check(
        "a reserved control bit fails with INVALID_HYPERCALL_INPUT, before the call code's check",
        reserved_fail,
    );
    let simple_forms = [
        Control(log_read.0 | Control::FAST),
        Control(log_read.0 | 1 << Control::REP_COUNT_SHIFT),
        Control(log_read.0 | 1 << Control::REP_START_SHIFT),
    ];
    h.check(
        "a simple call with the fast flag, a rep count, or a rep start index fails with \
         INVALID_HYPERCALL_INPUT",
        simple_forms
            .iter()
            .all(|&c| refused(c, input, output) == Some((Status::INVALID_HYPERCALL_INPUT, 0))),
    );
    let delete = Control::fast(CallCode::DELETE_PARTITION);
    let fast_forms = [
        Control::simple(CallCode::DELETE_PARTITION),
        Control(delete.0 | 1 << Control::REP_COUNT_SHIFT),
    ];
    h.check(
        "a fast call without the fast flag, or with a rep count, fails with \
         INVALID_HYPERCALL_INPUT",
        fast_forms
            .iter()
            .all(|&c| refused(c, NOBODY, 0) == Some((Status::INVALID_HYPERCALL_INPUT, 0))),
    );
    let query = Control::simple(CallCode::QUERY_GPA_PAGES);
    let map = Control::simple(CallCode::MAP_GPA_PAGES);
    let rep_forms = [
        (query, 0),
        (
            Control(query.0 | Control::FAST | 1 << Control::REP_COUNT_SHIFT),
            0,
        ),
        (
            Control(map.0 | u64::from(MAP_GPA_MAX_REPS + 1) << Control::REP_COUNT_SHIFT),
            0,
        ),
        (
            Control(query.0 | 2 << Control::REP_COUNT_SHIFT | 2 << Control::REP_START_SHIFT),
            2,
        ),
    ];
    h.check(
        "a rep call without reps, with the fast flag, with more reps than a page holds, or that \
         starts at its rep count fails with INVALID_HYPERCALL_INPUT, from its rep start index",
        rep_forms.iter().all(|&(c, start)| {
            refused(c, input, output) == Some((Status::INVALID_HYPERCALL_INPUT, start))
        }),
    );
}

/// Codes that name no call: 0 and 0xffff, and the code after the last call of each class that has
/// calls, by hv-abi's list of the calls (`CallCode::CALLS`), which hv-hypercall's tests check
/// against the dispatcher's.
fn unknown_codes() -> impl Iterator<Item = u16> {
    let past_last = (0..=u8::MAX).filter_map(|class| {
        CallCode::CALLS
            .iter()
            .filter(|call| call.class() == class)
            .map(|call| call.0)
            .max()?
            .checked_add(1)
    });
    [0x0000, 0xffff].into_iter().chain(past_last)
}

/// Pages that are misaligned, the same page, or not the root's RAM.
fn pages(h: &mut Harness) {
    let log_read = Control::simple(CallCode::LOG_READ);
    let (input, output) = (hypercall::write_input([0]), hypercall::output_page());
    h.check(
        "a misaligned input or output page fails with INVALID_ALIGNMENT",
        refused(log_read, input + 8, output) == Some((Status::INVALID_ALIGNMENT, 0))
            && refused(log_read, input, output + 0x800) == Some((Status::INVALID_ALIGNMENT, 0)),
    );
    h.check(
        "the same page for input and output fails with INVALID_PARAMETER",
        refused(log_read, output, output) == Some((Status::INVALID_PARAMETER, 0)),
    );
    h.check(
        "an input or output page past the root's RAM fails with ACCESS_DENIED",
        refused(log_read, NOWHERE, output) == Some((Status::ACCESS_DENIED, 0))
            && refused(log_read, input, NOWHERE) == Some((Status::ACCESS_DENIED, 0)),
    );
    let query = Control::rep(CallCode::QUERY_GPA_PAGES, 3).and_then(|c| c.with_rep_start(1));
    h.check(
        "a rep call refused for its pages reports its rep start index",
        query.is_some_and(|c| refused(c, NOWHERE, output) == Some((Status::ACCESS_DENIED, 1))),
    );
    let set = hypercall::write_input([NOBODY, 1, 0]);
    let control = Control::simple(CallCode::SET_PARTITION_PROPERTY);
    h.check(
        "a call without an output page ignores R8",
        refused(control, set, NOWHERE + 8) == Some((Status::INVALID_PARTITION_ID, 0)),
    );
    let frame = POOL.frame(0) << 12;
    // The pool starts empty, so that the withdrawal below returns this page.
    let drained = hypercall::drain();
    // SAFETY: the payload never touches `POOL`.
    let deposited = unsafe { hypercall::deposit(0, &[POOL.frame(0)]) };
    if drained != Status::NO_RESOURCES || deposited != (Status::SUCCESS, 1) {
        h.check(
            format_args!(
                "DepositMemory moves a page to an empty pool ({drained:?}, {deposited:?})"
            ),
            false,
        );
        return;
    }
    let (input, output) = (hypercall::write_input([0]), hypercall::output_page());
    h.check(
        "an input or output page in hv's pool fails with ACCESS_DENIED",
        refused(log_read, frame, output) == Some((Status::ACCESS_DENIED, 0))
            && refused(log_read, input, frame) == Some((Status::ACCESS_DENIED, 0)),
    );
    h.check(
        "WithdrawMemory returns the page",
        hypercall::withdraw(1) == (Status::SUCCESS, 1) && hypercall::output(0) == POOL.frame(0),
    );
}

/// LogRead, from the oldest byte that hv keeps to the end of the log.
fn log_read(h: &mut Harness) {
    let Some((first, lost, length)) = read_log(0) else {
        h.check("LogRead reads hv's log", false);
        return;
    };
    h.check(
        "LogRead reads hv's log from its first record, up to a page, with its reserved field zero, \
         and the position after the bytes that it returned",
        length != 0
            && length <= LOG_READ_MAX as usize
            && first == lost + length as u64
            && (lost != 0 || log_bytes::<4>() == *b"hv: ")
            && hypercall::output(2) >> 32 == 0,
    );
    let mut next = first;
    let mut chained = true;
    let mut end = None;
    for _ in 0..LOG_READS {
        // The log only grows, so the end that a read finds is at least what hv had logged before
        // it: a read that stops short of that isn't at the end.
        let floor = hv_stats().map_or(u64::MAX, |stats| stats[3]);
        match read_log(next) {
            Some((after, 0, 0)) => {
                chained &= after >= floor;
                end = Some(after);
                break;
            }
            Some((after, 0, length)) => {
                chained &= after == next + length as u64;
                next = after;
            }
            _ => chained = false,
        }
    }
    h.check(
        "LogRead resumes at the position after the bytes that it returned, until the end of the \
         log, past all that hv had logged before the read",
        chained && end == Some(next),
    );
    let past = read_log(u64::MAX);
    let logged = hv_stats().map(|stats| stats[3]);
    h.check(
        "LogRead past the end of the log returns no bytes and the end of the log, which Stats \
         counts",
        past.is_some_and(|(after, lost, length)| {
            lost == 0 && length == 0 && end.is_some_and(|end| end <= after)
        }) && logged.is_ok_and(|logged| past.is_some_and(|(after, ..)| after <= logged)),
    );
}

/// Stats: hv's counters as the pool and the children change, its VM exits and frame census, and a
/// child's.
fn stats(h: &mut Harness) {
    let malformed: [(u64, u32, u32); 6] = [
        (0, 0, StatsScope::FRAMES.0 + 1),
        (1, 0, StatsScope::HV.0),
        (0, 1, StatsScope::HV.0),
        (NOBODY, 1, StatsScope::PARTITION.0),
        (1, 0, StatsScope::EXITS.0),
        (0, 1, StatsScope::FRAMES.0),
    ];
    h.check(
        "Stats fails with INVALID_PARAMETER for an unknown scope, or an ID that the scope doesn't \
         take",
        malformed
            .iter()
            .all(|&(p, vp, scope)| stats_call(p, vp, scope) == Err(Status::INVALID_PARAMETER)),
    );
    h.check(
        "Stats of the root, or of a partition that doesn't exist, fails with \
         INVALID_PARTITION_ID",
        stats_call(0, 0, StatsScope::PARTITION.0) == Err(Status::INVALID_PARTITION_ID)
            && stats_call(NOBODY, 0, StatsScope::PARTITION.0) == Err(Status::INVALID_PARTITION_ID)
            && stats_call(NOBODY, 0, StatsScope::VP.0) == Err(Status::INVALID_PARTITION_ID),
    );
    let (first, second) = (root_vmcalls(), root_vmcalls());
    h.check(
        "Stats' exits scope counts the root's VMCALLs, the first Stats call's among them",
        matches!((first, second), (Ok(a), Ok(b)) if a < b),
    );
    let drained = hypercall::drain();
    let empty = hv_stats();
    h.check(
        "Stats counts no pool frames once the root has withdrawn them all",
        drained == Status::NO_RESOURCES && empty.is_ok_and(|s| s[1] == 0 && s[2] == 0),
    );
    // SAFETY: the payload never touches `POOL`.
    let deposited = unsafe { hypercall::deposit(0, &[POOL.frame(0)]) };
    let pooled = hv_stats();
    h.check(
        "Stats counts a deposited page in the pool, free",
        deposited == (Status::SUCCESS, 1) && pooled.is_ok_and(|s| s[1] == 1 && s[2] == 1),
    );
    h.check(
        "Stats' frames scope puts each frame in one class, with the deposited page free in the pool",
        frame_stats().is_ok_and(|f| f[1..].iter().sum::<u64>() == f[0] && f[4] == 1 && f[5] == 0),
    );
    let Ok(child) = hypercall::create(0) else {
        h.check(
            "CreatePartition makes a child from the deposited page",
            false,
        );
        return;
    };
    let with_child = hv_stats();
    h.check(
        "Stats counts the new child, whose EPT root takes the pool's free page",
        with_child.is_ok_and(|s| empty.is_ok_and(|e| s[0] == e[0] + 1) && s[1] == 1 && s[2] == 0),
    );
    h.check(
        "Stats of the new child counts no VP, no mapped page, and its EPT root's pool page",
        stats_call(child, 0, StatsScope::PARTITION.0).is_ok_and(|s| s[..3] == [0, 0, 1]),
    );
    h.check(
        "Stats of a VP that the child doesn't have fails with INVALID_VP_INDEX",
        stats_call(child, 0, StatsScope::VP.0) == Err(Status::INVALID_VP_INDEX),
    );
    // SAFETY: DeletePartition touches none of the root's memory.
    let deleted = unsafe { hypercall::call(Control::fast(CallCode::DELETE_PARTITION), child, 0) };
    let after = hv_stats();
    h.check(
        "Stats no longer counts the deleted child, whose page is free in the pool again",
        hypercall::outcome(deleted) == (Status::SUCCESS, 0)
            && stats_call(child, 0, StatsScope::PARTITION.0) == Err(Status::INVALID_PARTITION_ID)
            && after.is_ok_and(|s| empty.is_ok_and(|e| s[0] == e[0]) && s[1] == 1 && s[2] == 1),
    );
    h.check(
        "WithdrawMemory empties the pool again",
        hypercall::withdraw(1) == (Status::SUCCESS, 1) && hypercall::output(0) == POOL.frame(0),
    );
}

/// The status and reps completed of the call `control` with `rdx` and `r8`, if its result value
/// holds nothing else, or `None`.
fn refused(control: Control, rdx: u64, r8: u64) -> Option<(Status, u16)> {
    // SAFETY: the calls that the case refuses neither read nor write a page, and the others read
    // their input page and write only the output page.
    let regs: Result<Regs, Exception> = unsafe { hypercall::call(control, rdx, r8) };
    let (status, reps) = hypercall::outcome(regs);
    regs.ok()
        .filter(|regs| CallResult::new(status, reps) == Some(regs.result))
        .map(|_| (status, reps))
}

/// LogRead from `position`: the position after the bytes, the bytes lost, and their number.
fn read_log(position: u64) -> Option<(u64, u64, usize)> {
    // SAFETY: LogRead writes only the output page.
    let regs = unsafe { hypercall::paged(Control::simple(CallCode::LOG_READ), [position]) };
    match hypercall::outcome(regs) {
        (Status::SUCCESS, 0) => {
            let length = hypercall::output(2) as u32 as usize;
            Some((hypercall::output(0), hypercall::output(1), length))
        }
        _ => None,
    }
}

/// The first `N` log bytes in LogRead's output, after its header.
fn log_bytes<const N: usize>() -> [u8; N] {
    core::array::from_fn(|i| {
        let offset = LOG_BYTES + i;
        (hypercall::output(offset / 8) >> (offset % 8 * 8)) as u8
    })
}

/// Stats of `scope`, for `partition` and `vp`: the output's first four words, or the status.
pub(super) fn stats_call(partition: u64, vp: u32, scope: u32) -> Result<[u64; 4], Status> {
    let input = [partition, u64::from(vp) | u64::from(scope) << 32];
    // SAFETY: Stats writes only the output page.
    let regs = unsafe { hypercall::paged(Control::simple(CallCode::STATS), input) };
    match hypercall::outcome(regs) {
        (Status::SUCCESS, 0) => Ok(core::array::from_fn(hypercall::output)),
        (status, _) => Err(status),
    }
}

/// hv's counters: the children, the pool's frames, its free ones, and the log's bytes.
fn hv_stats() -> Result<[u64; 4], Status> {
    stats_call(0, 0, StatsScope::HV.0)
}

/// Stats of hv-wide `scope`, for no partition or VP: the output page then holds its counters.
fn hv_scope(scope: StatsScope) -> Result<(), Status> {
    let input = [0, u64::from(scope.0) << 32];
    // SAFETY: Stats writes only the output page.
    let regs = unsafe { hypercall::paged(Control::simple(CallCode::STATS), input) };
    match hypercall::outcome(regs) {
        (Status::SUCCESS, 0) => Ok(()),
        (status, _) => Err(status),
    }
}

/// The VMCALLs of the root's VPs that Stats' exits scope counts: the root's count of VMCALL's exit
/// reason, the first of the reason's two words.
fn root_vmcalls() -> Result<u64, Status> {
    hv_scope(StatsScope::EXITS).map(|()| hypercall::output(2 * VMCALL_EXIT))
}

/// Stats' frames scope: the frames, then those of hv, the root alone, the root shared with a child,
/// the pool free and with metadata, and the reserved ones.
fn frame_stats() -> Result<[u64; 7], Status> {
    hv_scope(StatsScope::FRAMES).map(|()| core::array::from_fn(hypercall::output))
}
