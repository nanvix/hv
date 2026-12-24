// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The diagnostics calls (class 5): LogRead reads hv's log, and Stats its counters, its VM exits,
//! and its frame census.

use vstd::prelude::*;

#[cfg(verus_only)]
use hv_abi_verus::diag::ExitCounts;
use hv_abi_verus::diag::{
    EXIT_OTHER, EXIT_REASONS, ExitStats, FrameStats, HvStats, PartitionStats, VpStats, call_code,
    stats_scope,
};
#[cfg(verus_only)]
use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_abi_verus::hypercall::{Status, status};
#[cfg(verus_only)]
use hv_spec::abi::decode::{
    Inputs,
    diag::{decode, form},
};
use hv_spec::hypercall::Output;
#[cfg(verus_only)]
use hv_spec::invariant::inv;
use hv_spec::state::State;

use crate::control;
use crate::handler::DiagCalls;
#[cfg(verus_only)]
use crate::page::spec::le_bytes;
use crate::page::{self, Page};

verus! {

/// The size of LogRead's output header, after which the log's bytes start.
const LOG_HEADER: usize = 24;

/// Runs the diagnostics call of control word `rcx` with hv's copy of the input page `input`, and
/// writes its output to the start of `output`. Returns its status, the length of its output, and
/// its output.
pub fn run<H: DiagCalls>(h: &H, pre: Ghost<State>, rcx: u64, input: &Page, output: &mut Page) -> (r:
    (Status, usize, Ghost<Output>))
    requires
        h.refines(pre@),
        inv(pre@),
        form(hv_spec::abi::code(rcx as nat)) is Some,
    ensures
        r.1 <= PAGE_SIZE,
        forall|i: Inputs|
            i.rcx == rcx && i.page == input@ ==> {
                &&& crate::call::spec::simple_ran(pre@, pre@, #[trigger] decode(i), r.0, r.2@)
                &&& crate::call::spec::simple_wrote(
                    pre@,
                    i,
                    decode(i),
                    r.0,
                    r.2@,
                    final(output)@,
                    r.1 as nat,
                )
            },
        hv_spec::abi::code(rcx as nat) == call_code::LOG_READ.0 ==> r.0 == status::SUCCESS
            && crate::call::spec::log_output(
            h.log(),
            hv_spec::abi::decode::le_u64(input@, 0),
            old(output)@,
            final(output)@,
            r.1 as nat,
        ),
        hv_spec::abi::code(rcx as nat) == call_code::STATS.0 && r.0 == status::SUCCESS
            ==> crate::call::spec::stats_output(pre@, input@, final(output)@),
{
    if control::code(rcx) == call_code::LOG_READ.0 {
        log_read(h, pre, Ghost(rcx), input, output)
    } else {
        stats(h, pre, Ghost(rcx), input, output)
    }
}

/// Runs LogRead with hv's copy of the input page `input`: reads hv's log into `output`, after the
/// header, from the stream position that the input names.
fn log_read<H: DiagCalls>(
    h: &H,
    Ghost(pre): Ghost<State>,
    Ghost(rcx): Ghost<u64>,
    input: &Page,
    output: &mut Page,
) -> (r: (Status, usize, Ghost<Output>))
    requires
        hv_spec::abi::code(rcx as nat) == call_code::LOG_READ.0,
    ensures
        r.0 == status::SUCCESS,
        r.1 <= PAGE_SIZE,
        forall|i: Inputs|
            i.rcx == rcx && i.page == input@ ==> {
                &&& crate::call::spec::simple_ran(pre, pre, #[trigger] decode(i), r.0, r.2@)
                &&& crate::call::spec::simple_wrote(
                    pre,
                    i,
                    decode(i),
                    r.0,
                    r.2@,
                    final(output)@,
                    r.1 as nat,
                )
            },
        crate::call::spec::log_output(
            h.log(),
            hv_spec::abi::decode::le_u64(input@, 0),
            old(output)@,
            final(output)@,
            r.1 as nat,
        ),
{
    let (next, lost, length) = h.log_read(page::read_u64(input, 0), output, LOG_HEADER);
    let ghost read = output@;
    page::write_u64(output, 0, next);
    page::write_u64(output, 8, lost);
    page::write_u64(output, 16, length as u64);
    proof {
        let header = crate::page::spec::le_bytes(next) + crate::page::spec::le_bytes(lost)
            + crate::page::spec::le_bytes(length as u64);
        assert(output@ =~= header + read.skip(24));
        hv_spec::env::proofs::lemma_pool_moves_refl(pre);
    }
    (status::SUCCESS, LOG_HEADER + length, Ghost(Output::Bytes { bytes: Seq::empty() }))
}

/// Runs Stats with hv's copy of the input page `input`: writes the counters of the scope that the
/// input names to the start of `output`.
fn stats<H: DiagCalls>(
    h: &H,
    pre: Ghost<State>,
    Ghost(rcx): Ghost<u64>,
    input: &Page,
    output: &mut Page,
) -> (r: (Status, usize, Ghost<Output>))
    requires
        h.refines(pre@),
        inv(pre@),
        hv_spec::abi::code(rcx as nat) == call_code::STATS.0,
    ensures
        r.1 <= PAGE_SIZE,
        forall|i: Inputs|
            i.rcx == rcx && i.page == input@ ==> {
                &&& crate::call::spec::simple_ran(pre@, pre@, #[trigger] decode(i), r.0, r.2@)
                &&& crate::call::spec::simple_wrote(
                    pre@,
                    i,
                    decode(i),
                    r.0,
                    r.2@,
                    final(output)@,
                    r.1 as nat,
                )
            },
        r.0 == status::SUCCESS ==> crate::call::spec::stats_output(pre@, input@, final(output)@),
{
    let bytes = Ghost(Output::Bytes { bytes: Seq::empty() });
    let (partition, index, scope) = (
        page::read_u64(input, 0),
        page::read_u32(input, 8),
        page::read_u32(input, 12),
    );
    proof {
        hv_spec::env::proofs::lemma_pool_moves_refl(pre@);
    }
    if scope == stats_scope::HV.0 && partition == 0 && index == 0 {
        let stats = h.hv_stats(pre);
        let length = write_hv(output, &stats);
        proof {
            assert(output@.take(24) =~= le_bytes(stats.partitions) + le_bytes(stats.pool_frames)
                + le_bytes(stats.pool_free));
        }
        (status::SUCCESS, length, bytes)
    } else if scope == stats_scope::PARTITION.0 && index == 0 {
        match h.partition_stats(pre, partition) {
            Ok(stats) => {
                let length = write_partition(output, &stats);
                proof {
                    assert(output@.take(24) =~= le_bytes(stats.vps) + le_bytes(stats.mapped_pages)
                        + le_bytes(stats.pool_frames));
                }
                (status::SUCCESS, length, bytes)
            },
            Err(s) => (s, 0, bytes),
        }
    } else if scope == stats_scope::VP.0 {
        match h.vp_stats(pre, partition, index) {
            Ok(stats) => (status::SUCCESS, write_vp(output, &stats), bytes),
            Err(s) => (s, 0, bytes),
        }
    } else if scope == stats_scope::EXITS.0 && partition == 0 && index == 0 {
        let stats = h.exit_stats();
        (status::SUCCESS, write_exits(output, &stats), bytes)
    } else if scope == stats_scope::FRAMES.0 && partition == 0 && index == 0 {
        let stats = h.frame_stats(pre);
        (status::SUCCESS, write_frames(output, &stats), bytes)
    } else {
        (status::INVALID_PARAMETER, 0, bytes)
    }
}

/// Writes hv's counters to the start of `output`, in `HvStats`' order, and returns their length.
fn write_hv(output: &mut Page, stats: &HvStats) -> (length: usize)
    ensures
        length == 32,
        final(output)@.take(32) == le_bytes(stats.partitions) + le_bytes(stats.pool_frames)
            + le_bytes(stats.pool_free) + le_bytes(stats.log_bytes),
{
    page::write_u64(output, 0, stats.partitions);
    page::write_u64(output, 8, stats.pool_frames);
    page::write_u64(output, 16, stats.pool_free);
    page::write_u64(output, 24, stats.log_bytes);
    proof {
        assert(output@.take(32) =~= le_bytes(stats.partitions) + le_bytes(stats.pool_frames)
            + le_bytes(stats.pool_free) + le_bytes(stats.log_bytes));
    }
    32
}

/// Writes a child's counters to the start of `output`, in `PartitionStats`' order, and returns
/// their length.
fn write_partition(output: &mut Page, stats: &PartitionStats) -> (length: usize)
    ensures
        length == 32,
        final(output)@.take(32) == le_bytes(stats.vps) + le_bytes(stats.mapped_pages) + le_bytes(
            stats.pool_frames,
        ) + le_bytes(stats.empty_destinations),
{
    page::write_u64(output, 0, stats.vps);
    page::write_u64(output, 8, stats.mapped_pages);
    page::write_u64(output, 16, stats.pool_frames);
    page::write_u64(output, 24, stats.empty_destinations);
    proof {
        assert(output@.take(32) =~= le_bytes(stats.vps) + le_bytes(stats.mapped_pages) + le_bytes(
            stats.pool_frames,
        ) + le_bytes(stats.empty_destinations));
    }
    32
}

/// Writes a VP's counters to the start of `output`, in `VpStats`' order, and returns their
/// length.
fn write_vp(output: &mut Page, stats: &VpStats) -> (length: usize)
    ensures
        length == 32,
        final(output)@.take(32) == le_bytes(stats.dispatches) + le_bytes(stats.vmm_exits)
            + le_bytes(stats.interrupted) + le_bytes(stats.hv_exits),
{
    page::write_u64(output, 0, stats.dispatches);
    page::write_u64(output, 8, stats.vmm_exits);
    page::write_u64(output, 16, stats.interrupted);
    page::write_u64(output, 24, stats.hv_exits);
    proof {
        assert(output@.take(32) =~= le_bytes(stats.dispatches) + le_bytes(stats.vmm_exits)
            + le_bytes(stats.interrupted) + le_bytes(stats.hv_exits));
    }
    32
}

/// Writes hv's VM exits to the start of `output`, each basic exit reason's root and children
/// counts in turn, then those of the exits without one (`EXIT_OTHER`), and returns their length.
fn write_exits(output: &mut Page, stats: &ExitStats) -> (length: usize)
    ensures
        length == 16 * (EXIT_OTHER + 1),
        forall|r: int|
            0 <= r < EXIT_REASONS ==> #[trigger] final(output)@.subrange(16 * r, 16 * r + 16)
                == le_bytes(stats.reasons[r].root) + le_bytes(stats.reasons[r].children),
        final(output)@.subrange(16 * EXIT_OTHER, 16 * EXIT_OTHER + 16) == le_bytes(stats.other.root)
            + le_bytes(stats.other.children),
{
    let mut reason: usize = 0;
    while reason < EXIT_REASONS
        invariant
            reason <= EXIT_REASONS,
            output@.len() == PAGE_SIZE,
            forall|r: int|
                0 <= r < reason ==> #[trigger] output@.subrange(16 * r, 16 * r + 16) == le_bytes(
                    stats.reasons[r].root,
                ) + le_bytes(stats.reasons[r].children),
        decreases EXIT_REASONS - reason,
    {
        let ghost before = output@;
        page::write_u64(output, 16 * reason, stats.reasons[reason].root);
        page::write_u64(output, 16 * reason + 8, stats.reasons[reason].children);
        proof {
            lemma_wrote_count(before, output@, reason as int, stats.reasons[reason as int]);
        }
        reason += 1;
    }
    let ghost before = output@;
    page::write_u64(output, 16 * EXIT_OTHER, stats.other.root);
    page::write_u64(output, 16 * EXIT_OTHER + 8, stats.other.children);
    proof {
        lemma_wrote_count(before, output@, EXIT_OTHER as int, stats.other);
    }
    16 * (EXIT_OTHER + 1)
}

/// Writing an exit count `c` at entry `at` of the exits' layout puts its bytes there, and keeps
/// those of every entry below.
proof fn lemma_wrote_count(before: Seq<u8>, after: Seq<u8>, at: int, c: ExitCounts)
    requires
        0 <= at,
        16 * at + 16 <= before.len(),
        after == ({
            let mid = before.take(16 * at) + le_bytes(c.root) + before.skip(16 * at + 8);
            mid.take(16 * at + 8) + le_bytes(c.children) + mid.skip(16 * at + 16)
        }),
    ensures
        after.len() == before.len(),
        after.subrange(16 * at, 16 * at + 16) == le_bytes(c.root) + le_bytes(c.children),
        forall|r: int|
            0 <= r < at ==> #[trigger] after.subrange(16 * r, 16 * r + 16) == before.subrange(
                16 * r,
                16 * r + 16,
            ),
{
    assert(after.subrange(16 * at, 16 * at + 16) =~= le_bytes(c.root) + le_bytes(c.children));
    assert forall|r: int| 0 <= r < at implies #[trigger] after.subrange(16 * r, 16 * r + 16)
        == before.subrange(16 * r, 16 * r + 16) by {
        assert(after.subrange(16 * r, 16 * r + 16) =~= before.subrange(16 * r, 16 * r + 16));
    }
}

/// Writes the frame census to the start of `output`, in `FrameStats`' order, and returns its
/// length.
fn write_frames(output: &mut Page, stats: &FrameStats) -> (length: usize)
    ensures
        length == 56,
        final(output)@.take(56) == le_bytes(stats.frames) + le_bytes(stats.hv) + le_bytes(
            stats.root,
        ) + le_bytes(stats.shared) + le_bytes(stats.pool_free) + le_bytes(stats.pool_used)
            + le_bytes(stats.reserved),
{
    page::write_u64(output, 0, stats.frames);
    page::write_u64(output, 8, stats.hv);
    page::write_u64(output, 16, stats.root);
    page::write_u64(output, 24, stats.shared);
    page::write_u64(output, 32, stats.pool_free);
    page::write_u64(output, 40, stats.pool_used);
    page::write_u64(output, 48, stats.reserved);
    proof {
        assert(output@.take(56) =~= le_bytes(stats.frames) + le_bytes(stats.hv) + le_bytes(
            stats.root,
        ) + le_bytes(stats.shared) + le_bytes(stats.pool_free) + le_bytes(stats.pool_used)
            + le_bytes(stats.reserved));
    }
    56
}

} // verus!
