// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The diagnostics calls (class 5): LogRead reads hv's log, and Stats its counters, its VM exits,
//! and its frame census.

use vstd::prelude::*;

use hv_abi_verus::diag::{EXIT_REASONS, call_code, stats_scope};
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
{
    let bytes = Ghost(Output::Bytes { bytes: Seq::empty() });
    if control::code(rcx) == call_code::LOG_READ.0 {
        let ghost before = output@;
        let (next, lost, length) = h.log_read(page::read_u64(input, 0), output, LOG_HEADER);
        let ghost read = output@;
        page::write_u64(output, 0, next);
        page::write_u64(output, 8, lost);
        page::write_u64(output, 16, length as u64);
        proof {
            let header = crate::page::spec::le_bytes(next) + crate::page::spec::le_bytes(lost)
                + crate::page::spec::le_bytes(length as u64);
            assert(output@ =~= header + read.skip(24));
        }
        return (status::SUCCESS, LOG_HEADER + length, bytes);
    }
    let (partition, index, scope) = (
        page::read_u64(input, 0),
        page::read_u32(input, 8),
        page::read_u32(input, 12),
    );
    if scope == stats_scope::HV.0 && partition == 0 && index == 0 {
        let stats = h.hv_stats();
        page::write_u64(output, 0, stats.partitions);
        page::write_u64(output, 8, stats.pool_frames);
        page::write_u64(output, 16, stats.pool_free);
        page::write_u64(output, 24, stats.log_bytes);
        (status::SUCCESS, 32, bytes)
    } else if scope == stats_scope::PARTITION.0 && index == 0 {
        match h.partition_stats(pre, partition) {
            Ok(stats) => {
                page::write_u64(output, 0, stats.vps);
                page::write_u64(output, 8, stats.mapped_pages);
                page::write_u64(output, 16, stats.pool_frames);
                (status::SUCCESS, 24, bytes)
            },
            Err(s) => (s, 0, bytes),
        }
    } else if scope == stats_scope::VP.0 {
        match h.vp_stats(pre, partition, index) {
            Ok(stats) => {
                page::write_u64(output, 0, stats.dispatches);
                page::write_u64(output, 8, stats.vmm_exits);
                page::write_u64(output, 16, stats.interrupted);
                page::write_u64(output, 24, stats.hv_exits);
                (status::SUCCESS, 32, bytes)
            },
            Err(s) => (s, 0, bytes),
        }
    } else if scope == stats_scope::EXITS.0 && partition == 0 && index == 0 {
        let stats = h.exit_stats();
        let mut reason: usize = 0;
        while reason < EXIT_REASONS
            invariant
                reason <= EXIT_REASONS,
            decreases EXIT_REASONS - reason,
        {
            page::write_u64(output, 16 * reason, stats.reasons[reason].root);
            page::write_u64(output, 16 * reason + 8, stats.reasons[reason].children);
            reason += 1;
        }
        (status::SUCCESS, 16 * EXIT_REASONS, bytes)
    } else if scope == stats_scope::FRAMES.0 && partition == 0 && index == 0 {
        let stats = h.frame_stats();
        page::write_u64(output, 0, stats.frames);
        page::write_u64(output, 8, stats.hv);
        page::write_u64(output, 16, stats.root);
        page::write_u64(output, 24, stats.shared);
        page::write_u64(output, 32, stats.pool_free);
        page::write_u64(output, 40, stats.pool_used);
        page::write_u64(output, 48, stats.reserved);
        (status::SUCCESS, 56, bytes)
    } else {
        (status::INVALID_PARAMETER, 0, bytes)
    }
}

} // verus!
