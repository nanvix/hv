// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the diagnostics calls.

use vstd::prelude::*;

use hv_abi_verus::diag::call_code;
use hv_abi_verus::hypercall::Status;
use hv_spec::hypercall::Output;
use hv_spec::state::State;

use crate::call::spec::{stats_answered, stats_ran};

verus! {

/// Stats ran as hv-spec has it if its status is hv-spec's, whatever hv's output buffer holds:
/// hv-spec leaves the output `out` open, and has no bytes for it.
pub(super) proof fn lemma_stats_ran(s: State, rcx: u64, input: Seq<u8>, out: Output)
    requires
        hv_spec::abi::code(rcx as nat) == call_code::STATS.0,
        out is Bytes,
    ensures
        forall|st: Status, page: Seq<u8>, length: nat|
            stats_answered(s, rcx, input, st) ==> #[trigger] stats_ran(
                s,
                rcx,
                input,
                st,
                out,
                page,
                length,
            ),
{
    reveal(stats_ran);
    hv_spec::env::proofs::lemma_pool_moves_refl(s);
}

} // verus!
