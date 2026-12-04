// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_hypercall::call::spec::simple_ran;
use hv_spec::abi::decode::le_u16;
use hv_spec::abi::decode::policy::{msr_ranges, tlfs_codes};
use hv_spec::abi::explain::in_use;
use hv_spec::env::proofs::lemma_pool_moves_refl;
use hv_spec::hypercall::vp::max_vps;
use hv_spec::hypercall::{Call, Hypercall, Output, effect, needs_memory, output, valid};
use hv_spec::prim::{Frame, VpRef};
use hv_spec::state::State;
use vstd::prelude::*;

use super::super::proofs::{lemma_fails, lemma_pool_moves};
use super::super::spec::{range_at, refused, result_status};
use crate::partition::spec::{code_set, pool_moves, root_ram};
use crate::partition::vp::spec::in_use as vp_in_use;
use crate::partition::{Error, Reason};
use crate::ports::spec::msr_set;
use crate::ports::vps::MAX_VPS;

verus! {

/// hv-spec's most VPs that a child can have are the table's.
pub(super) proof fn lemma_max_vps()
    ensures
        max_vps() == MAX_VPS as nat,
{
    reveal(max_vps);
}

/// A call without an output that the table ran from `pre` to `post` with result `r`, as the
/// table's calls ensure, ran as hv-spec says, with `r`'s status.
pub(super) proof fn lemma_ran(pre: State, post: State, call: Call, r: Result<(), Error>)
    requires
        !(call is DispatchVp),
        output(pre, call, Output::None),
        match r {
            Ok(()) => valid(pre, call) && pool_moves(effect(pre, 0, call, Output::None, 0), post),
            Err(e) => post == pre && match e {
                Error::Invalid(reason) => !valid(pre, call) && refused(pre, call, reason),
                Error::InsufficientMemory => valid(pre, call) && needs_memory(call),
            },
        },
    ensures
        simple_ran(pre, post, Hypercall::Simple { call }, result_status(r), Output::None),
{
    match r {
        Ok(()) => lemma_pool_moves(effect(pre, 0, call, Output::None, 0), post),
        Err(e) => {
            lemma_fails(pre, call, e);
            lemma_pool_moves_refl(pre);
        },
    }
}

/// CreateVp's refusals, as the table reports them, are `refused`'s.
pub(super) proof fn lemma_create_refused(
    s: State,
    v: VpRef,
    pages: Set<Frame>,
    r: Result<(), Error>,
)
    requires
        r matches Err(Error::Invalid(reason)) ==> match reason {
            Reason::Partition => !s.is_child(v.partition),
            Reason::State => s.is_child(v.partition)
                && s.partitions[v.partition].phase is Finalized,
            Reason::VpIndex => v.index >= max_vps(),
            Reason::InUse => (s.is_child(v.partition) && s.has_vp(v)) || exists|f: Frame|
             #[trigger]
                pages.contains(f) && vp_in_use(s, f),
            Reason::Access => exists|f: Frame| #[trigger] pages.contains(f) && !root_ram(s, f),
            _ => false,
        },
    ensures
        r matches Err(Error::Invalid(reason)) ==> refused(
            s,
            Call::CreateVp { vp: v, run_page: pages },
            reason,
        ),
{
    if let Err(Error::Invalid(reason)) = r {
        let call = Call::CreateVp { vp: v, run_page: pages };
        match reason {
            Reason::InUse => {
                if !(s.is_child(v.partition) && s.has_vp(v)) {
                    let f = choose|f: Frame| #[trigger] pages.contains(f) && vp_in_use(s, f);
                    assert(call->run_page.contains(f) && in_use(s, f));
                }
                assert(refused(s, call, reason));
            },
            Reason::Access => {
                let f = choose|f: Frame| #[trigger] pages.contains(f) && !root_ram(s, f);
                assert(call->run_page.contains(f) && !root_ram(s, f));
                assert(refused(s, call, reason));
            },
            Reason::Partition => assert(refused(s, call, reason)),
            Reason::State => assert(refused(s, call, reason)),
            Reason::VpIndex => assert(refused(s, call, reason)),
            _ => {},
        }
    }
}

/// The MSRs of the first `n` ranges of `ranges`, which are the first `n` ranges of policy input
/// page `p`, are the MSRs of the page's first `n` ranges.
pub(super) proof fn lemma_msr_ranges(p: Seq<u8>, ranges: Seq<(u32, u32)>, n: nat)
    requires
        n <= ranges.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] ranges[j] == range_at(p, j),
    ensures
        msr_set(ranges.take(n as int)) == msr_ranges(p, n),
    decreases n,
{
    if n > 0 {
        lemma_msr_ranges(p, ranges, (n - 1) as nat);
        assert(ranges.take(n as int).drop_last() =~= ranges.take(n - 1));
    }
}

/// The first `n` codes of `codes`, which are the first `n` codes of policy input page `p`, are the
/// page's first `n` TLFS call codes.
pub(super) proof fn lemma_tlfs_codes(p: Seq<u8>, codes: Seq<u16>, n: nat)
    requires
        n <= codes.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] codes[j] == le_u16(p, 16 + 2 * j),
    ensures
        code_set(codes.take(n as int)) == tlfs_codes(p, n),
    decreases n,
{
    if n > 0 {
        lemma_tlfs_codes(p, codes, (n - 1) as nat);
        assert(codes.take(n as int).drop_last() =~= codes.take(n - 1));
        assert(codes.take(n as int).last() == codes[n - 1]);
    }
}

} // verus!
