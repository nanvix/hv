// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A memory call's reps as hv-spec's reps, their output elements, and how a run of them ends.

use vstd::prelude::*;

use hv_abi_verus::hypercall::{PAGE_SIZE, Status, status};
use hv_spec::env::pool_moves;
use hv_spec::hypercall::rep::{after_reps, reps_succeed};
use hv_spec::hypercall::{Output, Rep};
use hv_spec::prim::{LARGE_PAGE_FRAMES, Mapping, Perms};
use hv_spec::state::State;

use super::{RepCall, Reps};
use crate::handler::spec::{perms, rep_fails};
use hv_spec::abi::decode::le_u64;
use hv_spec::abi::encode::rep_element;

verus! {

/// The call's input holds one element per rep, after its header.
pub open spec fn has_elements(reps: Reps) -> bool {
    reps is Deposit || reps is Map
}

/// The offset of rep `i`'s element in the input: after the call's header.
pub open spec fn element_offset(reps: Reps, i: nat) -> int {
    if reps is Deposit {
        8 + 8 * i as int
    } else {
        24 + 8 * i as int
    }
}

/// The guest pages that a rep covers: a large page's if `large`, else one.
pub open spec fn pages(large: bool) -> nat {
    if large {
        LARGE_PAGE_FRAMES
    } else {
        1
    }
}

/// `count` reps of `reps` fit in the input and the output, and name guest pages below 2^64.
pub open spec fn fits(reps: Reps, count: nat) -> bool {
    &&& has_elements(reps) ==> element_offset(reps, count) <= PAGE_SIZE
    &&& reps.spec_has_output() ==> 8 * count <= PAGE_SIZE
    &&& match reps {
        Reps::Map { first, large, .. } => first + count * pages(large) <= u64::MAX + 1,
        Reps::Unmap { first, large, .. } => first + count * pages(large) <= u64::MAX + 1,
        Reps::Protect { first, large, .. } => first + count * pages(large) <= u64::MAX + 1,
        Reps::Query { first, .. } => first + count <= u64::MAX + 1,
        _ => true,
    }
}

/// Rep `i` of `reps`, with its element from `input`.
pub open spec fn rep(reps: Reps, input: Seq<u8>, i: nat) -> Rep {
    let element = le_u64(input, element_offset(reps, i)) as nat;
    match reps {
        Reps::Deposit => Rep::Deposit { frame: element },
        Reps::Withdraw => Rep::Withdraw,
        Reps::Map { partition, first, access, large } => Rep::MapGpa {
            partition: partition as nat,
            gfn: (first + i * pages(large)) as nat,
            frame: element,
            perms: perms(access),
            large,
        },
        Reps::Unmap { partition, first, large } => Rep::UnmapGpa {
            partition: partition as nat,
            gfn: (first + i * pages(large)) as nat,
            large,
        },
        Reps::Protect { partition, first, access, large } => Rep::ProtectGpa {
            partition: partition as nat,
            gfn: (first + i * pages(large)) as nat,
            perms: perms(access),
            large,
        },
        Reps::Query { partition, first } => Rep::QueryGpa {
            partition: partition as nat,
            gfn: (first + i) as nat,
        },
    }
}

/// The `count` reps of `reps`, with their elements from `input`.
pub open spec fn reps(reps: Reps, input: Seq<u8>, count: nat) -> Seq<Rep> {
    Seq::new(count, |i: int| rep(reps, input, i as nat))
}

/// Rights `p` as the bits of hv-abi's `Access`.
pub open spec fn rights(p: Perms) -> u64 {
    (if p.read {
        1u64
    } else {
        0u64
    }) | (if p.write {
        2u64
    } else {
        0u64
    }) | (if p.execute {
        4u64
    } else {
        0u64
    })
}

/// Translation `m` as a query's output element, hv-abi's `GpaMapping`: the frame's address and
/// the rights, or zero for none.
pub open spec fn mapping_element(m: Option<Mapping>) -> u64 {
    match m {
        Some(m) => ((m.frame as u64) << 12u64) | rights(m.perms),
        None => 0,
    }
}

/// The output element of a rep that output `out`: a withdraw rep's frame, a query rep's
/// translation, and zero for the others, which have no output page.
pub open spec fn element(out: Output) -> u64 {
    match out {
        Output::Frame { frame } => frame as u64,
        Output::Mapping { mapping } => mapping_element(mapping),
        _ => 0,
    }
}

/// Rep output `out` names frames below 2^64, as the components' frame numbers are.
pub open spec fn bounded(out: Output) -> bool {
    match out {
        Output::Frame { frame } => frame <= u64::MAX,
        Output::Mapping { mapping: Some(m) } => m.frame <= u64::MAX,
        _ => true,
    }
}

/// How a run of reps `start` to `end` (excluded) of `all`, which left the model in `post`, ended
/// with `status`: `None` after one rep at least, with reps left; success once every rep is done;
/// otherwise the status of rep `end`, which failed.
pub open spec fn ended(
    post: State,
    all: Seq<Rep>,
    start: nat,
    end: nat,
    status: Option<Status>,
) -> bool {
    match status {
        None => start < end < all.len(),
        Some(s) => if s.0 == status::SUCCESS.0 {
            end == all.len()
        } else {
            end < all.len() && rep_fails(post, all[end as int], s)
        },
    }
}

/// The deadline's answers, `answers`, in a run of reps from `start` that ended at `end` with
/// `status`, of `count` reps in all. The run checks the deadline after every rep that it completes,
/// but the call's last, and stops at the first check that finds it passed. So where a run stops is
/// a function of the answers, which are timing, outside T6.
pub open spec fn clocked(
    start: nat,
    end: nat,
    count: nat,
    status: Option<Status>,
    answers: Seq<bool>,
) -> bool {
    &&& answers.len() == end - start - if end == count {
        1int
    } else {
        0
    }
    &&& forall|k: int| 0 <= k < answers.len() - 1 ==> !#[trigger] answers[k]
    &&& (status is None <==> (answers.len() > 0 && answers.last()))
}

/// The state that `call`'s reps from `call.start` to `end` (excluded), with outputs `outs`, reach
/// from `pre` in hv-spec's model, before the pool moves that the components made.
pub open spec fn reached(
    pre: State,
    call: RepCall,
    input: Seq<u8>,
    outs: Seq<Output>,
    end: nat,
) -> State {
    after_reps(pre, reps(call.reps, input, call.count as nat), outs, call.start as nat, end)
}

/// What a run of `call`'s reps from `call.start` to `end` (excluded) did: from `pre`, the reps
/// succeeded one after the other with outputs `outs`, and ended in `post` up to pool moves; the
/// run ended with `status`; and the output page went from `before` to `after`.
pub open spec fn ran(
    pre: State,
    post: State,
    call: RepCall,
    input: Seq<u8>,
    before: Seq<u8>,
    after: Seq<u8>,
    end: u16,
    status: Option<Status>,
    outs: Seq<Output>,
) -> bool {
    let (start, all) = (call.start as nat, reps(call.reps, input, call.count as nat));
    &&& start + outs.len() == end
    &&& end <= call.count
    &&& reps_succeed(pre, all, outs, start, end as nat)
    &&& pool_moves(reached(pre, call, input, outs, end as nat), post)
    &&& ended(reached(pre, call, input, outs, end as nat), all, start, end as nat, status)
    &&& written(call.reps, before, after, outs, start, end as nat)
}

/// `after` is `before` with the output elements of reps `start` to `end` (excluded), whose outputs
/// are `outs`, in their places, as hv-spec encodes them; a call without an output page writes
/// nothing, and its reps output nothing.
pub open spec fn written(
    reps: Reps,
    before: Seq<u8>,
    after: Seq<u8>,
    outs: Seq<Output>,
    start: nat,
    end: nat,
) -> bool {
    if reps.spec_has_output() {
        &&& after.len() == before.len()
        &&& forall|j: int|
            0 <= j < after.len() && !(8 * start <= j < 8 * end) ==> #[trigger] after[j] == before[j]
        &&& forall|k: int|
            0 <= k < end - start ==> after.subrange(8 * (start + k), 8 * (start + k) + 8)
                == rep_element(#[trigger] outs[k])
    } else {
        &&& after == before
        &&& forall|k: int| 0 <= k < end - start ==> #[trigger] outs[k] == Output::None
    }
}

} // verus!
