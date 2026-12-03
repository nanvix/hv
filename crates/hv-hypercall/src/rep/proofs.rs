// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the rep loop.

use vstd::prelude::*;

use hv_abi_verus::hypercall::Status as AbiStatus;
use hv_abi_verus::memory::{Access, access};
use hv_spec::abi::explain::proofs::lemma_rep_explains_pool_moves;
use hv_spec::env::pool_moves;
use hv_spec::env::proofs::{lemma_pool_moves_inv, lemma_pool_moves_refl, lemma_pool_moves_trans};
use hv_spec::hypercall::proofs::lemma_rep_pool_moves;
use hv_spec::hypercall::rep::proofs::{lemma_reps, lemma_reps_split};
use hv_spec::hypercall::rep::{after_reps, rep_effect, reps_succeed};
use hv_spec::hypercall::{Output, Rep, Status};
use hv_spec::invariant::inv;
use hv_spec::state::State;

use super::Reps;
use super::spec::{element, fits, pages, rights, written};
use crate::handler::spec::{perms, rep_fails};
use crate::page::spec::le_bytes;

verus! {

/// One more rep that succeeds extends a run of reps: from `pre`, reps `start` to `i + 1` succeed
/// with outputs `outs.push(out)`, and the components' state `next` after rep `i`, which ran from
/// their state `cur`, is the model's up to pool moves, exactly for a withdraw rep, and keeps the
/// invariant.
pub(super) proof fn lemma_step(
    pre: State,
    all: Seq<Rep>,
    outs: Seq<Output>,
    out: Output,
    start: nat,
    i: nat,
    cur: State,
    next: State,
)
    requires
        inv(pre),
        start + outs.len() == i,
        i < all.len(),
        reps_succeed(pre, all, outs, start, i),
        pool_moves(after_reps(pre, all, outs, start, i), cur),
        all[i as int] is Withdraw ==> cur == after_reps(pre, all, outs, start, i),
        crate::handler::spec::rep_ok(cur, next, all[i as int], out),
    ensures
        reps_succeed(pre, all, outs.push(out), start, i + 1),
        pool_moves(after_reps(pre, all, outs.push(out), start, i + 1), next),
        all[i as int] is Withdraw ==> after_reps(pre, all, outs.push(out), start, i + 1) == next,
        inv(next),
{
    let (mid, r) = (after_reps(pre, all, outs, start, i), all[i as int]);
    let model = rep_effect(mid, r, out);
    if r is Withdraw {
        lemma_pool_moves_refl(model);
    } else {
        lemma_rep_pool_moves(mid, cur, r, out);
        lemma_pool_moves_trans(model, rep_effect(cur, r, out), next);
    }
    lemma_reps_split(pre, all, outs, seq![out], start, i, i + 1);
    assert(outs + seq![out] =~= outs.push(out));
    assert(seq![out].drop_first() =~= Seq::<Output>::empty());
    reveal_with_fuel(reps_succeed, 2);
    reveal_with_fuel(after_reps, 2);
    assert(reps_succeed(mid, all, seq![out], i, i + 1));
    assert(after_reps(mid, all, seq![out], i, i + 1) == model);
    lemma_reps(pre, all, outs.push(out), start, i + 1);
    lemma_pool_moves_inv(model, next);
}

/// A rep that fails ends a run of reps: rep `r` fails with the same status in the model's state
/// `mid`, and the components' state `next` after it, which ran from their state `cur`, is
/// `mid` up to pool moves, and keeps the invariant.
pub(super) proof fn lemma_failed(mid: State, cur: State, next: State, r: Rep, status: AbiStatus)
    requires
        inv(cur),
        pool_moves(mid, cur),
        r is Withdraw ==> cur == mid,
        crate::handler::spec::rep_failed(cur, next, r, status),
    ensures
        pool_moves(mid, next),
        rep_fails(mid, r, status),
        inv(next),
{
    lemma_pool_moves_trans(mid, cur, next);
    lemma_pool_moves_inv(cur, next);
    if !(r is Withdraw) {
        lemma_rep_pool_moves(mid, cur, r, Output::None);
        if let Status::Invalid { code } = crate::result::spec::status(status) {
            lemma_rep_explains_pool_moves(mid, cur, r, code);
        }
    }
}

/// Reps of `large` pages: `a` of them cover `a` large pages' guest pages, or `a` guest pages, and
/// fewer reps cover fewer guest pages.
pub(super) proof fn lemma_pages(large: bool, a: nat, b: nat)
    requires
        a <= b,
    ensures
        a * pages(large) <= b * pages(large),
        (a + 1) * pages(large) == a * pages(large) + pages(large),
        large ==> a * pages(large) == hv_abi_verus::memory::LARGE_PAGE_PAGES as nat * a,
        !large ==> a * pages(large) == a,
{
    let p = pages(large);
    assert(a * p <= b * p && (a + 1) * p == a * p + p) by (nonlinear_arith)
        requires
            a <= b,
    ;
    if large {
        assert(a * p == 512 * a) by (nonlinear_arith)
            requires
                p == 512,
        ;
    } else {
        assert(a * p == a) by (nonlinear_arith)
            requires
                p == 1,
        ;
    }
}

/// Fewer reps of a call whose reps fit fit too.
pub(super) proof fn lemma_fits(reps: Reps, a: nat, b: nat)
    requires
        a <= b,
        fits(reps, b),
    ensures
        fits(reps, a),
{
    match reps {
        Reps::Map { large, .. } => lemma_pages(large, a, b),
        Reps::Unmap { large, .. } => lemma_pages(large, a, b),
        Reps::Protect { large, .. } => lemma_pages(large, a, b),
        _ => {},
    }
}

/// Before any rep, nothing is written.
pub(super) proof fn lemma_written_none(reps: Reps, page: Seq<u8>, start: nat)
    ensures
        written(reps, page, page, Seq::empty(), start, start),
{
}

/// Writing rep `i`'s output element, if the call has an output page, extends what reps `start`
/// to `i` wrote.
pub(super) proof fn lemma_written_step(
    reps: Reps,
    orig: Seq<u8>,
    before: Seq<u8>,
    after: Seq<u8>,
    outs: Seq<Output>,
    out: Output,
    start: nat,
    i: nat,
)
    requires
        start + outs.len() == i,
        reps.spec_has_output() ==> 8 * i + 8 <= before.len(),
        written(reps, orig, before, outs, start, i),
        after == if reps.spec_has_output() {
            before.take(8 * i as int) + le_bytes(element(out)) + before.skip(8 * i as int + 8)
        } else {
            before
        },
    ensures
        written(reps, orig, after, outs.push(out), start, i + 1),
{
    if reps.spec_has_output() {
        let outs2 = outs.push(out);
        assert(after.len() == before.len());
        assert forall|j: int|
            0 <= j < after.len() && !(8 * start <= j < 8 * (i + 1)) implies #[trigger] after[j]
            == orig[j] by {
            assert(after[j] == before[j]);
        }
        assert forall|k: int| 0 <= k < (i + 1) - start implies after.subrange(
            8 * (start + k),
            8 * (start + k) + 8,
        ) == le_bytes(element(#[trigger] outs2[k])) by {
            if k < i - start {
                assert(outs2[k] == outs[k]);
                assert(after.subrange(8 * (start + k), 8 * (start + k) + 8) =~= before.subrange(
                    8 * (start + k),
                    8 * (start + k) + 8,
                ));
            } else {
                assert(outs2[k] == out);
                assert(after.subrange(8 * i as int, 8 * i as int + 8) =~= le_bytes(element(out)));
            }
        }
    }
}

/// The rights bits of ABI rights `a` are those of the rights it grants.
pub(super) proof fn lemma_rights(a: Access)
    ensures
        a.0 & 0b111 == rights(perms(a)),
{
    assert(access::READ.0 == 1 && access::WRITE.0 == 2 && access::EXECUTE.0 == 4) by (compute_only);
    let x = a.0;
    assert(x & 0b111 == ((if x & 1 != 0 {
        1u64
    } else {
        0u64
    }) | (if x & 2 != 0 {
        2u64
    } else {
        0u64
    }) | (if x & 4 != 0 {
        4u64
    } else {
        0u64
    }))) by (bit_vector);
}

} // verus!
