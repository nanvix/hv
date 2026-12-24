// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Rep calls (docs/abi.md, "Rep calls"): the loop that runs a rep call's reps from its rep start
//! index on, until they're all done, one fails, or the execution reaches its time bound.

use vstd::prelude::*;

use hv_abi_verus::hypercall::{Status, status};
use hv_abi_verus::memory::Access;
#[cfg(verus_only)]
use hv_spec::env::pool_moves;
use hv_spec::hypercall::Output;
#[cfg(verus_only)]
use hv_spec::hypercall::rep::{after_reps, reps_succeed};
#[cfg(verus_only)]
use hv_spec::invariant::inv;
use hv_spec::state::State;

use crate::handler::MemoryCalls;
use crate::page::{self, Page};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The time bound of one execution of a rep call: a deadline, which the root's exit sets.
pub trait Clock {
    /// The deadline had passed at the last check.
    spec fn passed(&self) -> bool;

    /// Checks whether the deadline has passed. Once it has, it stays passed.
    fn expired(&mut self) -> (expired: bool)
        ensures
            expired == final(self).passed(),
            old(self).passed() ==> final(self).passed(),
    ;
}

/// A memory call's reps, with the inputs that the call's header gives every rep. Rep `i` names
/// guest page `first + i`, or with `large` the large page from guest page `first + 512 i`, and the
/// root frame in input element `i` for the calls that take one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reps {
    Deposit,
    /// Withdraws pool frames, and names them in the output's elements.
    Withdraw,
    Map { partition: u64, first: u64, access: Access, large: bool },
    Unmap { partition: u64, first: u64, large: bool },
    Protect { partition: u64, first: u64, access: Access, large: bool },
    /// Reads the guest pages' translations into the output's elements.
    Query { partition: u64, first: u64 },
}

/// One execution of a rep call: its reps, its rep count, and the rep that it starts from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RepCall {
    pub reps: Reps,
    pub count: u16,
    pub start: u16,
}

/// What [`run`] returns: the reps completed, the status, the state after the reps, the reps'
/// outputs, and the deadline's answers.
pub type RunResult = (u16, Option<Status>, Ghost<State>, Ghost<Seq<Output>>, Ghost<Seq<bool>>);

/// Runs reps `call.start` to `call.count` (excluded) on `h`, with their elements from `input` and
/// their output elements into `output`, until one fails, all are done, or the deadline has passed
/// after one rep at least. Returns the reps completed, counted from rep 0; the status if the call
/// completes, success or the status of the rep that failed, and `None` if it continues; the state
/// after the reps; the reps' outputs; and the deadline's answers, one per check (`spec::clocked`).
pub fn run<H: MemoryCalls, C: Clock>(
    h: &mut H,
    clock: &mut C,
    pre: Ghost<State>,
    call: RepCall,
    input: &Page,
    output: &mut Page,
) -> (r: RunResult)
    requires
        old(h).refines(pre@),
        inv(pre@),
        call.start < call.count,
        spec::fits(call.reps, call.count as nat),
    ensures
        final(h).refines(r.2@),
        final(h).kept(old(h)),
        final(h).copies() == old(h).copies(),
        spec::ran(pre@, r.2@, call, input@, old(output)@, final(output)@, r.0, r.1, r.3@),
        spec::clocked(call.start as nat, r.0 as nat, call.count as nat, r.1, r.4@),
        r.1 is None ==> final(clock).passed(),
{
    let ghost start = *h;
    h.begin_reps(pre);
    let ghost begun = *h;
    let r = steps(h, clock, pre, call, input, output);
    let ghost stepped = *h;
    h.end_reps(r.2);
    proof {
        stepped.lemma_kept_trans(&begun, &start);
        h.lemma_kept_trans(&stepped, &start);
    }
    r
}

/// The loop of [`run`], between `begin_reps` and `end_reps`.
fn steps<H: MemoryCalls, C: Clock>(
    h: &mut H,
    clock: &mut C,
    pre: Ghost<State>,
    call: RepCall,
    input: &Page,
    output: &mut Page,
) -> (r: RunResult)
    requires
        old(h).refines_reps(pre@),
        inv(pre@),
        call.start < call.count,
        spec::fits(call.reps, call.count as nat),
    ensures
        final(h).refines_reps(r.2@),
        final(h).kept(old(h)),
        final(h).copies() == old(h).copies(),
        inv(r.2@),
        spec::ran(pre@, r.2@, call, input@, old(output)@, final(output)@, r.0, r.1, r.3@),
        spec::clocked(call.start as nat, r.0 as nat, call.count as nat, r.1, r.4@),
        r.1 is None ==> final(clock).passed(),
{
    let ghost (start, all) = (call.start as nat, spec::reps(call.reps, input@, call.count as nat));
    let ghost first = *h;
    let mut cur = pre;
    let ghost mut outs = Seq::<Output>::empty();
    let ghost mut answers = Seq::<bool>::empty();
    let mut i = call.start;
    proof {
        proofs::lemma_written_none(call.reps, output@, start);
        hv_spec::env::proofs::lemma_pool_moves_refl(pre@);
        h.lemma_kept_refl();
    }
    loop
        invariant
            call.start <= i < call.count,
            spec::fits(call.reps, call.count as nat),
            start == call.start,
            all == spec::reps(call.reps, input@, call.count as nat),
            inv(pre@),
            h.refines_reps(cur@),
            h.kept(&first),
            h.copies() == first.copies(),
            first == *old(h),
            inv(cur@),
            start + outs.len() == i,
            answers.len() == outs.len(),
            forall|k: int| 0 <= k < answers.len() ==> !#[trigger] answers[k],
            reps_succeed(pre@, all, outs, start, i as nat),
            pool_moves(after_reps(pre@, all, outs, start, i as nat), cur@),
            call.reps is Withdraw ==> cur@ == after_reps(pre@, all, outs, start, i as nat),
            spec::written(call.reps, old(output)@, output@, outs, start, i as nat),
        decreases call.count - i,
    {
        proof {
            proofs::lemma_fits(call.reps, i as nat + 1, call.count as nat);
        }
        let ghost before_rep = *h;
        let (result, next, Ghost(out)) = one(h, cur, call.reps, i, input);
        proof {
            assert(all[i as int] == spec::rep(call.reps, input@, i as nat));
            h.lemma_kept_trans(&before_rep, &first);
        }
        match result {
            Err(status) => {
                proof {
                    let mid = after_reps(pre@, all, outs, start, i as nat);
                    proofs::lemma_failed(mid, cur@, next@, all[i as int], status);
                }
                return (i, Some(status), next, Ghost(outs), Ghost(answers));
            },
            Ok(element) => {
                let ghost before = output@;
                if call.reps.has_output() {
                    page::write_u64(output, 8 * i as usize, element);
                }
                proof {
                    proofs::lemma_step(pre@, all, outs, out, start, i as nat, cur@, next@);
                    if call.reps.has_output() {
                        proofs::lemma_element(out);
                    }
                    proofs::lemma_written_step(
                        call.reps,
                        old(output)@,
                        before,
                        output@,
                        outs,
                        out,
                        start,
                        i as nat,
                    );
                    outs = outs.push(out);
                }
                cur = next;
                i += 1;
                if i == call.count {
                    return (i, Some(status::SUCCESS), cur, Ghost(outs), Ghost(answers));
                }
                let expired = clock.expired();
                proof {
                    answers = answers.push(expired);
                }
                if expired {
                    return (i, None, cur, Ghost(outs), Ghost(answers));
                }
            },
        }
    }
}

/// Runs rep `i` of `reps` on `h`, with its element from `input`, and returns its output element:
/// the frame for Withdraw, the translation for Query, and zero for the others.
fn one<H: MemoryCalls>(h: &mut H, pre: Ghost<State>, reps: Reps, i: u16, input: &Page) -> (r: (
    Result<u64, Status>,
    Ghost<State>,
    Ghost<Output>,
))
    requires
        old(h).refines_reps(pre@),
        inv(pre@),
        spec::fits(reps, i as nat + 1),
    ensures
        final(h).refines_reps(r.1@),
        final(h).kept(old(h)),
        final(h).copies() == old(h).copies(),
        ({
            let rep = spec::rep(reps, input@, i as nat);
            &&& spec::bounded(r.2@)
            &&& r.0 is Ok && reps.spec_has_output() ==> r.2@ is Frame || r.2@ is Mapping
            &&& !reps.spec_has_output() ==> r.2@ == Output::None
            &&& match r.0 {
                Ok(element) => crate::handler::spec::rep_ok(pre@, r.1@, rep, r.2@) && element
                    == spec::element(r.2@),
                Err(status) => crate::handler::spec::rep_failed(pre@, r.1@, rep, status),
            }
        }),
{
    proof {
        h.lemma_kept_refl();
    }
    match reps {
        Reps::Deposit => {
            let (r, post) = h.deposit(pre, page::read_u64(input, 8 + 8 * i as usize));
            (no_element(r), post, Ghost(Output::None))
        },
        Reps::Withdraw => {
            let (r, post) = h.withdraw(pre);
            match r {
                Ok(frame) => (Ok(frame), post, Ghost(Output::Frame { frame: frame as nat })),
                Err(status) => (Err(status), post, Ghost(Output::None)),
            }
        },
        Reps::Map { partition, first, access, large } => {
            let frame = page::read_u64(input, 24 + 8 * i as usize);
            let (r, post) = h.map_gpa(pre, partition, gfn(first, i, large), frame, access, large);
            (no_element(r), post, Ghost(Output::None))
        },
        Reps::Unmap { partition, first, large } => {
            let (r, post) = h.unmap_gpa(pre, partition, gfn(first, i, large), large);
            (no_element(r), post, Ghost(Output::None))
        },
        Reps::Protect { partition, first, access, large } => {
            let (r, post) = h.protect_gpa(pre, partition, gfn(first, i, large), access, large);
            (no_element(r), post, Ghost(Output::None))
        },
        Reps::Query { partition, first } => match h.query_gpa(pre, partition, first + i as u64) {
            Ok(m) => (
                Ok(mapping_element(m)),
                pre,
                Ghost(Output::Mapping { mapping: crate::handler::spec::mapping(m) }),
            ),
            Err(status) => (Err(status), pre, Ghost(Output::None)),
        },
    }
}

/// The guest page of rep `i` of a call on the guest pages from `first`: `first + i`, or with
/// `large` the first of its large page, `first + 512 i`.
fn gfn(first: u64, i: u16, large: bool) -> (gfn: u64)
    requires
        first + (i + 1) * spec::pages(large) <= u64::MAX + 1,
    ensures
        gfn == first + i * spec::pages(large),
{
    proof {
        proofs::lemma_pages(large, i as nat, i as nat + 1);
    }
    if large {
        first + hv_abi_verus::memory::LARGE_PAGE_PAGES * i as u64
    } else {
        first + i as u64
    }
}

/// The result of a rep without an output element.
fn no_element(r: Result<(), Status>) -> (e: Result<u64, Status>)
    ensures
        r is Ok <==> e == Ok::<u64, Status>(0),
        r matches Err(status) ==> e == Err::<u64, Status>(status),
{
    match r {
        Ok(()) => Ok(0),
        Err(status) => Err(status),
    }
}

/// A translation as a query's output element, hv-abi's `GpaMapping`: the frame's address and the
/// rights, or zero if the page isn't mapped.
fn mapping_element(m: Option<(u64, Access)>) -> (element: u64)
    ensures
        element == spec::mapping_element(crate::handler::spec::mapping(m)),
{
    match m {
        Some((frame, access)) => {
            proof {
                proofs::lemma_rights(access);
            }
            (frame << 12u64) | (access.0 & 0b111)
        },
        None => 0,
    }
}

impl Reps {
    /// The call's output page holds one element per rep.
    #[verifier::when_used_as_spec(spec_has_output)]
    pub fn has_output(self) -> (output: bool)
        ensures
            output == self.spec_has_output(),
    {
        matches!(self, Reps::Withdraw | Reps::Query { .. })
    }

    pub open spec fn spec_has_output(self) -> bool {
        self is Withdraw || self is Query
    }
}

} // verus!
