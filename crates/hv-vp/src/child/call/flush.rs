// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's remote TLB flush call (fast path 1, docs/abi.md, "Flushes"): where hv reads its input
//! (`span`) and what it asks for (`decode`), as hv-spec's `abi::child::call` has them after
//! `hv1_hypercall`: a processor mask's targets, or, in the `Ex` forms, a sparse VP set's. The run
//! calls both for a call that the partition's hypercall policy lists (`child::fast`), which no
//! policy does until the policy's item (#2346), so only their tests exercise them until then.

use vstd::prelude::*;

use hv_abi_verus::hypercall::status;
use hv_abi_verus::policy::tlfs_call_code::{
    FLUSH_VIRTUAL_ADDRESS_LIST, FLUSH_VIRTUAL_ADDRESS_LIST_EX, FLUSH_VIRTUAL_ADDRESS_SPACE,
    FLUSH_VIRTUAL_ADDRESS_SPACE_EX,
};
use hv_abi_verus::tlfs::{SPARSE_4K, flush_flags};
#[cfg(verus_only)]
use hv_spec::abi::{child, fast};
#[cfg(verus_only)]
use hv_spec::exit::flush::ChildCall;
use hv_spec::prim::Regs;

#[cfg(verus_only)]
use super::proofs::{
    lemma_bit, lemma_code, lemma_flush_fields, lemma_mask, lemma_rank, lemma_sparse,
};
#[cfg(verus_only)]
use super::spec::{agrees, bank, bounded, models, names};
use super::{CallRegs, call_code, control, input_span, word};
#[cfg(verus_only)]
use crate::directory::MAX_VPS;
use crate::directory::VP_WORDS;

verus! {

/// A child's flush call as hv decodes it (hv-spec's `ChildCall`): a flush of the VPs whose bits
/// `targets` sets, a bit per VP index as the directory's flushes take them, or of every VP of the
/// partition if `all`, which completes `reps` reps; or a call that fails with `status`, which
/// completes `reps` reps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Call {
    Flush { targets: [u64; VP_WORDS], all: bool, reps: u16 },
    Failed { status: u16, reps: u16 },
}

/// Where a flush's input is, once its code and control word pass `hv1_hypercall`'s checks before
/// it reads the input (hv-spec's `flush_failure`): nowhere for a fast call, which passes it in
/// registers, and otherwise the input page's guest-physical address and the length to read. A call
/// whose input hv then can't read fails with `INVALID_HYPERCALL_INPUT`. Otherwise, the call that
/// fails: any code but a flush's with `INVALID_HYPERCALL_CODE`, and a malformed control word or
/// input span with the generic checks' status, all with no reps completed.
pub fn span(r: &CallRegs, Ghost(regs): Ghost<Regs>) -> (s: Result<Option<(u64, u64)>, Call>)
    requires
        agrees(*r, regs),
    ensures
        s matches Err(c) ==> bounded(c) && forall|input: Option<Seq<u8>>|
            models(c, #[trigger] child::call(regs, input)),
        s is Ok ==> child::flush_code(child::call_code(regs)),
        s matches Ok(None) ==> fast(child::control(regs)) && forall|input: Option<Seq<u8>>|
         #[trigger]
            child::flush_failure(regs, input) is None,
        s matches Ok(Some((gpa, len))) ==> {
            &&& !fast(child::control(regs))
            &&& gpa as nat == child::input_gpa(regs)
            &&& len as nat == 8 * child::flush_words(child::control(regs))
            &&& gpa as nat % 4096 + len <= 4096
            &&& child::call(regs, None) == ChildCall::Failed {
                status: status::INVALID_HYPERCALL_INPUT.0 as nat,
                reps: 0,
            }
            &&& forall|p: Seq<u8>| #[trigger] child::flush_failure(regs, Some(p)) is None
        },
{
    let w = control(r, Ghost(regs));
    let c = call_code(r, Ghost(regs));
    proof {
        lemma_code(w);
        lemma_flush_fields(w);
    }
    if c != FLUSH_VIRTUAL_ADDRESS_SPACE && c != FLUSH_VIRTUAL_ADDRESS_LIST && c
        != FLUSH_VIRTUAL_ADDRESS_SPACE_EX && c != FLUSH_VIRTUAL_ADDRESS_LIST_EX {
        return Err(Call::Failed { status: status::INVALID_HYPERCALL_CODE.0, reps: 0 });
    }
    let (count, start, header) = (
        ((w >> 32u64) & 0xfff) as u16,
        ((w >> 48u64) & 0xfff) as u16,
        ((w >> 17u64) & 0x3ff) as u16,
    );
    let list = c == FLUSH_VIRTUAL_ADDRESS_LIST || c == FLUSH_VIRTUAL_ADDRESS_LIST_EX;
    let ex = c == FLUSH_VIRTUAL_ADDRESS_SPACE_EX || c == FLUSH_VIRTUAL_ADDRESS_LIST_EX;
    if (!ex && header != 0) || (list && (count == 0 || start >= count)) || (!list && (count != 0
        || start != 0)) {
        return Err(Call::Failed { status: status::INVALID_HYPERCALL_INPUT.0, reps: 0 });
    }
    let words = if ex {
        4u64
    } else {
        3u64
    } + header as u64 + if list {
        count as u64
    } else {
        0u64
    };
    match input_span(r, words, Ghost(regs)) {
        Err(st) => Err(Call::Failed { status: st, reps: 0 }),
        Ok(span) => Ok(span),
    }
}

/// The flush that a child's call asks for, with `input`, what hv read from its input page, empty
/// for a fast call, once it passes `span`'s checks. An `Ex` form's VP set that isn't sparse or
/// whose banks don't match its variable header, or a refused flag, fails it with
/// `INVALID_PARAMETER`, its reps before the start index completed. Otherwise its targets are the
/// processor mask's VPs or the VP set's, or all with `HV_FLUSH_ALL_PROCESSORS`, and it completes
/// its rep count.
pub fn decode(r: &CallRegs, input: &[u8], Ghost(regs): Ghost<Regs>) -> (c: Call)
    requires
        agrees(*r, regs),
        child::flush_code(child::call_code(regs)),
        child::flush_failure(regs, Some(input@)) is None,
        !fast(child::control(regs)) ==> input.len() == 8 * child::flush_words(child::control(regs)),
    ensures
        bounded(c),
        models(c, child::call(regs, Some(input@))),
{
    let w = control(r, Ghost(regs));
    let code = call_code(r, Ghost(regs));
    proof {
        lemma_code(w);
        lemma_flush_fields(w);
        assert((w >> 32u64) & 0xfff <= 0xfff && (w >> 48u64) & 0xfff <= 0xfff) by (bit_vector);
    }
    let flags = word(r, input, 1, Ghost(regs));
    let second = word(r, input, 2, Ghost(regs));
    let failed = Call::Failed {
        status: status::INVALID_PARAMETER.0,
        reps: ((w >> 48u64) & 0xfff) as u16,
    };
    let targets = if code == FLUSH_VIRTUAL_ADDRESS_SPACE_EX || code
        == FLUSH_VIRTUAL_ADDRESS_LIST_EX {
        let banks = word(r, input, 3, Ghost(regs));
        if second != SPARSE_4K || popcount(banks) != (w >> 17u64) & 0x3ff {
            return failed;
        }
        sparse(r, input, banks, Ghost(regs))
    } else {
        let targets = [second, 0, 0, 0];
        proof {
            lemma_mask(targets, second);
        }
        targets
    };
    if flags & flush_flags::REFUSED != 0 {
        return failed;
    }
    Call::Flush {
        targets,
        all: flags & flush_flags::ALL_PROCESSORS != 0,
        reps: ((w >> 32u64) & 0xfff) as u16,
    }
}

/// The number of banks that valid-banks mask `banks` has (hv-spec's `rank` of all 64 bits).
fn popcount(banks: u64) -> (n: u64)
    ensures
        n as nat == child::rank(banks as nat, 64),
{
    let mut n: u64 = 0;
    let mut k: u64 = 0;
    while k < 64
        invariant
            k <= 64,
            n <= k,
            n as nat == child::rank(banks as nat, k as nat),
        decreases 64 - k,
    {
        proof {
            lemma_bit(banks, k);
        }
        n += (banks >> k) & 1;
        k += 1;
    }
    n
}

/// The VP set of a sparse set whose valid-banks mask is `banks`, a word per bank of the VPs that
/// a partition can have: bank `k` from the input's word 4 + `rank(banks, k)` if `banks` has it, and
/// no VPs otherwise.
fn sparse(r: &CallRegs, input: &[u8], banks: u64, Ghost(regs): Ghost<Regs>) -> (t: [u64; VP_WORDS])
    requires
        agrees(*r, regs),
        child::ex_form(child::call_code(regs)),
        child::flush_failure(regs, Some(input@)) is None,
        !fast(child::control(regs)) ==> input.len() == 8 * child::flush_words(child::control(regs)),
        child::rank(banks as nat, 64) == child::variable_header(child::control(regs)),
    ensures
        forall|i: nat|
            i < MAX_VPS ==> (#[trigger] names(t, i) <==> child::set_targets(
                regs,
                input@,
                banks as nat,
            ).contains(i)),
{
    let (b0, n) = read_bank(r, input, banks, 0, 0, Ghost(regs));
    let (b1, n) = read_bank(r, input, banks, 1, n, Ghost(regs));
    let (b2, n) = read_bank(r, input, banks, 2, n, Ghost(regs));
    let (b3, _) = read_bank(r, input, banks, 3, n, Ghost(regs));
    let t = [b0, b1, b2, b3];
    proof {
        lemma_sparse(t, regs, input@, banks as nat);
    }
    t
}

/// Bank `k` of a sparse set whose valid-banks mask is `banks` (`bank`), with `n` the banks before
/// it, and the banks up to and including it.
fn read_bank(
    r: &CallRegs,
    input: &[u8],
    banks: u64,
    k: u64,
    n: u64,
    Ghost(regs): Ghost<Regs>,
) -> (b: (u64, u64))
    requires
        agrees(*r, regs),
        child::ex_form(child::call_code(regs)),
        child::flush_failure(regs, Some(input@)) is None,
        !fast(child::control(regs)) ==> input.len() == 8 * child::flush_words(child::control(regs)),
        child::rank(banks as nat, 64) == child::variable_header(child::control(regs)),
        k < 64,
        n as nat == child::rank(banks as nat, k as nat),
    ensures
        b.0 == bank(regs, input@, banks as nat, k as nat),
        b.1 as nat == child::rank(banks as nat, (k + 1) as nat),
{
    proof {
        lemma_bit(banks, k);
        lemma_rank(banks as nat, (k + 1) as nat, 64);
    }
    if (banks >> k) & 1 == 1 {
        (word(r, input, 4 + n, Ghost(regs)), n + 1)
    } else {
        (0, n)
    }
}

} // verus!
