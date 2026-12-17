// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's remote TLB flush call (fast path 1, docs/abi.md, "Flushes"): where hv reads its input
//! (`span`) and what it asks for (`decode`), as hv-spec's `abi::child::call` has them after
//! `hv1_hypercall`. `decode` takes the forms whose targets are a processor mask; the `Ex` forms'
//! sparse VP sets come next (#2346). Nothing calls either until the flush calls are wired into the
//! run, so only their tests exercise them until then.

use vstd::prelude::*;

use hv_abi_verus::hypercall::status;
use hv_abi_verus::policy::tlfs_call_code::{
    FLUSH_VIRTUAL_ADDRESS_LIST, FLUSH_VIRTUAL_ADDRESS_LIST_EX, FLUSH_VIRTUAL_ADDRESS_SPACE,
    FLUSH_VIRTUAL_ADDRESS_SPACE_EX,
};
use hv_abi_verus::tlfs::flush_flags;
#[cfg(verus_only)]
use hv_spec::abi::{child, fast};
#[cfg(verus_only)]
use hv_spec::exit::flush::ChildCall;
use hv_spec::prim::Regs;

#[cfg(verus_only)]
use super::proofs::{lemma_code, lemma_flush_fields, lemma_mask};
#[cfg(verus_only)]
use super::spec::{agrees, models};
use super::{CallRegs, call_code, control, input_span, word};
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
        s matches Err(c) ==> forall|input: Option<Seq<u8>>|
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

/// The flush that a child's call of a form with a processor mask asks for, with `input`, what hv
/// read from its input page, empty for a fast call, once it passes `span`'s checks: a refused flag
/// fails it with `INVALID_PARAMETER`, its reps before the start index completed, and otherwise its
/// targets are the mask's VPs, or all with `HV_FLUSH_ALL_PROCESSORS`, and it completes its rep
/// count.
pub fn decode(r: &CallRegs, input: &[u8], Ghost(regs): Ghost<Regs>) -> (c: Call)
    requires
        agrees(*r, regs),
        child::flush_code(child::call_code(regs)),
        !child::ex_form(child::call_code(regs)),
        child::flush_failure(regs, Some(input@)) is None,
        !fast(child::control(regs)) ==> input.len() == 8 * child::flush_words(child::control(regs)),
    ensures
        models(c, child::call(regs, Some(input@))),
{
    let w = control(r, Ghost(regs));
    proof {
        lemma_code(w);
        lemma_flush_fields(w);
    }
    let flags = word(r, input, 1, Ghost(regs));
    let mask = word(r, input, 2, Ghost(regs));
    if flags & flush_flags::REFUSED != 0 {
        return Call::Failed {
            status: status::INVALID_PARAMETER.0,
            reps: ((w >> 48u64) & 0xfff) as u16,
        };
    }
    let targets = [mask, 0, 0, 0];
    proof {
        lemma_mask(targets, mask);
    }
    Call::Flush {
        targets,
        all: flags & flush_flags::ALL_PROCESSORS != 0,
        reps: ((w >> 32u64) & 0xfff) as u16,
    }
}

} // verus!
