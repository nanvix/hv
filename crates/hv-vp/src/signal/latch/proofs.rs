// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the latch: its word holds a summary exactly, a summary grows by `then`, and the
//! signals that a CPU takes while it parks run its root vCPU as they come.

use vstd::prelude::*;

use hv_virt::guest::spec::Guest;
use hv_virt::signal::ApSignal;

use super::super::spec::{run, summary};
use super::super::{Init, Pending};
use super::INIT;

verus! {

/// The INIT bit `i`, or 0, and a SIPI's vector `v` come back out of the word that holds them.
#[verifier::bit_vector]
proof fn lemma_bits(i: u32, v: u32)
    requires
        i == 0 || i == 0x200,
        v <= 0xff,
    ensures
        (i | (0x100 | v)) & 0x200 == i,
        (i | (0x100 | v)) & 0x100 != 0,
        (i | (0x100 | v)) & 0xff == v,
        (i | 0) & 0x200 == i,
        (i | 0) & 0x100 == 0,
{
}

/// A latch word holds its signals exactly: it decodes to them.
pub(super) proof fn lemma_word(p: Pending)
    ensures
        Pending::from_word(p.word()) == p,
{
    let i: u32 = if p.init {
        INIT
    } else {
        0
    };
    match p.sipi {
        Some(vector) => lemma_bits(i, vector as u32),
        None => lemma_bits(i, 0),
    }
}

/// No signals make the word 0.
pub(super) proof fn lemma_none_word()
    ensures
        Pending::NONE.word() == 0,
{
    assert(0u32 | 0u32 == 0u32) by (bit_vector);
}

/// A signal after `signals` turns their summary into the summary of both.
pub(super) proof fn lemma_summary_push(signals: Seq<ApSignal>, s: ApSignal)
    ensures
        summary(signals.push(s)) == summary(signals).then(s),
{
    assert(signals.push(s).drop_last() =~= signals);
}

/// Running a vCPU through `earlier` and then `later` runs it through both, in order.
pub(super) proof fn lemma_run_append(
    g: Guest,
    earlier: Seq<ApSignal>,
    later: Seq<ApSignal>,
    signature: u32,
    i: Init,
)
    ensures
        run(g, earlier + later, signature, i) == run(
            run(g, earlier, signature, i),
            later,
            signature,
            i,
        ),
    decreases later.len(),
{
    if later.len() == 0 {
        assert(earlier + later =~= earlier);
    } else {
        lemma_run_append(g, earlier, later.drop_last(), signature, i);
        assert((earlier + later).drop_last() =~= earlier + later.drop_last());
    }
}

/// A take after `before` adds its signals to what the taker took since `start`.
pub(super) proof fn lemma_taken_since(
    start: Seq<ApSignal>,
    before: Seq<ApSignal>,
    after: Seq<ApSignal>,
)
    requires
        start.is_prefix_of(before),
        before.is_prefix_of(after),
    ensures
        start.is_prefix_of(after),
        after.skip(start.len() as int) =~= before.skip(start.len() as int) + after.skip(
            before.len() as int,
        ),
{
    assert(start =~= after.subrange(0, start.len() as int));
}

} // verus!
