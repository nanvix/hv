// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Bit facts about CPUID's topology fields, and what the list of the CPUs that hv runs on is.

use vstd::prelude::*;

use super::spec::*;

verus! {

/// No two CPUs that may be threads of one core both run root vCPUs: the bootstrap processor's
/// core runs none but it, and a core's first thread is the only one whose ID its core gives.
pub proof fn lemma_one_root(a: u32, b: u32, bsp: u32, thread_bits: Option<u32>)
    requires
        runs_root_with(a, bsp, thread_bits),
        runs_root_with(b, bsp, thread_bits),
        may_share_core(a, b, thread_bits),
    ensures
        a == b,
{
}

/// A pass keeps the list that it starts from as its prefix, lists each ID once if that list does,
/// and adds only IDs whose role is `root`.
pub proof fn lemma_pass(
    processors: Seq<u32>,
    root: bool,
    bsp: u32,
    thread_bits: Option<u32>,
    cap: nat,
    state: (Seq<u32>, nat),
)
    requires
        state.0.no_duplicates(),
    ensures
        ({
            let list = pass(processors, root, bsp, thread_bits, cap, state).0;
            &&& state.0.len() <= list.len()
            &&& forall|i: int| 0 <= i < state.0.len() ==> #[trigger] list[i] == state.0[i]
            &&& list.no_duplicates()
            &&& forall|i: int|
                state.0.len() <= i < list.len() ==> runs_root_with(
                    #[trigger] list[i],
                    bsp,
                    thread_bits,
                ) == root
        }),
    decreases processors.len(),
{
    if processors.len() > 0 {
        lemma_pass(processors.drop_last(), root, bsp, thread_bits, cap, state);
        let list = pass(processors.drop_last(), root, bsp, thread_bits, cap, state).0;
        let id = processors.last();
        if runs_root_with(id, bsp, thread_bits) == root && !list.contains(id) && list.len() < cap {
            let pushed = list.push(id);
            assert forall|i: int, j: int|
                0 <= i < pushed.len() && 0 <= j < pushed.len() && i != j implies pushed[i]
                != pushed[j] by {
                if j == list.len() {
                    assert(pushed[i] == list[i]);
                } else if i == list.len() {
                    assert(pushed[j] == list[j]);
                }
            }
        }
    }
}

/// `listing`'s list is `listed`: the bootstrap processor's ID, the first pass's, which run root
/// vCPUs, then the second's, which don't, each ID once.
pub proof fn lemma_listing(processors: Seq<u32>, bsp: u32, thread_bits: Option<u32>, cap: nat)
    ensures
        listed(listing(processors, bsp, thread_bits, cap).0, bsp, thread_bits),
{
    let start: (Seq<u32>, nat) = (seq![bsp], 0);
    lemma_pass(processors, true, bsp, thread_bits, cap, start);
    let roots = pass(processors, true, bsp, thread_bits, cap, start);
    lemma_pass(processors, false, bsp, thread_bits, cap, roots);
    let ids = listing(processors, bsp, thread_bits, cap).0;
    assert(ids[0] == roots.0[0]);
    assert forall|i: int, j: int|
        #![trigger ids[i], ids[j]]
        0 <= i < j < ids.len() && runs_root_with(ids[j], bsp, thread_bits) implies runs_root_with(
        ids[i],
        bsp,
        thread_bits,
    ) by {
        assert(ids[i] == roots.0[i]);
    }
}

/// A level's shift, EAX[4:0], is a valid shift of a 32-bit x2APIC ID.
#[verifier::bit_vector]
pub(super) proof fn lemma_shift_field(eax: u32)
    ensures
        eax & 0x1f < 32,
{
}

} // verus!
