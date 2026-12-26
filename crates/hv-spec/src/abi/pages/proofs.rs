// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Each page that hv's stores write holds its bytes afterwards, whatever its frame held before.

use vstd::prelude::*;

use super::*;

verus! {

/// The first stores of `tsc_stores`: the invalid sequence number, the scale, and the zeros of the
/// first `n` words after it.
pub open spec fn tsc_prefix(scale: u64, n: nat) -> Seq<(nat, u64)> {
    seq![(0nat, SEQUENCE_INVALID as u64), (1nat, scale)] + Seq::new(
        n,
        |j: int| ((j + 2) as nat, 0u64),
    )
}

/// Page `page` after the stores `tsc_prefix(scale, n)`: the invalid sequence number in word 0, the
/// scale in word 1, zeros in the next `n` words, and the page's own words after them.
pub proof fn lemma_tsc_prefix(page: Seq<u64>, scale: u64, n: nat)
    requires
        page.len() == PAGE_WORDS,
        n <= PAGE_WORDS - 2,
    ensures
        stored(page, tsc_prefix(scale, n)) == Seq::new(
            PAGE_WORDS,
            |j: int|
                if j == 0 {
                    SEQUENCE_INVALID as u64
                } else if j == 1 {
                    scale
                } else if j < n + 2 {
                    0u64
                } else {
                    page[j]
                },
        ),
    decreases n,
{
    let prefix = tsc_prefix(scale, n);
    if n == 0 {
        assert(prefix.drop_last() =~= seq![(0nat, SEQUENCE_INVALID as u64)]);
        assert(seq![(0nat, SEQUENCE_INVALID as u64)].drop_last() =~= Seq::<(nat, u64)>::empty());
        reveal_with_fuel(stored, 3);
    } else {
        assert(prefix.drop_last() =~= tsc_prefix(scale, (n - 1) as nat));
        lemma_tsc_prefix(page, scale, (n - 1) as nat);
    }
    assert(stored(page, prefix) =~= Seq::new(
        PAGE_WORDS,
        |j: int|
            if j == 0 {
                SEQUENCE_INVALID as u64
            } else if j == 1 {
                scale
            } else if j < n + 2 {
                0u64
            } else {
                page[j]
            },
    ));
}

/// Any page, after hv's stores of a reference TSC page with sequence number `sequence` and scale
/// `scale`, holds that page, whatever it held before.
pub proof fn lemma_tsc_stores(page: Seq<u64>, sequence: u32, scale: u64)
    requires
        page.len() == PAGE_WORDS,
    ensures
        stored(page, tsc_stores(sequence, scale)) == tsc_page(sequence, scale),
        tsc_stores(sequence, scale)[0] == (0nat, SEQUENCE_INVALID as u64),
        tsc_stores(sequence, scale).last() == (0nat, sequence as u64),
{
    reveal(tsc_stores);
    let stores = tsc_stores(sequence, scale);
    assert(stores.drop_last() =~= tsc_prefix(scale, (PAGE_WORDS - 2) as nat));
    lemma_tsc_prefix(page, scale, (PAGE_WORDS - 2) as nat);
    assert(stored(page, stores) =~= tsc_page(sequence, scale));
}

/// Page `page` after stores to consecutive words from word `base` on, each once: those words hold
/// the stores' values, and the others the page's.
pub proof fn lemma_stored_run(page: Seq<u64>, stores: Seq<(nat, u64)>, base: nat)
    requires
        base + stores.len() <= page.len(),
        forall|k: int| 0 <= k < stores.len() ==> #[trigger] stores[k].0 == base + k,
    ensures
        stored(page, stores) == Seq::new(
            page.len(),
            |j: int|
                if base <= j < base + stores.len() {
                    stores[j - base].1
                } else {
                    page[j]
                },
        ),
    decreases stores.len(),
{
    if stores.len() > 0 {
        let rest = stores.drop_last();
        assert forall|k: int| 0 <= k < rest.len() implies #[trigger] rest[k].0 == base + k by {
            assert(rest[k] == stores[k]);
        }
        lemma_stored_run(page, rest, base);
    }
    assert(stored(page, stores) =~= Seq::new(
        page.len(),
        |j: int|
            if base <= j < base + stores.len() {
                stores[j - base].1
            } else {
                page[j]
            },
    ));
}

/// Any page, after hv's stores of the hypercall page with hypercall instruction `i`, holds that
/// page, whatever it held before.
pub proof fn lemma_hypercall_stores(page: Seq<u64>, i: [u8; 3])
    requires
        page.len() == PAGE_WORDS,
    ensures
        stored(page, hypercall_stores(i)) == hypercall_words(i),
{
    reveal(hypercall_stores);
    lemma_stored_run(page, hypercall_stores(i), 0);
    assert(stored(page, hypercall_stores(i)) =~= hypercall_words(i));
}

} // verus!
