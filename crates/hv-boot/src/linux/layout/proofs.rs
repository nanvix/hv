// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What placing an object clear of the taken spans says about each of them.

use vstd::prelude::*;

use super::spec::apart;
use crate::linux::place::Span;

verus! {

/// `span` shares no address with any of the six spans of `taken`.
pub proof fn lemma_clear(taken: Seq<Span>, span: Span)
    requires
        taken.len() == 6,
        forall|j: int|
            0 <= j < taken.len() ==> !#[trigger] taken[j].overlaps(
                span.start as int,
                span.end as int,
            ),
    ensures
        apart(span, taken[0]),
        apart(span, taken[1]),
        apart(span, taken[2]),
        apart(span, taken[3]),
        apart(span, taken[4]),
        apart(span, taken[5]),
{
    assert(!taken[0].overlaps(span.start as int, span.end as int));
    assert(!taken[1].overlaps(span.start as int, span.end as int));
    assert(!taken[2].overlaps(span.start as int, span.end as int));
    assert(!taken[3].overlaps(span.start as int, span.end as int));
    assert(!taken[4].overlaps(span.start as int, span.end as int));
    assert(!taken[5].overlaps(span.start as int, span.end as int));
}

} // verus!
