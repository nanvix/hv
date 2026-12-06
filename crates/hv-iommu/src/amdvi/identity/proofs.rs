// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: inserting a range into sorted, disjoint ranges.

use vstd::prelude::*;

use crate::boot::{Frames, kept, sorted};

verus! {

/// The ranges `pre`, nonempty, sorted, disjoint, and below `bound`, with range `x` inserted at
/// `p`, where those before `p` end by `x`'s start and those from `p` on start at or after its end,
/// are still so, and hold the frames of `pre` and those of `x`.
pub proof fn lemma_inserted(pre: Seq<Frames>, post: Seq<Frames>, p: int, x: Frames, bound: u64)
    requires
        sorted(pre, bound),
        x.start < x.end <= bound,
        0 <= p <= pre.len(),
        post == pre.insert(p, x),
        forall|j: int| #![trigger pre[j]] 0 <= j < p ==> pre[j].end <= x.start,
        forall|j: int| #![trigger pre[j]] p <= j < pre.len() ==> x.end <= pre[j].start,
    ensures
        sorted(post, bound),
        forall|f: nat| #[trigger] kept(post, f) == (kept(pre, f) || x.start <= f < x.end),
{
    assert(post.len() == pre.len() + 1);
    assert forall|j: int| 0 <= j < post.len() implies #[trigger] post[j] == if j < p {
        pre[j]
    } else if j == p {
        x
    } else {
        pre[j - 1]
    } by {}
    assert forall|j: int| #![trigger post[j]] 0 <= j < post.len() implies post[j].start
        < post[j].end <= bound by {
        if j < p {
            assert(pre[j].start < pre[j].end);
        } else if j > p {
            assert(pre[j - 1].start < pre[j - 1].end);
        }
    }
    assert forall|j: int, k: int|
        #![trigger post[j], post[k]]
        0 <= j < k < post.len() implies post[j].end <= post[k].start by {
        if k < p {
            assert(pre[j].end <= pre[k].start);
        } else if k == p {
            assert(pre[j].end <= x.start);
        } else if j > p {
            assert(pre[j - 1].end <= pre[k - 1].start);
        } else if j == p {
            assert(x.end <= pre[k - 1].start);
        } else {
            assert(pre[j].end <= x.start);
            assert(x.end <= pre[k - 1].start);
        }
    }
    assert forall|f: nat| #[trigger] kept(post, f) == (kept(pre, f) || x.start <= f < x.end) by {
        if kept(post, f) {
            let j = choose|j: int|
                #![trigger post[j]]
                0 <= j < post.len() && post[j].start <= f < post[j].end;
            if j < p {
                assert(pre[j].start <= f < pre[j].end);
            } else if j > p {
                assert(pre[j - 1].start <= f < pre[j - 1].end);
            }
        }
        if kept(pre, f) {
            let j = choose|j: int|
                #![trigger pre[j]]
                0 <= j < pre.len() && pre[j].start <= f < pre[j].end;
            if j < p {
                assert(post[j] == pre[j]);
            } else {
                assert(post[j + 1] == pre[j]);
            }
        }
        if x.start <= f < x.end {
            assert(post[p] == x);
        }
    }
}

} // verus!
