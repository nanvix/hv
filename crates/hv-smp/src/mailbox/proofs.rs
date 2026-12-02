// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the mailbox's protocol: bit facts about masks of kinds.

use vstd::prelude::*;

use super::protocol::MailboxProtocol::State;

verus! {

/// Every kind of `r` that's in `p` is still in `p | k`.
#[verifier::bit_vector]
proof fn lemma_or_keeps(r: u64, p: u64, k: u64)
    requires
        r & p == r,
    ensures
        r & (p | k) == r,
{
}

/// Every kind of `k` is in `p | k`.
#[verifier::bit_vector]
proof fn lemma_or_contains(k: u64, p: u64)
    ensures
        k & (p | k) == k,
{
}

/// A request keeps every untaken request's kinds pending, its own included.
pub(super) proof fn lemma_request_keeps_pending(pre: State, post: State, kinds: u64)
    requires
        pre.invariant(),
        State::request(pre, post, kinds),
    ensures
        post.untaken_pending(),
{
    assert forall|g: nat| #[trigger]
        post.requests.dom().contains(g) && g > post.taken implies post.requests[g] & post.pending
        == post.requests[g] by {
        if g == post.posted {
            lemma_or_contains(kinds, pre.pending);
        } else {
            lemma_or_keeps(pre.requests[g], pre.pending, kinds);
        }
    }
}

} // verus!
