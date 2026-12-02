// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the mailbox: bit facts about masks of kinds.

use vstd::prelude::*;

use super::protocol::MailboxProtocol::State;

verus! {

/// Every kind of `r` that's in `p` is still in `p | k`.
#[verifier::bit_vector]
proof fn lemma_or_keeps(r: u16, p: u16, k: u16)
    requires
        r & p == r,
    ensures
        r & (p | k) == r,
{
}

/// Every kind of `k` is in `p | k`.
#[verifier::bit_vector]
proof fn lemma_or_contains(k: u16, p: u16)
    ensures
        k & (p | k) == k,
{
}

/// Staging a request keeps every pending request's kinds pending, its own included.
pub(super) proof fn lemma_stage_keeps_pending(pre: State, post: State, kinds: u16)
    requires
        pre.invariant(),
        State::stage(pre, post, kinds),
    ensures
        post.untaken_pending(),
{
    assert forall|id: nat| #[trigger]
        post.requests.dom().contains(id) && post.pending_ids.contains(
            id,
        ) implies post.requests[id].0 & post.pending == post.requests[id].0 by {
        if id == pre.next_id {
            lemma_or_contains(kinds, pre.pending);
        } else {
            lemma_or_keeps(pre.requests[id].0, pre.pending, kinds);
        }
    }
}

} // verus!
