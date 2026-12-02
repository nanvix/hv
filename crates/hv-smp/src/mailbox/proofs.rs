// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the mailbox: bit facts about masks of kinds and about the mailbox's word.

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

/// An empty mailbox's word: generation 0, and no pending kinds.
#[verifier::bit_vector]
pub(super) proof fn lemma_empty_word()
    ensures
        0u64 >> 16 == 0,
        0u64 & 0xffff == 0,
{
}

/// A request's word: the next generation above the pending kinds, the new ones included.
#[verifier::bit_vector]
pub(super) proof fn lemma_request_word(word: u64, kinds: u64)
    requires
        word >> 16 < 0xffff_ffff_ffff,
        kinds <= 0xffff,
    ensures
        ((add(word >> 16, 1) << 16) | (word & 0xffff) | kinds) >> 16 == add(word >> 16, 1),
        ((add(word >> 16, 1) << 16) | (word & 0xffff) | kinds) & 0xffff == (word & 0xffff) | kinds,
{
}

/// Taking a round clears the word's pending kinds and keeps its generation.
#[verifier::bit_vector]
pub(super) proof fn lemma_take_word(word: u64)
    ensures
        (word & 0xffff_ffff_ffff_0000) >> 16 == word >> 16,
        (word & 0xffff_ffff_ffff_0000) & 0xffff == 0,
        word & 0xffff <= 0xffff,
{
}

} // verus!
