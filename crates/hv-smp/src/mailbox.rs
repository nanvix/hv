// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Generation-numbered per-CPU mailboxes for hv's cross-CPU requests (docs/PLAN.md §4.3).
//!
//! Each CPU has a mailbox that other CPUs post requests to. A request is a nonzero mask of kinds,
//! which hv assigns: posting ORs it into the mailbox's pending kinds and gives the request the
//! next generation. The target serves its mailbox in rounds: a round takes every pending kind at
//! once, the target handles them, and then it acks the round's generation. A request is acked
//! once an ack reaches its generation, so by then a round that took its kinds after it was posted
//! has been handled. Requests that merge into one round are all handled once, which suits NMI
//! kicks: NMIs merge too, so a kick only makes the target serve its mailbox, and senders kick
//! again until their request is acked.
//!
//! The mailbox follows the `MailboxProtocol` state machine, whose invariants say that the kinds of
//! every request that isn't acked are still pending or in the round in progress: an ack never
//! covers a request whose kinds weren't handed to the target.

#[cfg(verus_keep_ghost)]
mod proofs;
mod protocol;
