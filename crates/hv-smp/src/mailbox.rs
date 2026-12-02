// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Generation-numbered per-CPU mailboxes for hv's cross-CPU requests (docs/PLAN.md §4.3).
//!
//! Each CPU has a mailbox that other CPUs post requests to. A request is a nonzero mask of kinds,
//! which hv assigns: posting ORs it into the mailbox's pending kinds and gives the request the
//! next generation. The target serves its mailbox in rounds: a round takes every pending kind at
//! once, and the target acks the round's generation once it's done with them. A request is acked
//! once an ack reaches its generation, so by then a round that took its kinds after it was posted
//! has finished. Requests that merge into one round are all taken at once, which suits NMI kicks:
//! NMIs merge too, so a kick only makes the target serve its mailbox, and senders kick again until
//! their request is acked.
//!
//! The mailbox follows the `MailboxProtocol` state machine, whose invariants say that the kinds of
//! every request that isn't acked are still pending or in the round in progress: an ack never
//! covers a request whose kinds weren't handed to the target. That's all that an ack proves. hv's
//! wiring acts on a round's kinds before it acks the round, but nothing here checks what the
//! target did with them. So a guarantee that rests on the target's action comes from that action's
//! own protocol: T4's TLB invalidation rests on the invariants of `hv-shootdown`, where each CPU
//! publishes the EPT generation that it last flushed, and kicks only bound how long a shootdown
//! waits.
//!
//! A busy flag lets only one service run at a time, so an NMI that arrives during a service on the
//! same CPU can't take or ack a round under it: `begin` refuses. The running service sees the
//! NMI's request instead, provided that it takes rounds until one comes back empty, and checks
//! `has_pending` after `end`.
//!
//! The word packs the generation (the upper 48 bits) and the pending kinds (the lower 16), so
//! posting and taking are single atomic operations. Generations never wrap: posting stops at
//! [`MAX_GENERATION`], which takes years even at a million requests per second.

use vstd::atomic_ghost::{AtomicBool, AtomicU64};
use vstd::atomic_with_ghost;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
mod protocol;
#[cfg(verus_keep_ghost)]
mod spec;
#[cfg(test)]
mod tests;

use protocol::MailboxProtocol;

verus! {

/// The last generation that a request can get.
pub const MAX_GENERATION: u64 = 0xffff_ffff_ffff;

/// The word's bits that hold the pending kinds.
const KINDS: u64 = 0xffff;

/// The word's bits that hold the generation.
const GENERATION: u64 = 0xffff_ffff_ffff_0000;

struct_with_invariants! {
    /// A CPU's mailbox.
    pub struct Mailbox {
        word: AtomicU64<_, (MailboxProtocol::posted, MailboxProtocol::pending), _>,
        acked: AtomicU64<_, MailboxProtocol::acked, _>,
        busy: AtomicBool<_, Option<(MailboxProtocol::taken, MailboxProtocol::round)>, _>,
        // Only ghost code reads it, and plain builds erase ghost code.
        #[allow(dead_code)]
        instance: Tracked<MailboxProtocol::Instance>,
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        invariant on word with (instance)
            is (v: u64, g: (MailboxProtocol::posted, MailboxProtocol::pending)) {
            &&& g.0.instance_id() == instance@.id()
            &&& g.1.instance_id() == instance@.id()
            &&& g.0.value() == (v >> 16) as nat
            &&& g.1.value() == v & 0xffff
        }

        invariant on acked with (instance) is (v: u64, g: MailboxProtocol::acked) {
            g.instance_id() == instance@.id() && g.value() == v as nat
        }

        invariant on busy with (instance)
            is (v: bool, g: Option<(MailboxProtocol::taken, MailboxProtocol::round)>) {
            &&& v == g is None
            &&& g is Some ==> {
                &&& (g->0).0.instance_id() == instance@.id()
                &&& (g->0).1.instance_id() == instance@.id()
                &&& (g->0).1.value() is None
            }
        }
    }
}

/// A request posted to a mailbox: the sender polls it with [`Request::is_acked`].
pub struct Request<'a> {
    mailbox: &'a Mailbox,
    generation: u64,
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    token: Tracked<MailboxProtocol::requests>,
}

/// The right to serve a mailbox, between rounds. [`Service::end`] gives it up.
#[must_use]
pub struct Service<'a> {
    mailbox: &'a Mailbox,
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    tokens: Tracked<(MailboxProtocol::taken, MailboxProtocol::round)>,
}

/// A round in progress: [`Round::ack`] finishes it, once its kinds are handled.
#[must_use]
pub struct Round<'a> {
    mailbox: &'a Mailbox,
    generation: u64,
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    tokens: Tracked<(MailboxProtocol::taken, MailboxProtocol::round)>,
}

impl Mailbox {
    /// An empty mailbox.
    pub const fn new() -> (mailbox: Self) {
        let tracked (
            Tracked(instance),
            Tracked(posted),
            Tracked(pending),
            Tracked(acked),
            Tracked(taken),
            Tracked(round),
            _,
        ) = MailboxProtocol::Instance::initialize();
        proof {
            proofs::lemma_empty_word();
        }
        let instance = Tracked(instance);
        let word = AtomicU64::new(Ghost(instance), 0, Tracked((posted, pending)));
        let acked = AtomicU64::new(Ghost(instance), 0, Tracked(acked));
        let busy = AtomicBool::new(Ghost(instance), false, Tracked(Some((taken, round))));
        Mailbox { word, acked, busy, instance }
    }

    /// Posts a request for `kinds`. Once the generations run out, it spins for good.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn post(&self, kinds: u16) -> (request: Request<'_>)
        requires
            kinds != 0,
        ensures
            request.mailbox() == *self,
            request.kinds() == kinds as u64,
    {
        proof {
            use_type_invariant(self);
        }
        let mut word = atomic_with_ghost!(&self.word => load(); ghost g => {});
        loop
            invariant
                self.wf(),
        {
            let generation = word >> 16;
            if generation < MAX_GENERATION {
                let next = ((generation + 1) << 16) | (word & KINDS) | kinds as u64;
                let tracked mut token: Option<MailboxProtocol::requests> = None;
                let result =
                    atomic_with_ghost!(
                    &self.word => compare_exchange(word, next);
                    returning result;
                    ghost g => {
                        if result is Ok {
                            proofs::lemma_request_word(word, kinds as u64);
                            token = Some(
                                self.instance.borrow().request(kinds as u64, &mut g.0, &mut g.1),
                            );
                        }
                    }
                );
                match result {
                    Ok(_) => {
                        let tracked token = token.tracked_unwrap();
                        return Request {
                            mailbox: self,
                            generation: generation + 1,
                            token: Tracked(token),
                        };
                    },
                    Err(current) => word = current,
                }
            } else {
                word = atomic_with_ghost!(&self.word => load(); ghost g => {});
            }
        }
    }

    /// Whether any request waits for a round.
    pub fn has_pending(&self) -> bool {
        proof {
            use_type_invariant(self);
        }
        let word = atomic_with_ghost!(&self.word => load(); ghost g => {});
        word & KINDS != 0
    }

    /// Starts serving the mailbox, unless a service is already running.
    pub fn begin(&self) -> (service: Option<Service<'_>>)
        ensures
            service matches Some(service) ==> service.mailbox() == *self,
    {
        proof {
            use_type_invariant(self);
        }
        let tracked mut tokens: Option<(MailboxProtocol::taken, MailboxProtocol::round)> = None;
        let busy =
            atomic_with_ghost!(
            &self.busy => swap(true);
            returning busy;
            ghost g => {
                tokens = g;
                g = None;
            }
        );
        if busy {
            None
        } else {
            let tracked tokens = tokens.tracked_unwrap();
            Some(Service { mailbox: self, tokens: Tracked(tokens) })
        }
    }
}

impl Default for Mailbox {
    fn default() -> (mailbox: Self) {
        Self::new()
    }
}

impl<'a> Request<'a> {
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        &&& self.mailbox.wf()
        &&& self.token@.instance_id() == self.mailbox.instance@.id()
        &&& self.token@.key() == self.generation as nat
    }

    /// Whether the target has acked the request: a round that took its kinds has finished.
    pub fn is_acked(&self) -> bool {
        proof {
            use_type_invariant(self);
        }
        let acked = atomic_with_ghost!(&self.mailbox.acked => load(); ghost g => {});
        acked >= self.generation
    }
}

impl<'a> Service<'a> {
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        &&& self.mailbox.wf()
        &&& self.tokens@.0.instance_id() == self.mailbox.instance@.id()
        &&& self.tokens@.1.instance_id() == self.mailbox.instance@.id()
        &&& self.tokens@.1.value() is None
    }

    /// Takes every pending kind as a round. The kinds are 0 if no request is pending.
    pub fn take(self) -> (res: (Round<'a>, u16))
        ensures
            res.0.mailbox() == self.mailbox(),
            res.0.kinds() == res.1 as u64,
    {
        proof {
            use_type_invariant(&self);
        }
        let mailbox = self.mailbox;
        let tracked (mut taken, mut round) = self.tokens.get();
        let word =
            atomic_with_ghost!(
            &mailbox.word => fetch_and(GENERATION);
            returning word;
            ghost g => {
                proofs::lemma_take_word(word);
                mailbox.instance.borrow().take(&g.0, &mut g.1, &mut taken, &mut round);
            }
        );
        let round = Round { mailbox, generation: word >> 16, tokens: Tracked((taken, round)) };
        (round, (word & KINDS) as u16)
    }

    /// Stops serving the mailbox.
    pub fn end(self) {
        proof {
            use_type_invariant(&self);
        }
        let mailbox = self.mailbox;
        let tracked tokens = self.tokens.get();
        atomic_with_ghost!(
            &mailbox.busy => store(false);
            ghost g => {
                g = Some(tokens);
            }
        );
    }
}

impl<'a> Round<'a> {
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        &&& self.mailbox.wf()
        &&& self.tokens@.0.instance_id() == self.mailbox.instance@.id()
        &&& self.tokens@.1.instance_id() == self.mailbox.instance@.id()
        &&& self.tokens@.0.value() == self.generation as nat
        &&& self.tokens@.1.value() is Some
    }

    /// Acks the round, once the target is done with its kinds, and returns the service. Nothing
    /// checks what the target did with them.
    pub fn ack(self) -> (service: Service<'a>)
        ensures
            service.mailbox() == self.mailbox(),
    {
        proof {
            use_type_invariant(&self);
        }
        let mailbox = self.mailbox;
        let tracked (taken, mut round) = self.tokens.get();
        atomic_with_ghost!(
            &mailbox.acked => store(self.generation);
            ghost g => {
                mailbox.instance.borrow().ack(&mut g, &taken, &mut round);
            }
        );
        Service { mailbox, tokens: Tracked((taken, round)) }
    }
}

} // verus!
