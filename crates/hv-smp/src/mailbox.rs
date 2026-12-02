// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Generation-numbered per-CPU mailboxes for hv's cross-CPU requests (docs/PLAN.md §4.3).
//!
//! Each CPU has a mailbox that other CPUs post requests to. A request is a nonzero mask of kinds,
//! which hv assigns: posting ORs it into the mailbox's pending kinds. The target serves its mailbox
//! in numbered rounds: a round starts, which gives it the next number, then takes every pending
//! kind at once, and the target acks the round's number once it's done with them. The round
//! numbers are the generations. Once its kinds are pending, a request notes the number of the
//! latest round that started, and it's acked once an ack passes that number: the acked round
//! started after the request's kinds were pending, so by then a round that took them has finished.
//! Requests that merge into one round are all taken at once, which suits NMI kicks: NMIs merge
//! too, so a kick only makes the target serve its mailbox, and senders kick again until their
//! request is acked.
//!
//! The mailbox follows the `MailboxProtocol` state machine, whose invariants say that the kinds of
//! every acked request were taken by a round that has finished: an ack never covers a request
//! whose kinds weren't handed to the target. That's all that an ack proves. hv's wiring acts on a
//! round's kinds before it acks the round, but nothing here checks what the target did with them.
//! So a guarantee that rests on the target's action comes from that action's own protocol: T4's
//! TLB invalidation rests on the invariants of `hv-shootdown`, where each CPU publishes the EPT
//! generation that it last flushed, and kicks only bound how long a shootdown waits.
//!
//! A busy flag lets only one service run at a time, so an NMI that arrives during a service on the
//! same CPU can't take or ack a round under it: `begin` refuses, and records the refusal. The
//! running service serves the NMI's request instead, provided that it takes rounds until one comes
//! back empty, and serves again while `has_pending` says so after `end`. A refusal counts as
//! pending until the next round begins, because a request waits for a round that starts after it
//! noted the latest number, and a round of the running service may have taken its kinds before
//! that: its sender's kick, which comes after the note, then gets a round that begins after the
//! refusal.
//!
//! Round numbers are 64-bit, and only the service advances them, so they never wrap: once
//! 2^64 - 1 rounds have started, which takes centuries even at a billion rounds a second, rounds
//! keep the last number, and the target acks no request posted from then on.

use vstd::atomic_ghost::{AtomicBool, AtomicU16, AtomicU64};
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

/// The tokens that the pending kinds' atomic holds.
type Staging = (MailboxProtocol::pending, MailboxProtocol::pending_ids, MailboxProtocol::next_id);

/// The tokens that the mailbox's service holds.
type Serving = (MailboxProtocol::serving, MailboxProtocol::round, MailboxProtocol::round_ids);

struct_with_invariants! {
    /// A CPU's mailbox.
    pub struct Mailbox {
        kinds: AtomicU16<_, Staging, _>,
        started: AtomicU64<_, MailboxProtocol::started, _>,
        acked: AtomicU64<_, (MailboxProtocol::acked, MailboxProtocol::done_ids), _>,
        busy: AtomicBool<_, Option<Serving>, _>,
        /// Whether `begin` refused a service since the latest round began.
        refused: AtomicBool<_, (), _>,
        // Only ghost code reads it, and plain builds erase ghost code.
        #[allow(dead_code)]
        instance: Tracked<MailboxProtocol::Instance>,
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        invariant on kinds with (instance) is (v: u16, g: Staging) {
            &&& g.0.instance_id() == instance@.id()
            &&& g.1.instance_id() == instance@.id()
            &&& g.2.instance_id() == instance@.id()
            &&& g.0.value() == v
        }

        invariant on started with (instance) is (v: u64, g: MailboxProtocol::started) {
            g.instance_id() == instance@.id() && g.value() == v as nat
        }

        invariant on acked with (instance)
            is (v: u64, g: (MailboxProtocol::acked, MailboxProtocol::done_ids)) {
            &&& g.0.instance_id() == instance@.id()
            &&& g.1.instance_id() == instance@.id()
            &&& g.0.value() == v as nat
        }

        invariant on busy with (instance) is (v: bool, g: Option<Serving>) {
            &&& v == g is None
            &&& g is Some ==> {
                &&& (g->0).0.instance_id() == instance@.id()
                &&& (g->0).1.instance_id() == instance@.id()
                &&& (g->0).2.instance_id() == instance@.id()
                &&& (g->0).1.value() is None
            }
        }

        invariant on refused is (v: bool, g: ()) {
            true
        }
    }
}

/// A request posted to a mailbox: the sender polls it with [`Request::is_acked`].
pub struct Request<'a> {
    mailbox: &'a Mailbox,
    /// The number of the latest round that started once the request's kinds were pending.
    after: u64,
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    token: Tracked<MailboxProtocol::requests>,
}

/// The right to serve a mailbox, between rounds. [`Service::end`] gives it up.
#[must_use]
pub struct Service<'a> {
    mailbox: &'a Mailbox,
    /// The number of the latest round that started.
    started: u64,
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    tokens: Tracked<Serving>,
}

/// A round in progress: [`Round::ack`] finishes it, once its kinds are handled.
#[must_use]
pub struct Round<'a> {
    mailbox: &'a Mailbox,
    number: u64,
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    tokens: Tracked<Serving>,
}

impl Mailbox {
    /// An empty mailbox.
    pub const fn new() -> (mailbox: Self) {
        let tracked (
            Tracked(instance),
            Tracked(pending),
            Tracked(pending_ids),
            Tracked(next_id),
            Tracked(started),
            Tracked(serving),
            Tracked(round),
            Tracked(round_ids),
            Tracked(acked),
            Tracked(done_ids),
            _,
        ) = MailboxProtocol::Instance::initialize();
        let instance = Tracked(instance);
        let kinds = AtomicU16::new(Ghost(instance), 0, Tracked((pending, pending_ids, next_id)));
        let started = AtomicU64::new(Ghost(instance), 0, Tracked(started));
        let acked = AtomicU64::new(Ghost(instance), 0, Tracked((acked, done_ids)));
        let busy = AtomicBool::new(
            Ghost(instance),
            false,
            Tracked(Some((serving, round, round_ids))),
        );
        let refused = AtomicBool::new(Ghost(()), false, Tracked(()));
        Mailbox { kinds, started, acked, busy, refused, instance }
    }

    /// Posts a request for `kinds`.
    pub fn post(&self, kinds: u16) -> (request: Request<'_>)
        requires
            kinds != 0,
        ensures
            request.mailbox() == *self,
            request.kinds() == kinds,
    {
        proof {
            use_type_invariant(self);
        }
        let tracked mut staged: Option<MailboxProtocol::requests> = None;
        atomic_with_ghost!(
            &self.kinds => fetch_or(kinds);
            ghost g => {
                staged = Some(self.instance.borrow().stage(kinds, &mut g.0, &mut g.1, &mut g.2));
            }
        );
        let tracked staged = staged.tracked_unwrap();
        let ghost id = staged.key();
        let tracked mut noted: Option<MailboxProtocol::requests> = None;
        let after =
            atomic_with_ghost!(
            &self.started => load();
            ghost g => {
                noted = Some(self.instance.borrow().note(id, &g, staged));
            }
        );
        let tracked noted = noted.tracked_unwrap();
        Request { mailbox: self, after, token: Tracked(noted) }
    }

    /// Whether a request may wait for a round: some kinds are pending, or `begin` refused a
    /// service since the latest round began.
    pub fn has_pending(&self) -> bool {
        proof {
            use_type_invariant(self);
        }
        let kinds = atomic_with_ghost!(&self.kinds => load(); ghost g => {});
        let refused = atomic_with_ghost!(&self.refused => load(); ghost g => {});
        kinds != 0 || refused
    }

    /// Starts serving the mailbox, unless a service is already running.
    pub fn begin(&self) -> (service: Option<Service<'_>>)
        ensures
            service matches Some(service) ==> service.mailbox() == *self,
    {
        proof {
            use_type_invariant(self);
        }
        let tracked mut tokens: Option<Serving> = None;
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
            atomic_with_ghost!(&self.refused => store(true); ghost g => {});
            None
        } else {
            let tracked tokens = tokens.tracked_unwrap();
            let started =
                atomic_with_ghost!(
                &self.started => load();
                ghost g => {
                    self.instance.borrow().serving_started(&g, &tokens.0);
                }
            );
            Some(Service { mailbox: self, started, tokens: Tracked(tokens) })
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
        &&& self.token@.value().1 == Some(self.after as nat)
    }

    /// Whether the target has acked the request: a round that took its kinds has finished.
    pub fn is_acked(&self) -> bool {
        proof {
            use_type_invariant(self);
        }
        // The protocol checks the comparison: when it holds, a finished round took the kinds.
        let ghost id = self.token@.key();
        let acked =
            atomic_with_ghost!(
            &self.mailbox.acked => load();
            returning acked;
            ghost g => {
                if acked > self.after {
                    self.mailbox.instance.borrow().finished(id, &g.0, &g.1, self.token.borrow());
                    assert(g.1.value().contains(id));
                }
            }
        );
        acked > self.after
    }
}

impl<'a> Service<'a> {
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        &&& self.mailbox.wf()
        &&& self.tokens@.0.instance_id() == self.mailbox.instance@.id()
        &&& self.tokens@.1.instance_id() == self.mailbox.instance@.id()
        &&& self.tokens@.2.instance_id() == self.mailbox.instance@.id()
        &&& self.tokens@.0.value() == self.started as nat
        &&& self.tokens@.1.value() is None
    }

    /// Starts a round, which takes every pending kind. The kinds are 0 if no request is pending.
    pub fn take(self) -> (res: (Round<'a>, u16))
        ensures
            res.0.mailbox() == self.mailbox(),
            res.0.kinds() == res.1,
    {
        proof {
            use_type_invariant(&self);
        }
        let mailbox = self.mailbox;
        let tracked (mut serving, mut round, mut round_ids) = self.tokens.get();
        let mut number = self.started;
        // The round begins after this, so it serves what an earlier refusal stood for. A refusal
        // that comes after it stays, and costs one more round.
        atomic_with_ghost!(&mailbox.refused => store(false); ghost g => {});
        // The round starts before it takes the pending kinds, so it takes the kinds of every
        // request that noted an earlier number.
        if number < u64::MAX {
            atomic_with_ghost!(
                &mailbox.started => store(number + 1);
                ghost g => {
                    mailbox.instance.borrow().start(&mut g, &mut serving, &round);
                }
            );
            number += 1;
        }
        let kinds =
            atomic_with_ghost!(
            &mailbox.kinds => swap(0);
            ghost g => {
                mailbox.instance.borrow().take(&mut g.0, &mut g.1, &mut round, &mut round_ids);
            }
        );
        (Round { mailbox, number, tokens: Tracked((serving, round, round_ids)) }, kinds)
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
        &&& self.tokens@.2.instance_id() == self.mailbox.instance@.id()
        &&& self.tokens@.0.value() == self.number as nat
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
        let tracked (serving, mut round, mut round_ids) = self.tokens.get();
        atomic_with_ghost!(
            &mailbox.acked => store(self.number);
            ghost g => {
                mailbox.instance.borrow().ack(&serving, &mut round, &mut round_ids, &mut g.0, &mut g.1);
            }
        );
        Service { mailbox, started: self.number, tokens: Tracked((serving, round, round_ids)) }
    }
}

} // verus!
