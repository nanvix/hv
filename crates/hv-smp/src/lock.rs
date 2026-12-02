// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A ticket spinlock.
//!
//! A CPU takes the lock by taking a ticket, the current value of the `next` counter, and spinning
//! until the `serving` counter reaches it; it releases the lock by advancing `serving`. CPUs get
//! the lock in the order of their tickets.
//!
//! Two rules keep a CPU from spinning on a lock that it holds itself:
//! - hv runs with interrupts disabled (`RFLAGS.IF = 0`) whenever it holds a lock, as it always
//!   does: an interrupt handler that took the lock while it interrupted the holder would spin for
//!   good, and so would its CPU's ticket.
//! - Nothing that can interrupt a holder on its own CPU takes a lock: not the NMI and #MC
//!   handlers, and not the paths that report a fatal exception or a panic and stop hv. They log,
//!   so hv's log writes their records without its lock.
//!
//! The lock follows the `TicketProtocol` state machine: each counter's atomic carries the
//! protocol's token for that counter, a waiter holds its ticket's token, and the holder holds the
//! `holder` token together with the permission to the protected value, which nobody else can have
//! meanwhile. The proofs cover mutual exclusion and the value's invariant, not progress.
//!
//! Tickets come from a compare-and-swap that never moves `next` past `u64::MAX`, so the counters
//! never wrap around: a wrapped counter would hand out a ticket that's already being served. The
//! price is that the lock stops granting tickets after 2^64 - 1 acquisitions, which takes
//! centuries.

use hv_intrinsics::cpu;
use vstd::atomic_ghost::AtomicU64;
use vstd::atomic_with_ghost;
use vstd::cell::pcell::{PCell, PointsTo};
use vstd::prelude::*;

mod protocol;
#[cfg(verus_keep_ghost)]
mod spec;
#[cfg(test)]
mod tests;

use protocol::TicketProtocol;

verus! {

/// A property of a lock's protected value that holds whenever nobody holds the lock.
pub trait LockInvariant<T> {
    spec fn inv(value: T) -> bool;
}

/// The invariant that every value satisfies.
pub struct Unconstrained;

impl<T> LockInvariant<T> for Unconstrained {
    open spec fn inv(value: T) -> bool {
        true
    }
}

struct_with_invariants! {
    /// A ticket spinlock that protects a value of type `T`, with the invariant `I`. Dropping the
    /// lock doesn't drop the value: [`TicketLock::into_inner`] returns it.
    pub struct TicketLock<T, I: LockInvariant<T>> {
        cell: PCell<T>,
        next: AtomicU64<_, TicketProtocol::next<T, I>, _>,
        serving: AtomicU64<_, TicketProtocol::serving<T, I>, _>,
        // Only ghost code reads it, and plain builds erase ghost code.
        #[allow(dead_code)]
        instance: Tracked<TicketProtocol::Instance<T, I>>,
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        invariant on next with (instance) is (v: u64, g: TicketProtocol::next<T, I>) {
            g.instance_id() == instance@.id() && g.value() == v
        }

        invariant on serving with (instance) is (v: u64, g: TicketProtocol::serving<T, I>) {
            g.instance_id() == instance@.id() && g.value() == v
        }

        predicate {
            self.instance@.cell() == self.cell.id()
        }
    }
}

/// Exclusive access to the value that a [`TicketLock`] protects. Dropping a guard doesn't release
/// the lock: [`Guard::unlock`] does.
#[must_use]
pub struct Guard<'a, T, I: LockInvariant<T>> {
    lock: &'a TicketLock<T, I>,
    ticket: u64,
    // Only ghost code reads the tokens, and plain builds erase ghost code.
    #[allow(dead_code)]
    holder: Tracked<TicketProtocol::holder<T, I>>,
    #[allow(dead_code)]
    perm: Tracked<PointsTo<T>>,
}

impl<T, I: LockInvariant<T>> TicketLock<T, I> {
    /// A free lock that protects `value`.
    pub const fn new(value: T) -> (lock: Self)
        requires
            I::inv(value),
    {
        let (cell, Tracked(perm)) = PCell::new(value);
        let tracked (Tracked(instance), Tracked(next), Tracked(serving), _, _) =
            TicketProtocol::Instance::initialize(cell.id(), perm, Some(perm));
        let instance = Tracked(instance);
        let next = AtomicU64::new(Ghost(instance), 0, Tracked(next));
        let serving = AtomicU64::new(Ghost(instance), 0, Tracked(serving));
        TicketLock { cell, next, serving, instance }
    }

    /// Destroys the lock and returns its value. If a guard was never unlocked, it spins for good.
    pub fn into_inner(self) -> (value: T)
        ensures
            I::inv(value),
    {
        let guard = self.lock();
        proof {
            use_type_invariant(&guard);
        }
        let perm = guard.perm;
        self.cell.into_inner(perm)
    }

    /// Takes the lock, spinning until it's this CPU's turn. The caller runs with interrupts
    /// disabled, and not in a handler that may have interrupted the holder (the module's rules).
    #[verifier::exec_allows_no_decreases_clause]
    pub fn lock(&self) -> (guard: Guard<'_, T, I>)
        ensures
            guard.lock() == *self,
            I::inv(guard@),
    {
        proof {
            use_type_invariant(self);
        }
        let (ticket, Tracked(waiting)) = self.take_ticket();
        let tracked mut waiting = Some(waiting);
        loop
            invariant
                self.wf(),
                ticket < u64::MAX,
                waiting is Some,
                waiting->0.instance_id() == self.instance@.id(),
                waiting->0.element() == ticket as nat,
        {
            let tracked mut acquired: Option<(TicketProtocol::holder<T, I>, PointsTo<T>)> = None;
            let serving =
                atomic_with_ghost!(
                &self.serving => load();
                returning serving;
                ghost g => {
                    if serving == ticket {
                        let tracked (Tracked(holder), _, Tracked(perm)) =
                            self.instance.borrow().acquire(ticket as nat, &g, waiting.tracked_take());
                        acquired = Some((holder, perm));
                    }
                }
            );
            if serving == ticket {
                let tracked (holder, perm) = acquired.tracked_unwrap();
                return Guard { lock: self, ticket, holder: Tracked(holder), perm: Tracked(perm) };
            }
            // A spin-wait loop: `pause` saves power and lets a sibling hardware thread, or a
            // hypervisor below hv, see the spin (SDM Vol. 2B, PAUSE).

            cpu::pause();
        }
    }

    /// Takes the next ticket. Once `next` reaches `u64::MAX`, it spins for good.
    #[verifier::exec_allows_no_decreases_clause]
    fn take_ticket(&self) -> (res: (u64, Tracked<TicketProtocol::waiting<T, I>>))
        ensures
            res.0 < u64::MAX,
            res.1@.instance_id() == self.instance@.id(),
            res.1@.element() == res.0 as nat,
    {
        proof {
            use_type_invariant(self);
        }
        let mut next = atomic_with_ghost!(&self.next => load(); ghost g => {});
        loop
            invariant
                self.wf(),
        {
            if next < u64::MAX {
                let tracked mut waiting: Option<TicketProtocol::waiting<T, I>> = None;
                let result =
                    atomic_with_ghost!(
                    &self.next => compare_exchange(next, next + 1);
                    returning result;
                    ghost g => {
                        if result is Ok {
                            waiting = Some(self.instance.borrow().take_ticket(&mut g));
                        }
                    }
                );
                match result {
                    Ok(_) => {
                        let tracked waiting = waiting.tracked_unwrap();
                        return (next, Tracked(waiting));
                    },
                    Err(current) => {
                        next = current;
                        cpu::pause();
                    },
                }
            } else {
                cpu::pause();
                next = atomic_with_ghost!(&self.next => load(); ghost g => {});
            }
        }
    }
}

impl<'a, T, I: LockInvariant<T>> Guard<'a, T, I> {
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        &&& self.lock.wf()
        &&& self.ticket < u64::MAX
        &&& self.holder@.instance_id() == self.lock.instance@.id()
        &&& self.holder@.value() == self.ticket as nat
        &&& self.perm@.id() == self.lock.cell.id()
    }

    /// The protected value.
    pub fn get(&self) -> (value: &T)
        ensures
            *value == self@,
    {
        proof {
            use_type_invariant(self);
        }
        self.lock.cell.borrow(Tracked(self.perm.borrow()))
    }

    /// The protected value, for changing it.
    pub fn get_mut(&mut self) -> (value: &mut T)
        ensures
            *value == old(self)@,
            *final(value) == final(self)@,
            final(self).lock() == old(self).lock(),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.lock.cell.borrow_mut(Tracked(self.perm.borrow_mut()))
    }

    /// Releases the lock, whose value must satisfy the invariant again.
    pub fn unlock(self)
        requires
            I::inv(self@),
    {
        proof {
            use_type_invariant(&self);
        }
        let lock = self.lock;
        let ticket = self.ticket;
        let tracked holder = self.holder.get();
        let tracked perm = self.perm.get();
        atomic_with_ghost!(
            &lock.serving => store(ticket + 1);
            ghost g => {
                lock.instance.borrow().release(perm, &mut g, holder, perm);
            }
        );
    }
}

} // verus!
