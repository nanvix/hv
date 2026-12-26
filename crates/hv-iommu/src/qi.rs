// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Queued invalidation (§6.5.2), the only way that hv invalidates a unit's caches. Each request
//! submits its descriptors followed by a wait descriptor, then polls a status word until the wait
//! has written it, so that every descriptor before the wait has completed.

use crate::command::{POLLS, Timeout};
use crate::descriptor::{self, Descriptor};
use crate::regs::{Bus, QIE, Regs, SLOTS, Status};
use hv_paging::mem::TableMem;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::descriptor::spec::{Desc, decode};
#[cfg(verus_only)]
use crate::regs::Hw;
#[cfg(verus_only)]
use crate::regs::spec::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A unit's invalidation queue: its frame in `mem`, the status word that its waits write, the
/// slot after the last descriptor submitted, and the data of the next wait.
pub struct Queue<M: TableMem> {
    mem: M,
    frame: u64,
    status: Status,
    tail: u64,
    next: u32,
}

impl<M: TableMem> Queue<M> {
    /// The queue is the unit's, every descriptor submitted to it has completed, no wait submitted
    /// to it wrote the next wait's data or more, and its waits write a status word below 2^HAW.
    pub closed spec fn wf(&self, hw: Hw) -> bool {
        &&& holds_queue(&self.mem, self.frame)
        &&& self.status.spec_addr() & 3 == 0
        &&& self.status.spec_addr() >> hw.haw == 0
        &&& hw.qie && hw.qies && hw.iqa == self.frame
        &&& hw.tail == self.tail && self.tail < SLOTS
        &&& hw.completed == hw.submitted.len()
        &&& 1 <= self.next
        &&& spec::fresh(hw.submitted, self.status.spec_addr(), self.next)
    }

    /// The queue's waits' data is used up, or a `Timeout` may have left descriptors pending: the
    /// queue takes no more requests.
    pub closed spec fn spent(&self) -> bool {
        self.next == u32::MAX
    }

    /// The queue stays ready across commands that keep it.
    pub proof fn lemma_kept(&self, pre: Hw, post: Hw)
        requires
            self.wf(pre),
            kept(pre, post),
            idle(post),
        ensures
            self.wf(post),
    {
    }
}

/// Turns queued invalidation on, with the queue in `frame` of `mem` and waits that write
/// `status`, both below 2^HAW, and waits until the unit has turned it on.
///
/// # Safety
///
/// `Status::new` set `status` up for the waits that hv submits through `regs` alone, and hv uses
/// its word for nothing else, even once it drops the queue. The unit reads what `mem` holds: it
/// snoops, or `mem` flushes its writes from the CPU caches, as `VtdMem` does with `flush`.
/// Dropping `mem` frees no frame that the unit may still fetch, as it may after a `Timeout`:
/// `VtdMem` frees none.
pub unsafe fn enable<B: Bus, M: TableMem>(
    regs: &mut Regs<B>,
    mem: M,
    frame: u64,
    status: Status,
) -> (r: Result<Queue<M>, Timeout>)
    requires
        idle(old(regs).hw()),
        !old(regs).hw().qie,
        old(regs).hw().submitted.len() == 0,
        frame & 0xfff == 0,
        frame >> old(regs).hw().haw == 0,
        holds_queue(&mem, frame),
        status.spec_addr() & 3 == 0,
        status.spec_addr() >> old(regs).hw().haw == 0,
    ensures
        final(regs).hw().te == old(regs).hw().te,
        final(regs).hw().rta == old(regs).hw().rta,
        final(regs).hw().ire == old(regs).hw().ire,
        same_unit(old(regs).hw(), final(regs).hw()),
        r matches Ok(queue) ==> idle(final(regs).hw()) && queue.wf(final(regs).hw()),
{
    regs.set_iqa(frame);
    regs.set_qie();
    let mut polls = 0;
    while polls < POLLS
        invariant
            regs.hw().qie,
            regs.hw().iqa == frame,
            regs.hw().tail == 0,
            regs.hw().submitted.len() == 0,
            !regs.hw().srtp,
            regs.hw().te == regs.hw().tes,
            regs.hw().ire == regs.hw().ires,
            regs.hw().epm == regs.hw().prs,
            regs.hw().te == old(regs).hw().te,
            regs.hw().rta == old(regs).hw().rta,
            regs.hw().ire == old(regs).hw().ire,
            same_unit(old(regs).hw(), regs.hw()),
            holds_queue(&mem, frame),
            status.spec_addr() & 3 == 0,
            status.spec_addr() >> regs.hw().haw == 0,
        decreases POLLS - polls,
    {
        if regs.status() & QIE != 0 {
            return Ok(Queue { mem, frame, status, tail: 0, next: 1 });
        }
        polls += 1;
    }
    Err(Timeout)
}

/// Submits the invalidations `descs`, then a wait, and waits until the unit has completed them
/// all. `Timeout` also reports a queue that has used up its waits' data, after 2^32 - 2 requests.
/// A `Timeout` may leave descriptors pending, which the unit may still fetch: the queue's `wf`
/// no longer holds, and the queue counts its waits' data as used up (`spent`), so it refuses
/// every later request before it writes a slot, even from callers that Verus doesn't check.
/// `enable`'s caller vouched that dropping the queue's memory frees none of its frames.
///
/// # Safety
///
/// `regs` are the registers that [`enable`] turned `queue` on with, not another `Regs` for the
/// same unit.
pub unsafe fn invalidate<B: Bus, M: TableMem>(
    regs: &mut Regs<B>,
    queue: &mut Queue<M>,
    descs: &[Descriptor],
) -> (r: Result<(), Timeout>)
    requires
        idle(old(regs).hw()),
        old(queue).wf(old(regs).hw()),
        descs.len() < SLOTS - 1,
        forall|i: int| 0 <= i < descs.len() ==> spec::invalidation(#[trigger] descs[i]),
    ensures
        idle(final(regs).hw()),
        final(regs).hw().te == old(regs).hw().te,
        final(regs).hw().rta == old(regs).hw().rta,
        final(regs).hw().ire == old(regs).hw().ire,
        same_unit(old(regs).hw(), final(regs).hw()),
        r is Ok ==> {
            &&& final(queue).wf(final(regs).hw())
            &&& final(regs).hw().submitted.len() == old(regs).hw().submitted.len() + descs.len() + 1
            &&& final(regs).hw().submitted.take(old(regs).hw().submitted.len() + descs.len())
                == old(regs).hw().submitted + descs@
            &&& decode(
                final(regs).hw().submitted[old(regs).hw().submitted.len() + descs.len()],
            ) matches Some(Desc::Wait { .. })
        },
        r is Err ==> final(queue).spent(),
{
    if queue.next == u32::MAX {
        return Err(Timeout);
    }
    let data = queue.next;
    let wait = descriptor::wait(queue.status.addr(), data);
    let start = queue.tail;
    let mut i: usize = 0;
    while i < descs.len()
        invariant
            holds_queue(&queue.mem, queue.frame),
            queue.frame == old(queue).frame,
            queue.status == old(queue).status,
            queue.next == data,
            queue.tail == start,
            start < SLOTS,
            i <= descs.len() < SLOTS - 1,
            spec::holds_from(queue.mem.contents()[queue.frame], start, descs@, i as int),
        decreases descs.len() - i,
    {
        let at = advance(start, i as u64);
        let ghost before = queue.mem.contents()[queue.frame];
        write_slot(&mut queue.mem, queue.frame, at, descs[i]);
        proof {
            proofs::lemma_holds_more(
                before,
                queue.mem.contents()[queue.frame],
                start,
                at,
                descs@,
                i as int,
            );
        }
        i += 1;
    }
    let ghost written = queue.mem.contents()[queue.frame];
    let last = advance(start, descs.len() as u64);
    write_slot(&mut queue.mem, queue.frame, last, wait);
    let tail = advance(start, descs.len() as u64 + 1);
    proof {
        proofs::lemma_queued(written, queue.mem.contents()[queue.frame], start, last, descs@, wait);
        proofs::lemma_waits_below(regs.hw(), descs@, wait, queue.status.spec_addr(), data);
    }
    // SAFETY: `enable` turned queued invalidation on with these registers and the queue's frame,
    // and its caller vouched that the unit reads what the queue's memory holds. The memory and
    // its frame are the queue's own, and the queue writes only slots whose descriptors have
    // completed (`fits`), so the new ones stay as submitted until they complete. The only wait
    // among them writes the queue's status word, which `enable`'s caller set up for these
    // registers' waits alone and keeps for them.
    unsafe { regs.submit(&queue.mem, tail) };
    queue.tail = tail;
    queue.next = data + 1;
    let mut polls = 0;
    while polls < POLLS
        invariant
            idle(regs.hw()),
            regs.hw().submitted == old(regs).hw().submitted + (descs@ + seq![wait]),
            regs.hw().completed <= regs.hw().submitted.len(),
            regs.hw().qie && regs.hw().iqa == queue.frame,
            regs.hw().tail == queue.tail,
            regs.hw().te == old(regs).hw().te,
            regs.hw().rta == old(regs).hw().rta,
            regs.hw().ire == old(regs).hw().ire,
            same_unit(old(regs).hw(), regs.hw()),
            holds_queue(&queue.mem, queue.frame),
            queue.status == old(queue).status,
            queue.status.spec_addr() & 3 == 0,
            queue.status.spec_addr() >> regs.hw().haw == 0,
            queue.tail < SLOTS,
            queue.next == data + 1,
            1 <= data < u32::MAX,
            decode(wait) == Some(Desc::Wait { addr: queue.status.spec_addr(), data }),
            spec::fresh(old(regs).hw().submitted, queue.status.spec_addr(), data),
            forall|i: int| 0 <= i < descs.len() ==> spec::invalidation(#[trigger] descs[i]),
        decreases POLLS - polls,
    {
        // SAFETY: `enable`'s caller set the queue's status word up for the waits submitted
        // through these registers alone (the caller's contract), and nothing else writes it.
        let value = unsafe { regs.wait_status(&queue.status) };
        if value == data {
            proof {
                proofs::lemma_waited(
                    old(regs).hw().submitted,
                    descs@,
                    wait,
                    regs.hw(),
                    queue.status.spec_addr(),
                    data,
                );
                assert(regs.hw().submitted.take(old(regs).hw().submitted.len() + descs.len())
                    =~= old(regs).hw().submitted + descs@);
                assert(regs.hw().submitted[old(regs).hw().submitted.len() + descs.len()] == wait);
            }
            return Ok(());
        }
        polls += 1;
    }
    // Descriptors may still be pending: the queue takes no more requests.
    queue.next = u32::MAX;
    Err(Timeout)
}

/// The slot `n` slots after slot `slot`, around the queue.
fn advance(slot: u64, n: u64) -> (s: u64)
    requires
        slot < SLOTS,
        n < SLOTS,
    ensures
        s == (slot + n) % SLOTS as int,
{
    if slot + n < SLOTS {
        slot + n
    } else {
        slot + n - SLOTS
    }
}

/// Writes `d` to slot `at` of the queue's frame, `frame`.
fn write_slot<M: TableMem>(mem: &mut M, frame: u64, at: u64, d: Descriptor)
    requires
        holds_queue(old(mem), frame),
        at < SLOTS,
    ensures
        holds_queue(final(mem), frame),
        final(mem).contents().dom() == old(mem).contents().dom(),
        final(mem).contents()[frame] == old(mem).contents()[frame].update(
            2 * at as int,
            d.lo,
        ).update(2 * at as int + 1, d.hi),
{
    mem.write(frame, 2 * at, d.lo);
    mem.write(frame, 2 * at + 1, d.hi);
}

} // verus!
