// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! An AMD IOMMU's command buffer as hv uses it (§2.4), the only way that hv invalidates the
//! IOMMU's caches: invalidations, then a COMPLETION_WAIT whose store hv polls for (§2.4.1).

use hv_paging::mem::TableMem;
use vstd::prelude::*;

use super::command::{self, Command};
use super::mmio::Bus;
use super::regs::CMD_BUF_RUN;
use super::unit::{Regs, SLOTS, Store};

#[cfg(verus_only)]
use super::command::spec::{Cmd, decode};
#[cfg(verus_only)]
use super::unit::Hw;
#[cfg(verus_only)]
use super::unit::spec::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// How many times hv polls an IOMMU before it gives up: for its command buffer to run, or for a
/// request to finish.
pub const POLLS: u32 = 1_000_000;

/// Why the command buffer didn't run, or didn't finish a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// It halted: CmdBufRun cleared (MMIO 2020h), which happens only after an ILLEGAL_COMMAND_ERROR
    /// or a COMMAND_HARDWARE_ERROR, whose event the IOMMU logs (§2.4), or once CmdBufEn clears,
    /// which hv never does to an IOMMU that's on.
    Halted,
    /// It didn't run, or didn't finish, within [`POLLS`] polls.
    Timeout,
    /// It takes no more requests, since an earlier one failed (`Queue::spent`).
    Spent,
}

/// An IOMMU's command buffer: its frame in `mem`, the word to which its COMPLETION_WAITs store, the
/// entry after the last command handed to the IOMMU, and the data of the next COMPLETION_WAIT, which
/// starts at 1 again, once it reaches 2^32 - 1, with the word zeroed.
pub struct Queue<M: TableMem> {
    mem: M,
    frame: u64,
    store: Store,
    tail: u64,
    next: u32,
}

impl<M: TableMem> Queue<M> {
    /// The command buffer is the IOMMU's, which runs it and has fetched every command handed to it,
    /// every COMPLETION_WAIT handed to it has finished, none since the word was last zeroed stored
    /// the next one's data or more, and they store to a word that a COMPLETION_WAIT can name.
    pub closed spec fn wf(&self, hw: Hw) -> bool {
        &&& holds_queue(&self.mem, self.frame)
        &&& running(hw) && ring(hw) == self.frame
        &&& hw.tail == self.tail && self.tail < SLOTS
        &&& fetched(hw)
        &&& self.store.spec_addr() & 7 == 0
        &&& self.store.spec_addr() < 0x10_0000_0000_0000
        &&& 1 <= self.next
        &&& settled(hw, self.store.spec_addr())
        &&& fresh(hw.submitted, self.store.spec_from(), self.store.spec_addr(), self.next as u64)
    }

    /// An error may have left commands that the IOMMU may still fetch: the command buffer takes no
    /// more requests.
    pub closed spec fn spent(&self) -> bool {
        self.next == 0
    }
}

/// Starts to use an IOMMU's command buffer, in `frame` of `mem`, with COMPLETION_WAITs that store
/// to `store`, once the IOMMU has set CmdBufRun (MMIO 2020h), which it clears only when it halts:
/// a request's poll then tells a halted command buffer from a slow one.
///
/// # Safety
///
/// `Store::new` set `store` up for the COMPLETION_WAITs that hv hands the IOMMU through `regs`
/// alone, and hv uses its word for nothing else, even once it drops the command buffer. Dropping
/// `mem` frees no frame that the IOMMU may still fetch, as it may after an error.
pub unsafe fn start<B: Bus, M: TableMem>(regs: &Regs<B>, mem: M, frame: u64, store: Store) -> (r:
    Result<Queue<M>, Error>)
    requires
        running(regs.hw()),
        ring(regs.hw()) == frame,
        regs.hw().tail == 0,
        regs.hw().submitted.len() == 0,
        holds_queue(&mem, frame),
        store.spec_addr() & 7 == 0,
        store.spec_addr() < 0x10_0000_0000_0000,
    ensures
        r matches Ok(queue) ==> queue.wf(regs.hw()),
{
    if runs(regs) {
        Ok(Queue { mem, frame, store, tail: 0, next: 1 })
    } else {
        Err(Error::Timeout)
    }
}

/// Whether the IOMMU reports that it runs its command buffer within [`POLLS`] reads.
fn runs<B: Bus>(regs: &Regs<B>) -> bool {
    let mut polls = 0;
    while polls < POLLS
        decreases POLLS - polls,
    {
        if regs.status() & CMD_BUF_RUN != 0 {
            return true;
        }
        polls += 1;
    }
    false
}

/// Hands the IOMMU the invalidations `cmds`, then a COMPLETION_WAIT, and waits until it has
/// finished: it's the first COMPLETION_WAIT after each of them, so they have completed (§2.4.1).
/// An error means that the invalidations may not have happened: every caller stops hv through its
/// fatal path, naming the error, and never carries on. It may leave commands that the IOMMU may
/// still fetch: the queue's `wf` no longer holds, and it refuses every later request (`spent`)
/// before it writes an entry, even from callers that Verus doesn't check.
///
/// # Safety
///
/// `regs` are the registers that [`start`] started `queue` with, not another `Regs` for the same
/// IOMMU.
pub unsafe fn invalidate<B: Bus, M: TableMem>(
    regs: &mut Regs<B>,
    queue: &mut Queue<M>,
    cmds: &[Command],
) -> (r: Result<(), Error>)
    requires
        old(queue).wf(old(regs).hw()),
        cmds.len() < SLOTS - 1,
        forall|i: int| 0 <= i < cmds.len() ==> spec::invalidation(#[trigger] cmds[i]),
    ensures
        spec::kept(old(regs).hw(), final(regs).hw()),
        r is Ok ==> {
            &&& final(queue).wf(final(regs).hw())
            &&& final(regs).hw().submitted.len() == old(regs).hw().submitted.len() + cmds.len() + 1
            &&& final(regs).hw().submitted.take(old(regs).hw().submitted.len() + cmds.len()) == old(
                regs,
            ).hw().submitted + cmds@
            &&& decode(final(regs).hw().submitted.last()) matches Some(Cmd::Wait { .. })
            &&& final(regs).hw().finished.contains(final(regs).hw().submitted.len() - 1)
        },
        r is Err ==> final(queue).spent(),
{
    proof {
        assert(regs.hw().submitted.take(regs.hw().submitted.len() as int) =~= regs.hw().submitted);
    }
    if queue.next == 0 {
        return Err(Error::Spent);
    }
    let clear = queue.next == u32::MAX;
    let data = if clear {
        // The data is used up, and every COMPLETION_WAIT to the word has finished (`settled`),
        // so none stores to it again: `submit` zeroes it, and the data starts at 1 again.
        1
    } else {
        queue.next
    };
    let wait = command::completion_wait(queue.store.addr(), data as u64);
    let ghost addr = queue.store.spec_addr();
    let ghost d = data as u64;
    let ghost pre = old(regs).hw().submitted;
    let ghost from = if clear {
        pre.len() as int
    } else {
        queue.store.spec_from()
    };
    let first = queue.tail;
    let mut i: usize = 0;
    while i < cmds.len()
        invariant
            holds_queue(&queue.mem, queue.frame),
            queue.frame == old(queue).frame,
            queue.store == old(queue).store,
            queue.next == old(queue).next,
            queue.tail == first,
            first < SLOTS,
            i <= cmds.len() < SLOTS - 1,
            spec::holds_from(queue.mem.contents()[queue.frame], first, cmds@, i as int),
        decreases cmds.len() - i,
    {
        let at = advance(first, i as u64);
        let ghost before = queue.mem.contents()[queue.frame];
        write_slot(&mut queue.mem, queue.frame, at, cmds[i]);
        proof {
            let after = queue.mem.contents()[queue.frame];
            proofs::lemma_holds_more(before, after, first, at, cmds@, i as int);
        }
        i += 1;
    }
    let ghost written = queue.mem.contents()[queue.frame];
    let last = advance(first, cmds.len() as u64);
    write_slot(&mut queue.mem, queue.frame, last, wait);
    let tail = advance(first, cmds.len() as u64 + 1);
    proof {
        let now = queue.mem.contents()[queue.frame];
        proofs::lemma_queued(written, now, first, last, cmds@, wait, from, addr, d, pre);
    }
    // SAFETY: the queue's memory holds the command buffer's frame, and writes only entries that the
    // IOMMU has fetched (`fetched`). The only COMPLETION_WAIT stores to the queue's word, which
    // `start`'s caller set up for these registers' COMPLETION_WAITs alone.
    unsafe { regs.submit(&queue.mem, tail, &mut queue.store, clear) };
    proof {
        assert(regs.hw().submitted.take(pre.len() as int) =~= pre);
    }
    queue.tail = tail;
    queue.next = data + 1;
    let mut polls = 0;
    while polls < POLLS
        invariant
            spec::kept(old(regs).hw(), regs.hw()),
            pre == old(regs).hw().submitted,
            regs.hw().submitted == pre + (cmds@ + seq![wait]),
            regs.hw().tail == queue.tail,
            running(regs.hw()),
            ring(regs.hw()) == queue.frame,
            holds_queue(&queue.mem, queue.frame),
            addr == queue.store.spec_addr(),
            from == queue.store.spec_from(),
            addr & 7 == 0,
            addr < 0x10_0000_0000_0000,
            queue.tail < SLOTS,
            queue.next == data + 1,
            1 <= data < u32::MAX,
            d == data as u64,
            decode(wait) == Some(Cmd::Wait { addr, data: d }),
            settled(old(regs).hw(), addr),
            fresh(pre, from, addr, d),
            fresh(regs.hw().submitted, from, addr, (d + 1) as u64),
            forall|i: int| 0 <= i < cmds.len() ==> spec::invalidation(#[trigger] cmds[i]),
        decreases POLLS - polls,
    {
        proof {
            assert(fresh(regs.hw().submitted, from, addr, 0x1_0000_0000));
        }
        // SAFETY: `start`'s caller set the store up for the COMPLETION_WAITs handed to the IOMMU
        // through these registers alone (the caller's contract), and nothing else writes it.
        let value = unsafe { regs.wait_store(&queue.store) };
        if value == data as u64 {
            proof {
                proofs::lemma_waited(pre, cmds@, wait, regs.hw(), from, addr, d);
                proofs::lemma_settled(old(regs).hw(), regs.hw(), cmds@, wait, addr);
                assert(regs.hw().submitted.take(pre.len() + cmds.len()) =~= pre + cmds@);
                assert(regs.hw().submitted.last() == wait);
            }
            return Ok(());
        }
        if regs.status() & CMD_BUF_RUN == 0 {
            queue.next = 0;
            return Err(Error::Halted);
        }
        polls += 1;
    }
    // Commands may still be pending: the command buffer takes no more requests.
    queue.next = 0;
    Err(Error::Timeout)
}

/// The entry `n` entries after entry `slot`, around the command buffer.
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

/// Writes `c` to entry `at` of the command buffer's frame, `frame`.
fn write_slot<M: TableMem>(mem: &mut M, frame: u64, at: u64, c: Command)
    requires
        holds_queue(old(mem), frame),
        at < SLOTS,
    ensures
        holds_queue(final(mem), frame),
        final(mem).contents().dom() == old(mem).contents().dom(),
        final(mem).contents()[frame] == old(mem).contents()[frame].update(
            2 * at as int,
            c.lo,
        ).update(2 * at as int + 1, c.hi),
{
    mem.write(frame, 2 * at, c.lo);
    mem.write(frame, 2 * at + 1, c.hi);
}

} // verus!
