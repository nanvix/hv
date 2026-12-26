// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::amdvi::command::{all, completion_wait, devtab, domain_pages};
use crate::amdvi::regs::{self, CMD_TAIL};
use crate::amdvi::sim::{Sim, Word};
use crate::amdvi::unit::SLOTS_LOG;
use crate::regs::sim::Pages;

/// Brings an IOMMU up, with its command buffer in a page of its own, or with the command buffer
/// left off if `on` is false, then starts the command buffer, whose COMPLETION_WAITs store to
/// `word`.
fn bring_up<'a>(
    sim: &'a Sim,
    word: &Word,
    on: bool,
) -> (Regs<&'a Sim>, Result<Queue<Pages>, Error>) {
    let mut r = Regs::new(sim, false);
    assert!(r.quiesce());
    r.clear_exclusion();
    r.set_dev_tab(regs::dev_tab(0x40_0000));
    let (pages, frame) = Pages::one();
    r.set_cmd_buf(regs::log_base(frame, SLOTS_LOG));
    r.set_evt_log(regs::log_base(0x61_0000, 8));
    if on {
        r.turn_on();
    }
    // SAFETY: each test gives a fresh word to one set of registers, and builds no COMPLETION_WAIT
    // of its own. The simulated IOMMU reads the page only while the test submits, so dropping it
    // frees nothing that it may fetch.
    let queue = unsafe { start(&r, pages, frame, word.store()) };
    (r, queue)
}

/// Invalidates through `queue`, which [`bring_up`] started with `regs`.
fn run(regs: &mut Regs<&Sim>, queue: &mut Queue<Pages>, cmds: &[Command]) -> Result<(), Error> {
    // SAFETY: as the function's doc says.
    unsafe { invalidate(regs, queue, cmds) }
}

#[test]
fn invalidates_through_the_command_buffer() {
    let sim = Sim::default();
    let word = Word::alloc();
    let (mut regs, queue) = bring_up(&sim, &word, true);
    let mut queue = queue.unwrap();
    assert_eq!(word.get(), 0);
    let cmds = [devtab(1), domain_pages(1)];
    assert_eq!(run(&mut regs, &mut queue, &cmds), Ok(()));
    assert_eq!(word.get(), 1);
    assert_eq!(
        *sim.fetched.borrow(),
        [cmds[0], cmds[1], completion_wait(word.addr(), 1)]
    );
    assert_eq!(run(&mut regs, &mut queue, &[]), Ok(()));
    assert_eq!(word.get(), 2);
    assert_eq!(sim.fetched.borrow()[3], completion_wait(word.addr(), 2));
}

#[test]
fn wraps_around_the_command_buffer() {
    let sim = Sim::default();
    let word = Word::alloc();
    let (mut regs, queue) = bring_up(&sim, &word, true);
    let mut queue = queue.unwrap();
    for n in 1..=300 {
        assert_eq!(run(&mut regs, &mut queue, &[all()]), Ok(()));
        assert_eq!(word.get(), n);
    }
    // The longest request, 254 invalidations and a COMPLETION_WAIT, from entry 600 % 256 = 88
    // around to 87.
    let cmds = [domain_pages(1); SLOTS as usize - 2];
    assert_eq!(run(&mut regs, &mut queue, &cmds), Ok(()));
    assert_eq!(word.get(), 301);
    assert_eq!((sim.head.get(), queue.tail), (87, 87));
    let fetched = sim.fetched.borrow();
    assert_eq!(fetched.len(), 600 + 255);
    assert_eq!(fetched[600..854], cmds);
    assert_eq!(fetched[854], completion_wait(word.addr(), 301));
}

#[test]
fn gives_up_on_a_stopped_or_stuck_command_buffer() {
    let sim = Sim::default();
    let word = Word::alloc();
    assert!(matches!(
        bring_up(&sim, &word, false).1,
        Err(Error::Timeout)
    ));

    let sim = Sim::default();
    let word = Word::alloc();
    let (mut regs, queue) = bring_up(&sim, &word, true);
    let mut queue = queue.unwrap();
    sim.halted.set(true);
    assert_eq!(run(&mut regs, &mut queue, &[all()]), Err(Error::Halted));
    assert_eq!(word.get(), 0);
    // The command buffer takes no more requests, before it writes an entry.
    sim.halted.set(false);
    assert_eq!(run(&mut regs, &mut queue, &[all()]), Err(Error::Spent));
    assert_eq!(sim.reg(CMD_TAIL), 2 << 4);
    assert!(sim.fetched.borrow().is_empty());

    let sim = Sim::default();
    let word = Word::alloc();
    let (mut regs, queue) = bring_up(&sim, &word, true);
    let mut queue = queue.unwrap();
    sim.stuck.set(true);
    assert_eq!(run(&mut regs, &mut queue, &[all()]), Err(Error::Timeout));
    assert_eq!(word.get(), 0);
    assert!(sim.fetched.borrow().is_empty());
}

#[test]
fn restarts_the_data_once_it_is_used_up() {
    let sim = Sim::default();
    let word = Word::alloc();
    let (mut regs, queue) = bring_up(&sim, &word, true);
    let mut queue = queue.unwrap();
    assert_eq!(run(&mut regs, &mut queue, &[all()]), Ok(()));
    queue.next = u32::MAX;
    assert_eq!(run(&mut regs, &mut queue, &[all()]), Ok(()));
    assert_eq!((word.get(), queue.next), (1, 2));
    assert_eq!(sim.fetched.borrow()[3], completion_wait(word.addr(), 1));
    // The word, zeroed first, doesn't pass the last request's data off as the stuck one's.
    queue.next = u32::MAX;
    sim.stuck.set(true);
    assert_eq!(run(&mut regs, &mut queue, &[all()]), Err(Error::Timeout));
    assert_eq!(word.get(), 0);
}
