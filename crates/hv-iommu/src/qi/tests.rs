// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::cell::Cell;

use super::*;
use crate::descriptor::{context_global, iotlb_domain, iotlb_global, wait};
use crate::regs::sim::{Pages, QEMU_HAW, Sim, Word};

/// Turns on a queue in a page of its own, whose waits write `word`.
fn start(regs: &mut Regs<&Sim>, word: &Word) -> Result<Queue<Pages>, Timeout> {
    let (pages, frame) = Pages::one();
    // SAFETY: each test gives a fresh `word` to one set of registers and builds no waits of its
    // own. The simulated unit reads the pages themselves, only while the test submits, so
    // dropping them frees nothing it may fetch.
    unsafe { enable(regs, pages, frame, word.status()) }
}

/// Invalidates through `queue`, which [`start`] turned on with `regs`.
fn run(
    regs: &mut Regs<&Sim>,
    queue: &mut Queue<Pages>,
    descs: &[Descriptor],
) -> Result<(), Timeout> {
    // SAFETY: as the function's doc says.
    unsafe { invalidate(regs, queue, descs) }
}

#[test]
fn invalidates_through_the_queue() {
    let sim = Sim::default();
    let mut regs = Regs::new(&sim, QEMU_HAW);
    let word = Word::alloc();
    let mut queue = start(&mut regs, &word).unwrap();
    assert_eq!(word.get(), 0);
    assert_eq!(sim.iqa.get(), queue.frame);
    assert_eq!(sim.gsts.get(), QIE);
    let descs = [context_global(), iotlb_global()];
    assert_eq!(run(&mut regs, &mut queue, &descs), Ok(()));
    assert_eq!(word.get(), 1);
    assert_eq!(
        *sim.completed.borrow(),
        [descs[0], descs[1], wait(word.addr(), 1)]
    );
    assert_eq!(run(&mut regs, &mut queue, &[]), Ok(()));
    assert_eq!(word.get(), 2);
    assert_eq!(sim.completed.borrow()[3], wait(word.addr(), 2));
}

#[test]
fn wraps_around_the_queue() {
    let sim = Sim::default();
    let mut regs = Regs::new(&sim, QEMU_HAW);
    let word = Word::alloc();
    let mut queue = start(&mut regs, &word).unwrap();
    for n in 1..=300 {
        assert_eq!(run(&mut regs, &mut queue, &[iotlb_domain(1)]), Ok(()));
        assert_eq!(word.get(), n);
    }
    // The longest request, 254 invalidations and a wait, from slot 600 % 256 = 88 around to 87.
    let descs = [iotlb_global(); SLOTS as usize - 2];
    assert_eq!(run(&mut regs, &mut queue, &descs), Ok(()));
    assert_eq!(word.get(), 301);
    assert_eq!((sim.head.get(), sim.tail.get(), queue.tail), (87, 87, 87));
    let completed = sim.completed.borrow();
    assert_eq!(completed.len(), 600 + 255);
    for n in 0..300 {
        assert_eq!(completed[2 * n], iotlb_domain(1));
        assert_eq!(completed[2 * n + 1], wait(word.addr(), n as u32 + 1));
    }
    assert_eq!(completed[600..854], descs);
    assert_eq!(completed[854], wait(word.addr(), 301));
}

#[test]
fn gives_up_on_a_stuck_unit() {
    let sim = Sim::default();
    let mut regs = Regs::new(&sim, QEMU_HAW);
    let word = Word::alloc();
    let mut queue = start(&mut regs, &word).unwrap();
    sim.stuck.set(true);
    assert_eq!(run(&mut regs, &mut queue, &[iotlb_global()]), Err(Timeout));
    assert_eq!(word.get(), 0);
    assert!(sim.completed.borrow().is_empty());

    let sim = Sim {
        stuck: Cell::new(true),
        ..Sim::default()
    };
    let word = Word::alloc();
    assert!(matches!(
        start(&mut Regs::new(&sim, QEMU_HAW), &word),
        Err(Timeout)
    ));
    assert_eq!(sim.gsts.get(), 0);
}

#[test]
fn runs_out_of_wait_data() {
    let sim = Sim::default();
    let mut regs = Regs::new(&sim, QEMU_HAW);
    let word = Word::alloc();
    let mut queue = start(&mut regs, &word).unwrap();
    queue.next = u32::MAX;
    assert_eq!(run(&mut regs, &mut queue, &[iotlb_global()]), Err(Timeout));
    assert_eq!(sim.tail.get(), 0);
    assert!(sim.completed.borrow().is_empty());
}
