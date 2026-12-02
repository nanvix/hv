// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::descriptor::{iotlb_global, wait};
use sim::{Pages, Sim, Word};

#[test]
fn submits_to_the_invalidation_queue() {
    let sim = Sim::default();
    let mut regs = Regs::new(&sim);
    let (mut queue, frame) = Pages::one();
    let word = Word::alloc();
    let status = word.status();
    regs.set_iqa(frame);
    regs.set_qie();
    assert_eq!(sim.iqa.get(), frame);
    assert_eq!(regs.status() & QIE, QIE);
    assert_eq!(*sim.commands.borrow(), [QIE]);
    let descs = [iotlb_global(), wait(status.addr(), 7)];
    for (slot, d) in descs.iter().enumerate() {
        queue.write(frame, 2 * slot as u64, d.lo);
        queue.write(frame, 2 * slot as u64 + 1, d.hi);
    }
    // SAFETY: only this unit's waits name the word.
    assert_eq!(unsafe { regs.wait_status(&status) }, 0);
    regs.submit(&queue, 2);
    // SAFETY: as above.
    assert_eq!(unsafe { regs.wait_status(&status) }, 7);
    assert_eq!(*sim.completed.borrow(), descs);
    assert_eq!((sim.head.get(), sim.tail.get()), (2, 2));
}
