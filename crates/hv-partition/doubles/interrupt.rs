// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A double of the VP directory's interrupt ports (`ports::interrupt`) on [`Directory`]: a test
//! scripts the port's answer to the next setup delivery ([`NEXT`]) or finalized scan ([`SCAN`]), and
//! the double checks that the table asks for exactly that. It scripts the port boundary, not the
//! arbitration, which hv-vp exercises on the real receivers. fuzz/'s `vmcall` target scripts both
//! for each AssertVirtualInterrupt whose input page holds a valid request to a child that its run
//! made stage B: that request, with the answer that its input picks within what hv-vp's scan could
//! give for the child's VPs. Its `hypercalls` target makes no VP calls, so it reaches neither port.

extern crate std;

use core::cell::Cell;

use hv_partition::ports::interrupt::finalized::Scanned;
use hv_partition::ports::interrupt::{
    FinalizedInterrupts, Kind, Outcome, Receipts, Request, SetupInterrupts,
};
use hv_spec::state::Partition;
use vstd::prelude::Ghost;

use crate::doubles::vps::Directory;

std::thread_local! {
    /// The next setup delivery: the child, the request, and the port's answer.
    pub static NEXT: Cell<Option<(u16, Request, Option<Outcome>)>> = const { Cell::new(None) };
    /// The next finalized scan.
    pub static SCAN: Cell<Option<Scan>> = const { Cell::new(None) };
}

/// A finalized scan that a test scripts: of child `child`, from CPU `caller`, for `request`, with
/// outcome `out`.
pub struct Scan {
    pub child: u16,
    pub caller: u64,
    pub request: Request,
    pub out: Outcome,
}

/// The fields of request `q` that the table passes on.
pub fn fields(q: Request) -> (Kind, u64, bool, u32, bool) {
    (q.kind, q.dest, q.logical, q.vector, q.level)
}

impl SetupInterrupts for Directory {
    fn deliver_setup_interrupt(
        &mut self,
        p: u16,
        q: Request,
        _: Ghost<Partition>,
    ) -> Option<(Outcome, Ghost<Receipts>)> {
        let (child, request, answer) = NEXT.take().expect("unexpected setup delivery");
        assert_eq!((p, fields(q)), (child, fields(request)));
        answer.map(|out| {
            if out.empty_destination {
                *self.empty_destinations.get_mut(&p).unwrap() += 1;
            }
            (out, Ghost::assume_new())
        })
    }
}

impl FinalizedInterrupts for Directory {
    fn scan_interrupt(&mut self, p: u16, cpu: u64, q: Request) -> (Outcome, Ghost<Scanned>) {
        let scan = SCAN.take().expect("unexpected finalized scan");
        assert_eq!(
            (p, cpu, fields(q)),
            (scan.child, scan.caller, fields(scan.request))
        );
        (scan.out, Ghost::assume_new())
    }
}
