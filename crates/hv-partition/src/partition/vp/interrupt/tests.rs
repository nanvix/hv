// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use core::cell::Cell;

use hv_abi_verus::register::register_name;
use hv_abi_verus::vp::WakeSet;
use hv_spec::state::Partition;
use vstd::prelude::Ghost;

use super::{Outcome, Request, SetupDelivery, SetupInterrupts};
use crate::doubles::vps::Directory;
use crate::partition::tests::table;
use crate::ports::Vps;
use crate::ports::interrupt::{Kind, Receipts};

// Script the port boundary, not the arbitration. hv-vp exercises the real receivers.
std::thread_local! {
    static NEXT: Cell<Option<(u16, Request, Option<Outcome>)>> = const { Cell::new(None) };
}

impl SetupInterrupts for Directory {
    fn deliver_setup_interrupt(
        &mut self,
        p: u16,
        q: Request,
        _: Ghost<Partition>,
    ) -> Option<(Outcome, Ghost<Receipts>)> {
        let (child, request, answer) = NEXT.take().expect("unexpected setup delivery");
        let fields = |q: Request| (q.kind, q.dest, q.logical, q.vector, q.level);
        assert_eq!((p, fields(q)), (child, fields(request)));
        answer.map(|out| {
            if out.empty_destination {
                *self.empty_destinations.get_mut(&p).unwrap() += 1;
            }
            (out, Ghost::assume_new())
        })
    }
}

#[test]
fn setup_returns_the_ports_wake_and_counts_a_miss_only_once() {
    let mut t = table(3, 10);
    for p in [1, 2] {
        assert_eq!(t.create_partition(Ghost::assume_new()).0, Ok(p));
    }
    t.stage_b(2);
    assert_eq!(
        t.create_vp(2, 17, [0x30, 0x31], Ghost::assume_new()).0,
        Ok(())
    );
    assert!(
        t.vps
            .set_apic(2, 17, &[(register_name::INTERNAL_ACTIVITY_STATE.0, 2)])
            .0
    );

    let q = Request {
        kind: Kind::Nmi,
        dest: 17,
        logical: false,
        vector: u32::MAX,
        level: true,
    };
    let mut wake = [0; 32];
    wake[2] = 2;
    let mut page = [0xa5; hv_abi_verus::hypercall::PAGE_SIZE];
    for (dest, bitmap, empty) in [(17, wake, false), (18, [0; 32], true)] {
        let q = Request { dest, ..q };
        NEXT.set(Some((
            2,
            q,
            Some(Outcome {
                wake: WakeSet(bitmap),
                empty_destination: empty,
            }),
        )));
        let SetupDelivery::Delivered(out) = t.try_setup_interrupt(2, q, Ghost::assume_new()).0
        else {
            panic!("a valid setup request must return the delivery");
        };
        assert_eq!((out.wake.0, out.empty_destination), (bitmap, empty));
        let len = out.write_wake(&mut page);
        assert_eq!(len, 32);
        assert_eq!(&page[..len], &bitmap);
        assert!(page[len..].iter().all(|byte| *byte == 0xa5));
    }

    let bad = Request {
        kind: Kind::Fixed,
        vector: 0x111,
        ..q
    };
    NEXT.set(Some((2, bad, None)));
    assert!(matches!(
        t.try_setup_interrupt(2, bad, Ghost::assume_new()).0,
        SetupDelivery::Invalid
    ));
    assert!(NEXT.take().is_none());
    assert_eq!(
        (t.vps.empty_destinations(1), t.vps.empty_destinations(2)),
        (0, 1)
    );
}

#[test]
fn the_setup_route_leaves_a_finalized_child_for_its_receiver_holds() {
    let mut t = table(2, 4);
    assert_eq!(t.create_partition(Ghost::assume_new()).0, Ok(1));
    t.stage_b(1);
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    let q = Request {
        kind: Kind::Nmi,
        dest: 0xff,
        logical: false,
        vector: 0,
        level: false,
    };
    assert!(matches!(
        t.try_setup_interrupt(1, q, Ghost::assume_new()).0,
        SetupDelivery::Finalized
    ));
    assert_eq!(t.vps.empty_destinations(1), 0);
}
