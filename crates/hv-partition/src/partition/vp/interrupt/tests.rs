// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use core::cell::Cell;

use hv_abi_verus::hypercall::{PAGE_SIZE, status};
use hv_abi_verus::register::register_name;
use hv_abi_verus::vp::WakeSet;
use hv_hypercall::page::Page;
use hv_spec::state::Partition;
use vstd::prelude::Ghost;

use super::{Outcome, Request, SetupDelivery, SetupInterrupts, input::Start};
use crate::doubles::vps::Directory;
use crate::partition::tests::table;
use crate::ports::Vps;
use crate::ports::interrupt::finalized::Scanned;
use crate::ports::interrupt::{FinalizedInterrupts, Kind, Receipts};

// Script the port boundary, not the arbitration. hv-vp exercises the real receivers.
std::thread_local! {
    static NEXT: Cell<Option<(u16, Request, Option<Outcome>)>> = const { Cell::new(None) };
    static SCAN: Cell<Option<Scan>> = const { Cell::new(None) };
}

struct Scan {
    child: u16,
    caller: u64,
    request: Request,
    out: Outcome,
}

fn fields(q: Request) -> (Kind, u64, bool, u32, bool) {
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
    let before = [0xa5; PAGE_SIZE];
    let mut reply = before;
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
        let page = input(2, 4 | (1 << 32), dest, q.vector, 0);
        let Start::Setup { written, .. } =
            t.start_virtual_interrupt(&page, &mut reply, 1, Ghost::assume_new())
        else {
            panic!("a valid setup request must return the delivery");
        };
        assert_eq!(written, bitmap.len());
        assert_eq!(&reply[..written], &bitmap);
        assert_eq!(&reply[written..], &before[written..]);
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

fn input(p: u64, control: u64, dest: u64, vector: u32, tail: u32) -> Page {
    let mut page = [0; PAGE_SIZE];
    page[0..8].copy_from_slice(&p.to_le_bytes());
    page[8..16].copy_from_slice(&control.to_le_bytes());
    page[16..24].copy_from_slice(&dest.to_le_bytes());
    page[24..28].copy_from_slice(&vector.to_le_bytes());
    page[28..32].copy_from_slice(&tail.to_le_bytes());
    page
}

#[test]
fn malformed_input_and_wrong_partitions_never_reach_a_receiver() {
    let mut t = table(3, 10);
    for p in [1, 2] {
        assert_eq!(t.create_partition(Ghost::assume_new()).0, Ok(p));
    }
    t.stage_b(2);
    let before = [0x5a; PAGE_SIZE];
    let mut reply = before;
    let mut check = |page, expected| {
        assert!(matches!(
            t.start_virtual_interrupt(&page, &mut reply, 1, Ghost::assume_new()),
            Start::Refused(st) if st == expected
        ));
        assert_eq!(reply, before);
    };
    for (control, vector, tail) in [
        (4 | (1 << 34), 0, 0),
        (4 | (1 << 63), 0, 0),
        (0x10004, 0, 0),
        (4, 0, 1),
        (4, 0, 0x100),
        (4, 0, 0x10000),
        (4, 0, 0x1000000),
        (0, 15, 0),
        (1, 256, 0),
        (0, 0x110, 0),
        (8 | (1 << 33), 0, 0),
        (9 | (1 << 33), 0, 0),
    ] {
        check(
            input(2, control, 0, vector, tail),
            status::INVALID_PARAMETER,
        );
    }
    check(input(1, 4, 0, 0, 0), status::FEATURE_UNAVAILABLE);
    for p in [0, 3, (1 << 32) + 2, u64::MAX] {
        check(input(p, 4, 0, 0, 0), status::INVALID_PARTITION_ID);
    }
    assert_eq!(t.vps.empty_destinations(2), 0);
}

#[test]
fn the_wire_request_writes_in_setup_and_returns_the_actual_scan_after_finalization() {
    let mut t = table(2, 4);
    assert_eq!(t.create_partition(Ghost::assume_new()).0, Ok(1));
    t.stage_b(1);
    let dest = 0x1234_5678_aabb_ccdd;
    let nmi = Request {
        kind: Kind::Nmi,
        dest,
        logical: true,
        level: true,
        vector: u32::MAX,
    };
    NEXT.set(Some((
        1,
        nmi,
        Some(Outcome {
            wake: WakeSet([0; 32]),
            empty_destination: true,
        }),
    )));
    let before = [0x5a; PAGE_SIZE];
    let mut reply = before;
    let page = input(1, 4 | (3 << 32), dest, nmi.vector, 0);
    let cpu = 0;
    assert!(matches!(
        t.start_virtual_interrupt(&page, &mut reply, cpu, Ghost::assume_new()),
        Start::Setup { written: 32, .. }
    ));
    assert_eq!(t.vps.empty_destinations(1), 1);
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    reply = before;
    let invalid = input(1, 0, dest, 256, 0);
    assert!(matches!(
        t.start_virtual_interrupt(&invalid, &mut reply, cpu, Ghost::assume_new()),
        Start::Refused(st) if st == status::INVALID_PARAMETER
    ));
    assert_eq!(reply, before);
    for (ty, kind, vector, logical) in [
        (0, Kind::Fixed, 16, true),
        (1, Kind::LowestPriority, 255, false),
        (4, Kind::Nmi, u32::MAX, true),
        (8, Kind::Lint0, 0x100, false),
        (9, Kind::Lint1, u32::MAX, false),
    ] {
        let control = ty | (1 << 32) | (u64::from(logical) << 33);
        let page = input(1, control, dest, vector, 0);
        let q = Request {
            kind,
            dest,
            vector,
            logical,
            level: true,
        };
        let empty = kind == Kind::Lint1;
        let mut bitmap = [0; 32];
        if kind == Kind::Fixed {
            bitmap[19] = 4;
        }
        SCAN.set(Some(Scan {
            child: 1,
            caller: cpu,
            request: q,
            out: Outcome {
                wake: WakeSet(bitmap),
                empty_destination: empty,
            },
        }));
        let Start::Scanned {
            partition,
            request,
            out,
            ..
        } = t.start_virtual_interrupt(&page, &mut reply, cpu, Ghost::assume_new())
        else {
            panic!("expected the finalized port's scan");
        };
        assert!(SCAN.take().is_none());
        assert_eq!((partition, fields(request)), (1, fields(q)));
        assert_eq!((out.wake.0, out.empty_destination), (bitmap, empty));
        assert_eq!(reply, before);
    }
    assert_eq!(t.vps.empty_destinations(1), 1);
}

#[test]
fn the_tables_method_returns_the_scans_wake_set_and_writes_nothing_when_it_refuses() {
    let mut t = table(2, 4);
    assert_eq!(t.create_partition(Ghost::assume_new()).0, Ok(1));
    t.stage_b(1);
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    let cpu = 1;
    let before = [0x5a; PAGE_SIZE];
    let mut reply = before;
    let reserved = input(1, 1 << 34, 7, 0x40, 0);
    let (st, len, ..) = t.virtual_interrupt_call(Ghost::assume_new(), cpu, &reserved, &mut reply);
    assert_eq!((st, len), (status::INVALID_PARAMETER, 0));
    assert_eq!(reply, before);
    let q = Request {
        kind: Kind::Fixed,
        dest: 7,
        logical: false,
        vector: 0x40,
        level: false,
    };
    let page = input(1, 0, q.dest, q.vector, 0);
    let mut some = [0; 32];
    some[0] = 1;
    some[31] = 0x80;
    for (wake, empty) in [(some, false), ([0; 32], true)] {
        SCAN.set(Some(Scan {
            child: 1,
            caller: u64::from(cpu),
            request: q,
            out: Outcome {
                wake: WakeSet(wake),
                empty_destination: empty,
            },
        }));
        let mut reply = before;
        let (st, len, ..) = t.virtual_interrupt_call(Ghost::assume_new(), cpu, &page, &mut reply);
        // The double refuses a second scan, so the call scanned exactly once.
        assert!(SCAN.take().is_none());
        assert_eq!((st, len), (status::SUCCESS, 32));
        assert_eq!(reply[..32], wake);
        assert_eq!(reply[32..], before[32..]);
    }
}
