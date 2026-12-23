// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use core::cell::{Cell, RefCell};
use core::sync::atomic::{AtomicBool, Ordering::SeqCst};
use core::time::Duration;
use hv_shootdown::partition::Kick;
use std::time::Instant;

use crate::directory::slot::Claim;
use crate::directory::slot::tests::Frames;
use crate::directory::tests::{create, directory};
use crate::directory::{Directory, MAX_VPS, VP_WORDS};

/// The targets of `vps`, as a flush names them.
fn targets(vps: &[u64]) -> [u64; VP_WORDS] {
    let mut t = [0; VP_WORDS];
    for &i in vps {
        t[(i / 64) as usize] |= 1 << (i % 64);
    }
    t
}

/// Runs VP `i` of partition 1 on CPU `cpu`.
fn run(d: &Directory<u64, Frames>, i: u64, cpu: u64) -> Claim<u64, Frames> {
    let slot = d.slot(1, i);
    slot.park(create(d, 1, i));
    slot.run(slot.hold(cpu).ok().unwrap(), cpu)
}

/// Kicks that record their CPUs, and end the run of VP 64 of partition 1 (`ends`), as hv's kick
/// does, or run `then` instead.
struct Kicks<'a> {
    d: &'a Directory<u64, Frames>,
    kicked: Cell<u64>,
    ends: RefCell<Option<Claim<u64, Frames>>>,
    then: fn(&Directory<u64, Frames>),
}

impl Kick for Kicks<'_> {
    fn kick(&self, cpu: usize) {
        self.kicked.set(self.kicked.get() | (1 << cpu));
        match self.ends.borrow_mut().take() {
            Some(claim) => self.d.slot(1, 64).park(claim),
            None => (self.then)(self.d),
        }
    }
}

fn kicks(d: &Directory<u64, Frames>, ends: Option<Claim<u64, Frames>>) -> Kicks<'_> {
    Kicks {
        d,
        kicked: Cell::new(0),
        ends: RefCell::new(ends),
        then: |_| {},
    }
}

#[test]
fn a_flush_marks_its_targets_and_kicks_only_the_other_cpus_that_run_them() {
    let d = directory();
    let caller = run(&d, 0, 0);
    let target = run(&d, 64, 1);
    d.slot(1, 1).park(create(&d, 1, 1));
    let k = kicks(&d, Some(target));
    d.flush(1, 0, 0, &targets(&[0, 1, 64, MAX_VPS - 1]), &k);
    assert_eq!(
        k.kicked.get(),
        1 << 1,
        "the caller's CPU and idle targets aren't kicked"
    );
    assert_eq!(
        d.slot(1, 64).runner(),
        None,
        "the flush waited until the kick ended the run"
    );
    for (i, marked) in [(1, true), (2, false), (64, true), (MAX_VPS - 1, true)] {
        assert_eq!(d.take_stale(1, i), marked);
    }
    assert!(
        !d.take_stale(2, 1),
        "the marks are the caller's partition's"
    );
    assert!(d.finish_flush(1, 0), "the caller named itself");
    assert!(!d.finish_flush(1, 0));
    d.slot(1, 0).park(caller);
}

#[test]
fn a_flush_stops_waiting_for_a_target_that_took_its_mark_or_flushes_itself() {
    let then: [fn(&Directory<u64, Frames>); 2] = [
        // The target's next run, on the same CPU, took the mark before its entry.
        |d| assert!(d.take_stale(1, 64)),
        // The target waits in its own flush, which ends with the mark that the caller set.
        |d| {
            d.flush(1, 64, 1, &[0; VP_WORDS], &kicks(d, None));
        },
    ];
    for (n, then) in then.into_iter().enumerate() {
        let d = directory();
        let target = run(&d, 64, 1);
        let k = Kicks {
            then,
            ..kicks(&d, None)
        };
        d.flush(1, 0, 0, &targets(&[64]), &k);
        assert_eq!(k.kicked.get(), 1 << 1);
        assert_eq!(d.slot(1, 64).runner(), Some(1), "the target still runs");
        assert_eq!(d.finish_flush(1, 64), n == 1);
        d.slot(1, 64).park(target);
    }
}

/// Polls `done` until it holds or ten seconds pass, and returns it.
fn within_bound(done: &AtomicBool) -> bool {
    let deadline = Instant::now() + Duration::from_secs(10);
    while !done.load(SeqCst) && Instant::now() < deadline {
        std::thread::yield_now();
    }
    done.load(SeqCst)
}

#[test]
fn a_flush_waits_while_its_kicked_target_runs_stale_and_not_flushing() {
    struct Acked(AtomicBool);

    impl Kick for Acked {
        // The target's CPU acks the kick but hasn't left the run yet.
        fn kick(&self, _: usize) {
            self.0.store(true, SeqCst);
        }
    }

    let d = directory();
    let target = run(&d, 64, 1);
    let (d, kicked, done) = (&d, &Acked(AtomicBool::new(false)), &AtomicBool::new(false));
    std::thread::scope(|scope| {
        let flush = scope.spawn(move || {
            d.flush(1, 0, 0, &targets(&[64]), kicked);
            done.store(true, SeqCst);
        });
        let was_kicked = within_bound(&kicked.0);
        std::thread::sleep(Duration::from_millis(50));
        let waited = !done.load(SeqCst);
        d.slot(1, 64).park(target);
        let finished = within_bound(done);
        if !finished {
            // Ends the wait, as the target's own flush would, so the scope can join.
            d.entry(1).flushing[1].set(1);
        }
        flush.join().unwrap();
        assert!(was_kicked, "the flush kicked the target's CPU");
        assert!(waited, "the flush waited while the target ran");
        assert!(finished, "the flush ended once the target left its run");
    });
    assert!(
        d.take_stale(1, 64),
        "the target keeps its mark for its next run"
    );
}

#[test]
fn two_vps_that_flush_each_other_both_finish() {
    struct Acked;

    impl Kick for Acked {
        // Both wait in hv, whose NMI handler acks the kick without ending the run.
        fn kick(&self, _: usize) {}
    }

    let d = directory();
    let a = run(&d, 0, 0);
    let b = run(&d, 1, 1);
    let d = &d;
    std::thread::scope(|scope| {
        let flushes = [(0, 1), (1, 0)].map(|(i, t)| {
            scope.spawn(move || {
                d.flush(1, i, i, &targets(&[t]), &Acked);
            })
        });
        for f in flushes {
            f.join().unwrap();
        }
    });
    assert!(
        d.finish_flush(1, 0) && d.finish_flush(1, 1),
        "each drops what the other flushed"
    );
    d.slot(1, 0).park(a);
    d.slot(1, 1).park(b);
}
