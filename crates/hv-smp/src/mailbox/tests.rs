// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::vec::Vec;

use super::Mailbox;

#[test]
fn a_round_takes_every_pending_kind() {
    let mailbox = Mailbox::new();
    assert!(!mailbox.has_pending());
    let first = mailbox.post(0b01);
    let second = mailbox.post(0b10);
    assert!(mailbox.has_pending());
    let service = mailbox.begin().unwrap();
    let (round, kinds) = service.take();
    assert_eq!(kinds, 0b11);
    assert!(!mailbox.has_pending());
    assert!(!first.is_acked() && !second.is_acked());
    let service = round.ack();
    assert!(first.is_acked() && second.is_acked());
    let (round, kinds) = service.take();
    assert_eq!(kinds, 0);
    round.ack().end();
}

#[test]
fn a_request_after_the_take_waits_for_the_next_round() {
    let mailbox = Mailbox::new();
    let first = mailbox.post(0b01);
    let (round, _) = mailbox.begin().unwrap().take();
    let second = mailbox.post(0b01);
    let service = round.ack();
    assert!(first.is_acked() && !second.is_acked());
    let (round, kinds) = service.take();
    assert_eq!(kinds, 0b01);
    round.ack().end();
    assert!(second.is_acked());
}

#[test]
fn a_request_waits_for_its_own_mailbox() {
    let (a, b) = (Mailbox::new(), Mailbox::new());
    // Both requests get generation 1, each in its own mailbox.
    let to_a = a.post(0b01);
    let to_b = b.post(0b01);
    let (round, _) = b.begin().unwrap().take();
    round.ack().end();
    assert!(to_b.is_acked() && !to_a.is_acked());
}

#[test]
fn only_one_service_runs_at_a_time() {
    let mailbox = Mailbox::new();
    let service = mailbox.begin().unwrap();
    assert!(mailbox.begin().is_none());
    service.end();
    mailbox.begin().unwrap().end();
}

#[test]
fn a_refused_service_counts_as_pending_until_the_next_round() {
    let mailbox = Mailbox::new();
    let service = mailbox.begin().unwrap();
    assert!(!mailbox.has_pending());
    assert!(mailbox.begin().is_none());
    service.end();
    assert!(mailbox.has_pending());
    // A service that takes no round leaves the refusal pending.
    mailbox.begin().unwrap().end();
    assert!(mailbox.has_pending());
    let (round, _) = mailbox.begin().unwrap().take();
    assert!(!mailbox.has_pending());
    round.ack().end();
}

#[test]
fn every_request_is_acked_after_its_kinds_are_taken() {
    const SENDERS: u16 = 4;
    const REQUESTS: usize = 2_000;
    static MAILBOX: Mailbox = Mailbox::new();
    static STOP: AtomicBool = AtomicBool::new(false);
    let server = thread::spawn(|| {
        let mut seen = 0u16;
        while !STOP.load(Ordering::Relaxed) {
            if let Some(service) = MAILBOX.begin() {
                let (round, kinds) = service.take();
                seen |= kinds;
                round.ack().end();
            }
            thread::yield_now();
        }
        seen
    });
    let senders: Vec<_> = (0..SENDERS)
        .map(|sender| {
            thread::spawn(move || {
                for _ in 0..REQUESTS {
                    let request = MAILBOX.post(1 << sender);
                    while !request.is_acked() {
                        thread::yield_now();
                    }
                }
            })
        })
        .collect();
    for sender in senders {
        sender.join().unwrap();
    }
    STOP.store(true, Ordering::Relaxed);
    assert_eq!(server.join().unwrap(), (1 << SENDERS) - 1);
}
