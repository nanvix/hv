// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::thread;
use std::vec::Vec;

use super::{TicketLock, Unconstrained};

#[test]
fn unlock_keeps_the_new_value() {
    let lock = TicketLock::<u64, Unconstrained>::new(1);
    let mut guard = lock.lock();
    assert_eq!(*guard.get(), 1);
    *guard.get_mut() = 2;
    guard.unlock();
    let guard = lock.lock();
    assert_eq!(*guard.get(), 2);
    guard.unlock();
}

#[test]
fn into_inner_returns_the_value() {
    let lock = TicketLock::<Vec<u8>, Unconstrained>::new(Vec::from([1, 2]));
    let mut guard = lock.lock();
    guard.get_mut().push(3);
    guard.unlock();
    assert_eq!(lock.into_inner(), [1, 2, 3]);
}

#[test]
fn holders_exclude_each_other() {
    const THREADS: u64 = 4;
    const ROUNDS: u64 = 10_000;
    static COUNTER: TicketLock<(u64, u64), Unconstrained> = TicketLock::new((0, 0));
    let threads: Vec<_> = (0..THREADS)
        .map(|_| {
            thread::spawn(|| {
                for _ in 0..ROUNDS {
                    let mut guard = COUNTER.lock();
                    // A second holder would see the halves differ.
                    let (a, b) = guard.get_mut();
                    assert_eq!(*a, *b);
                    *a += 1;
                    thread::yield_now();
                    *b += 1;
                    guard.unlock();
                }
            })
        })
        .collect();
    for thread in threads {
        thread.join().unwrap();
    }
    let guard = COUNTER.lock();
    assert_eq!(*guard.get(), (THREADS * ROUNDS, THREADS * ROUNDS));
    guard.unlock();
}
