// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::thread;
use std::vec::Vec;

use hv_virt::signal::ApSignal;

use super::{Latch, Pending};

#[test]
fn a_latch_summarizes_its_signals_in_order_and_empties() {
    let latch = Latch::new();
    let mut taker = latch.taker().expect("the taker is in");
    latch.signal(ApSignal::Sipi { vector: 1 });
    latch.signal(ApSignal::Init);
    latch.signal(ApSignal::Sipi { vector: 0x9a });
    latch.signal(ApSignal::Sipi { vector: 0x9b });
    assert_eq!(
        taker.take(),
        Pending {
            init: true,
            sipi: Some(0x9a)
        }
    );
    assert_eq!(taker.take(), Pending::NONE);
    assert!(latch.is_empty());
}

#[test]
fn a_latch_hands_out_its_taker_once() {
    let latch = Latch::new();
    assert!(latch.taker().is_some());
    assert!(latch.taker().is_none());
}

#[test]
fn words_round_trip() {
    for (init, sipi) in [
        (false, None),
        (true, None),
        (false, Some(0)),
        (true, Some(0xff)),
    ] {
        let p = Pending { init, sipi };
        assert_eq!(Pending::from_word(p.word()), p);
    }
}

#[test]
fn concurrent_signals_are_all_latched() {
    static LATCH: Latch = Latch::new();
    let mut taker = LATCH.taker().expect("the taker is in");
    let senders: Vec<_> = (0..4u8)
        .map(|vector| {
            thread::spawn(move || {
                LATCH.signal(ApSignal::Init);
                LATCH.signal(ApSignal::Sipi { vector });
            })
        })
        .collect();
    for sender in senders {
        sender.join().expect("sender");
    }
    let p = taker.take();
    assert!(p.init);
    assert!(p.sipi.is_some_and(|vector| vector < 4));
}
