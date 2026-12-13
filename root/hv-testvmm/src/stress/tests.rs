// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::hint;
use std::io;
use std::thread;
use std::time::{Duration, Instant};

use libhv::Hv;
use libhv::hv_abi::message::{
    AccessType, ExecutionState, InterceptHeader, IoPortIntercept, Message, MessageType,
};
use libhv::hv_abi::register::SegmentRegister;
use libhv::hv_abi::vp::VpIndex;
use libhv_fake::{FakeHv, message};

use super::*;
use crate::{EXIT_PORT, PAYLOAD};

/// A window mapped into a partition of a fake hv. The caller's bindings drop the partition before
/// the window, as `(window, partition, fake)` do.
fn window() -> (Window, Partition, FakeHv) {
    let fake = FakeHv::new();
    let window = Window::new().unwrap();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    window.map(&partition).unwrap();
    (window, partition, fake)
}

fn mapped_gpas(fake: &FakeHv, partition: &Partition) -> Vec<u64> {
    let mappings = fake.mappings(partition.id().0);
    mappings.iter().map(|mapping| mapping.gpa).collect()
}

/// A word of the test's own, which stands for one of the VM's shared words.
fn shared(word: &mut u64) -> Shared {
    Shared(word)
}

#[test]
fn sees_a_write_to_an_unmapped_page_and_puts_its_contents_back() {
    let (window, partition, fake) = window();
    let page = 3;
    window.unmap(&partition, page).unwrap();
    assert!(!mapped_gpas(&fake, &partition).contains(&(WINDOW + 3 * 0x1000)));
    // SAFETY: The page is unmapped, and only raw pointers reach the window.
    unsafe { window.page(page).wrapping_add(9).write_volatile(42) };
    let mut saved = [0; WORDS];
    window.fill(page, &mut saved, SENTINEL_TAG | 7);
    assert_eq!(saved[9], 42);
    assert_eq!(window.changed(page, SENTINEL_TAG | 7), None);
    // A write that used the page's translation after its unmap: what the stress looks for.
    // SAFETY: As above.
    unsafe { window.page(page).wrapping_add(500).write_volatile(1) };
    assert_eq!(window.changed(page, SENTINEL_TAG | 7), Some(500));
    window.restore(page, &saved);
    // SAFETY: As above.
    let kept = unsafe { window.page(page).wrapping_add(9).read_volatile() };
    // SAFETY: As above.
    let cleared = unsafe { window.page(page).wrapping_add(500).read_volatile() };
    assert_eq!((kept, cleared), (42, 0));
    window.remap(&partition, page).unwrap();
    // The window's pages, and the flush page.
    assert_eq!(mapped_gpas(&fake, &partition).len(), WINDOW_PAGES + 1);
}

#[test]
fn waits_for_a_page_until_it_is_back_or_the_stress_ends() {
    let (window, partition, _fake) = window();
    assert!(window.await_mapped(0));
    window.unmap(&partition, 0).unwrap();
    thread::scope(|scope| {
        scope.spawn(|| {
            thread::sleep(Duration::from_millis(20));
            window.remap(&partition, 0).unwrap();
        });
        assert!(window.await_mapped(0));
    });
    window.unmap(&partition, 1).unwrap();
    thread::scope(|scope| {
        scope.spawn(|| {
            thread::sleep(Duration::from_millis(20));
            window.end();
        });
        assert!(!window.await_mapped(1));
    });
}

#[test]
fn churns_once_the_payload_is_ready_and_stops_once_the_stress_ends() {
    let (window, partition, fake) = window();
    let mut flag = 0;
    let flag = shared(&mut flag);
    window.start();
    assert_eq!(churn(&partition, &window, 3, flag).unwrap(), 3);
    assert_eq!(mapped_gpas(&fake, &partition).len(), WINDOW_PAGES + 1);
    window.end();
    assert_eq!(churn(&partition, &window, 3, flag).unwrap(), 0);
}

#[test]
fn does_not_churn_before_the_payload_is_ready() {
    let (window, partition, _fake) = window();
    let mut flag = 0;
    let flag = shared(&mut flag);
    thread::scope(|scope| {
        scope.spawn(|| {
            thread::sleep(Duration::from_millis(20));
            window.end();
        });
        assert_eq!(churn(&partition, &window, 3, flag).unwrap(), 0);
    });
}

/// The payload's write of `rax` to port `port`, with `OUT`.
fn out(port: u16, rax: u64) -> Message {
    let header = InterceptHeader {
        vp: VpIndex(0),
        instruction_length_and_cr8: 1,
        access_type: AccessType::WRITE,
        execution_state: ExecutionState::default(),
        cs: SegmentRegister::default(),
        rip: PAYLOAD,
        rflags: 2,
    };
    let io = IoPortIntercept {
        header,
        port,
        access_info: 1,
        instruction_byte_count: 0,
        reserved: 0,
        rax,
        instruction_bytes: [0; 16],
        ds: SegmentRegister::default(),
        es: SegmentRegister::default(),
        rcx: 0,
        rsi: 0,
        rdi: 0,
    };
    message(MessageType::X64_IO_PORT_INTERCEPT, io)
}

/// The payload's exit with status 0: `OUT` of 0 to the exit port.
fn exit() -> Message {
    out(EXIT_PORT, 0)
}

/// A console whose flush, which the payload's exit brings, sees the stress's rounds done, as a
/// flush that took long enough for the last round to end would.
struct Finishing<'a>(&'a Window);

impl Write for Finishing<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        self.0.finish();
        Ok(())
    }
}

#[test]
fn reads_whether_the_rounds_were_done_when_the_payload_exits() {
    let (window, partition, fake) = window();
    let mut vp = partition.create_vp(0).unwrap();
    partition.finalize().unwrap();
    fake.on_run(partition.id().0, 0, |run| *run.message = exit());
    let mut answer = ASKED;
    let ran = run(
        &mut vp,
        &partition,
        &window,
        shared(&mut answer),
        &mut Finishing(&window),
    )
    .unwrap();
    // The rounds were done only after the exit came; the VP's thread ran on its first CPU.
    assert_eq!(ran, (0, 0, false, 1));
    assert!(window.state().done);
}

/// Waits up to 10 s for `what`, and says whether it came.
fn awaits(what: impl Fn() -> bool) -> bool {
    let start = Instant::now();
    while !what() {
        if start.elapsed() > Duration::from_secs(10) {
            return false;
        }
        thread::sleep(Duration::from_millis(1));
    }
    true
}

#[test]
fn keeps_a_flagged_page_unmapped_until_the_report_lets_it_go() {
    let (window, partition, fake) = window();
    let mut flag = 1;
    let flag = shared(&mut flag);
    window.start();
    let (watch, mapper) = (&window, &partition);
    thread::scope(|scope| {
        let churned = scope.spawn(move || churn(mapper, watch, 1, flag));
        // Round 0 unmapped page 0, which the payload flagged, and keeps it unmapped.
        assert!(awaits(|| window.state().held == Some(0)));
        assert!(!mapped_gpas(&fake, &partition).contains(&WINDOW));
        window.release();
        assert_eq!(churned.join().unwrap().unwrap(), 1);
    });
    assert!(mapped_gpas(&fake, &partition).contains(&WINDOW));
}

#[test]
fn lets_a_flagged_page_go_once_the_payloads_access_to_it_exits() {
    let (window, partition, _fake) = window();
    let mut flag = 1;
    let flag = shared(&mut flag);
    window.start();
    let (watch, mapper) = (&window, &partition);
    thread::scope(|scope| {
        let churned = scope.spawn(move || churn(mapper, watch, 1, flag));
        assert!(awaits(|| window.state().held == Some(0)));
        // The VP's thread, which waits for the page, lets it go, and the round maps it again.
        assert!(window.await_mapped(0));
        assert_eq!(churned.join().unwrap().unwrap(), 1);
    });
}

#[test]
fn holds_no_flagged_page_that_the_vps_thread_already_waits_for() {
    let (window, partition, _fake) = window();
    let mut flag = 1;
    let flag = shared(&mut flag);
    window.start();
    let (watch, mapper) = (&window, &partition);
    thread::scope(|scope| {
        // The payload flagged page 0, and its next access to the page exited before the flag
        // reached round 0, which unmapped it: the VP's thread waits for the page first.
        let waiter = scope.spawn(move || {
            let start = Instant::now();
            while watch.state().mapped[0] && start.elapsed() < Duration::from_secs(10) {
                hint::spin_loop();
            }
            watch.await_mapped(0)
        });
        let churned = scope.spawn(move || churn(mapper, watch, 1, flag));
        let done = awaits(|| churned.is_finished());
        if !done {
            // The round waits for the report to let the page go, and the VP's thread for the
            // round: only the stress's end lets them go.
            window.end();
        }
        assert!(done, "the round and the VP's thread waited for each other");
        assert_eq!(churned.join().unwrap().unwrap(), 1);
        assert!(waiter.join().unwrap());
    });
}

#[test]
fn holds_only_an_unmapped_page_that_its_round_isnt_mapping_again() {
    let (window, partition, _fake) = window();
    assert!(!window.hold(5));
    window.unmap(&partition, 5).unwrap();
    assert!(window.hold(5) && window.hold(5));
    window.release();
    window.state().restoring = Some(5);
    assert!(!window.hold(5));
}

/// Runs the VP, whose runs end with `messages`, with page 5 unmapped, and returns the report's
/// answer and the page that a report holds once the payload has exited.
fn report(messages: [Message; 2], unmapped: bool) -> (u64, Option<usize>) {
    let (window, partition, fake) = window();
    let mut vp = partition.create_vp(0).unwrap();
    partition.finalize().unwrap();
    if unmapped {
        window.unmap(&partition, 5).unwrap();
    }
    for message in messages {
        fake.on_run(partition.id().0, 0, move |run| *run.message = message);
    }
    let mut answer = ASKED;
    let answer = shared(&mut answer);
    let ran = run(&mut vp, &partition, &window, answer, &mut Vec::new());
    assert_eq!(ran.unwrap().0, 0);
    // The flush page's unmap and map, which give the partition its next generation, leave it
    // mapped.
    assert!(mapped_gpas(&fake, &partition).contains(&FLUSH_GPA));
    let held = window.state().held;
    (answer.get(), held)
}

#[test]
fn keeps_a_reported_page_unmapped_until_the_payloads_next_exit() {
    assert_eq!(report([out(STALE_PORT, 5), exit()], true), (HELD, None));
}

#[test]
fn answers_late_for_a_reported_page_that_is_mapped_again() {
    assert_eq!(report([out(STALE_PORT, 5), exit()], false), (LATE, None));
}
