// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::io;
use std::thread;
use std::time::Duration;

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
    assert_eq!(mapped_gpas(&fake, &partition).len(), WINDOW_PAGES);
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
    window.start();
    assert_eq!(churn(&partition, &window, 3).unwrap(), 3);
    assert_eq!(mapped_gpas(&fake, &partition).len(), WINDOW_PAGES);
    window.end();
    assert_eq!(churn(&partition, &window, 3).unwrap(), 0);
}

#[test]
fn does_not_churn_before_the_payload_is_ready() {
    let (window, partition, _fake) = window();
    thread::scope(|scope| {
        scope.spawn(|| {
            thread::sleep(Duration::from_millis(20));
            window.end();
        });
        assert_eq!(churn(&partition, &window, 3).unwrap(), 0);
    });
}

/// The payload's exit with status 0: `OUT` of 0 to the exit port.
fn exit() -> Message {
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
        port: EXIT_PORT,
        access_info: 1,
        instruction_byte_count: 0,
        reserved: 0,
        rax: 0,
        instruction_bytes: [0; 16],
        ds: SegmentRegister::default(),
        es: SegmentRegister::default(),
        rcx: 0,
        rsi: 0,
        rdi: 0,
    };
    message(MessageType::X64_IO_PORT_INTERCEPT, io)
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
    let ran = run(&mut vp, &window, &mut Finishing(&window)).unwrap();
    // The rounds were done only after the exit came; the VP's thread ran on its first CPU.
    assert_eq!(ran, (0, 0, false, 1));
    assert!(window.state().done);
}
