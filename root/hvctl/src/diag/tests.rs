// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::io::{self, Write};

use libhv::Hv;
use libhv_fake::FakeHv;

use super::{log, stats};

#[test]
fn log_writes_the_whole_log_across_reads() {
    let fake = FakeHv::new();
    // Longer than one LOG_READ returns.
    let text: String = (0..5000)
        .map(|i| char::from(b'a' + (i % 26) as u8))
        .collect();
    fake.log(&text);
    let mut out = Vec::new();
    log(&Hv::with_device(fake), &mut out, false).unwrap();
    assert_eq!(out, text.as_bytes());
}

#[test]
fn log_marks_what_hv_overwrote() {
    let fake = FakeHv::new();
    fake.log("hv: one\nhv: two\n");
    fake.overwrite_log(8);
    let mut out = Vec::new();
    log(&Hv::with_device(fake), &mut out, false).unwrap();
    let text = String::from_utf8(out).unwrap();
    assert_eq!(
        text,
        "[hvctl: hv overwrote 8 bytes of its log here]\nhv: two\n"
    );
}

#[test]
fn log_stops_quietly_at_a_closed_pipe() {
    struct Closed;
    impl Write for Closed {
        fn write(&mut self, _: &[u8]) -> io::Result<usize> {
            Err(io::ErrorKind::BrokenPipe.into())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let fake = FakeHv::new();
    fake.log("hv: started\n");
    log(&Hv::with_device(fake), &mut Closed, true).unwrap();
}

#[test]
fn stats_writes_hvs_counters() {
    let fake = FakeHv::new();
    fake.log("hv: started\n");
    let hv = Hv::with_device(fake);
    let _partition = hv.create_partition().unwrap();
    let mut out = Vec::new();
    stats(&hv, &mut out).unwrap();
    let text = String::from_utf8(out).unwrap();
    assert_eq!(
        text,
        "partitions  1\npool_frames 0\npool_free   0\nlog_bytes   12\n"
    );
}
