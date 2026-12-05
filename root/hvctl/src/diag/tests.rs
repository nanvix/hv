// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::io::{self, Write};

use libhv::hv_abi::diag::{ExitCounts, ExitStats, FrameStats, LOG_READ_MAX};
use libhv::{Hv, uapi};
use libhv_fake::FakeHv;

use super::{exit_stats, frame_stats, log, room, stats};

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
fn log_puts_the_mark_on_a_line_of_its_own() {
    /// hvctl's output, which makes hv's ring overwrite bytes once hvctl has written a read.
    struct Out {
        overwrite: Option<FakeHv>,
        text: Vec<u8>,
    }
    impl Write for Out {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            self.text.extend_from_slice(bytes);
            Ok(bytes.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            if let Some(fake) = self.overwrite.take() {
                fake.overwrite_log(LOG_READ_MAX as u64 + 8);
            }
            Ok(())
        }
    }
    let fake = FakeHv::new();
    // The first read ends after the second record's first byte.
    let first = format!("{}\n", "x".repeat(LOG_READ_MAX as usize - 2));
    fake.log(&first);
    fake.log("hv: split record\n");
    let mut out = Out {
        overwrite: Some(fake.clone()),
        text: Vec::new(),
    };
    log(&Hv::with_device(fake), &mut out, false).unwrap();
    let text = String::from_utf8(out.text).unwrap();
    let mark = "[hvctl: hv overwrote 8 bytes of its log here]";
    assert_eq!(text, format!("{first}h\n{mark}\n record\n"));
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
    let hv = Hv::with_device(fake.clone());
    let _partition = hv.create_partition().unwrap();
    let mut out = Vec::new();
    stats(&hv, &mut out).unwrap();
    let text = String::from_utf8(out).unwrap();
    let counters = "pool_frames    0\npool_free      0\nlog_bytes      12\n";
    assert_eq!(
        text,
        format!("partitions     1\npartitions_max 255\n{counters}")
    );
    // Without a partition limit from hv, there's no `partitions_max`.
    fake.set_info(uapi::Info::default());
    let mut out = Vec::new();
    stats(&hv, &mut out).unwrap();
    let text = String::from_utf8(out).unwrap();
    assert_eq!(text, format!("partitions     1\n{counters}"));
}

#[test]
fn room_refuses_a_child_beyond_hvs_limit() {
    let fake = FakeHv::new();
    let hv = Hv::with_device(fake.clone());
    // The root and one child.
    fake.set_info(uapi::Info {
        max_partitions: 2,
        ..Default::default()
    });
    room(&hv).unwrap();
    let _child = hv.create_partition().unwrap();
    let error = room(&hv).unwrap_err().to_string();
    assert!(error.contains("as many children as it can (1,"), "{error}");
    // Without a partition limit from hv, hvctl leaves the VMM to find out.
    fake.set_info(uapi::Info::default());
    room(&hv).unwrap();
}

#[test]
fn exit_stats_writes_the_reasons_that_vps_exited_for() {
    let fake = FakeHv::new();
    let mut exits = ExitStats::default();
    exits.reasons[30] = ExitCounts {
        root: 7,
        children: 0,
    };
    exits.reasons[48] = ExitCounts {
        root: 0,
        children: 3,
    };
    // A reason that the SDM doesn't name, which hv counts all the same.
    exits.reasons[100] = ExitCounts {
        root: 1,
        children: 2,
    };
    // The exits of a kind that VMX has no basic reason for, such as SVM's instructions under SVM.
    exits.other = ExitCounts {
        root: 4,
        children: 5,
    };
    fake.set_exit_stats(exits);
    let mut out = Vec::new();
    exit_stats(&Hv::with_device(fake), &mut out).unwrap();
    let text = String::from_utf8(out).unwrap();
    let rows: Vec<Vec<&str>> = (text.lines())
        .map(|line| line.split_whitespace().collect())
        .collect();
    let expected = [
        vec!["reason", "name", "root", "children"],
        vec!["30", "IO_INSTRUCTION", "7", "0"],
        vec!["48", "EPT_VIOLATION", "0", "3"],
        vec!["100", "1", "2"],
        vec!["128", "other", "4", "5"],
    ];
    assert_eq!(rows, expected);
}

#[test]
fn frame_stats_writes_hvs_census() {
    let fake = FakeHv::new();
    fake.set_frame_stats(FrameStats {
        frames: 1000,
        hv: 100,
        root: 600,
        shared: 50,
        pool_free: 40,
        pool_used: 10,
        reserved: 200,
    });
    let mut out = Vec::new();
    frame_stats(&Hv::with_device(fake), &mut out).unwrap();
    let text = String::from_utf8(out).unwrap();
    let expected = [
        "frames         1000",
        "hv             100",
        "root           600",
        "shared         50",
        "pool_free      40",
        "pool_used      10",
        "reserved       200",
    ];
    assert_eq!(text.lines().collect::<Vec<_>>(), expected);
}
