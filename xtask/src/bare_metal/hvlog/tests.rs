// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{MARKER, parse};

/// A DMA fault's report, which hv logs and runs on after.
const FAULT: &str = "VT-d unit 0: DMA write of page 0x1000 by 0x0010 faulted, reason 0x5";

#[test]
fn finds_a_refusal_after_the_marker() {
    let log = parse(
        "hvloader: starting hv\nhv: version 0.1.0\nhv: bootstrap processor: CPU 0, x2APIC ID 8\n\
         hv: 1 of 1 CPUs online\nhv: error: fatal error; hv stops\n\
         hv: error: hv refuses to start: the firmware lists no DMAR\n",
    );
    let refusal = "hv refuses to start: the firmware lists no DMAR";
    assert_eq!(log.errors, [MARKER, refusal]);
    assert_eq!(log.stop.as_deref(), Some(refusal));
    assert_eq!(log.cpus.into_iter().collect::<Vec<_>>(), [(0, 8)]);
    assert!(!log.replayed);
    // A refusal's line counts without the marker too.
    let log = parse(&format!("hv: error: {refusal}\n"));
    assert_eq!(log.stop.as_deref(), Some(refusal));
}

#[test]
fn takes_the_first_error_after_the_marker() {
    // A panic after a DMA fault, then the stop path's errors.
    let log = parse(&format!(
        "hv: bootstrap processor: CPU 0, x2APIC ID 0\nhv: NMI kick round trip on CPU 1, x2APIC ID 2\n\
         hv: error: {FAULT}\nhv: error: fatal error; hv stops\n\
         hv: error: panic at hv/src/main.rs:1:2: test-crash\nhv: error: CPU 1 didn't stop\n\
         hv: error: the other CPUs stopped: 0 of 1\n"
    ));
    let panic = "panic at hv/src/main.rs:1:2: test-crash";
    assert_eq!(log.stop.as_deref(), Some(panic));
    // The errors that hv runs on after, and the stop path's, stay among the errors.
    assert_eq!(log.errors.len(), 5);
    assert_eq!(log.cpus.into_iter().collect::<Vec<_>>(), [(0, 0), (1, 2)]);
    // An exception's report, then its registers.
    let log = parse(
        "hv: the root runs\nhv: error: fatal error; hv stops\n\
         hv: error: exception 14 (#PF), error code 0x2, at 0xffffffff80001234\n\
         hv: error: page-fault address 0x0\nhv: the other CPUs stopped: 3 of 3\n",
    );
    let fault = "exception 14 (#PF), error code 0x2, at 0xffffffff80001234";
    assert_eq!(log.stop.as_deref(), Some(fault));
    // The marker alone, and only the first marker.
    let log = parse("hv: the root runs\nhv: error: fatal error; hv stops\n");
    assert_eq!(log.stop.as_deref(), Some(MARKER));
    let twice = [MARKER, fault, MARKER, panic].map(|message| format!("hv: error: {message}\n"));
    assert_eq!(parse(&twice.concat()).stop.as_deref(), Some(fault));
}

#[test]
fn sees_no_stop_without_the_marker() {
    let online = "hv: error: CPU 3 (x2APIC ID 6) didn't come online\n";
    let log = parse(&format!("{online}hv: 3 of 4 CPUs online\n"));
    assert_eq!(log.errors.len(), 1);
    assert_eq!(log.stop, None);
    // Not even when errors that hv runs on after end the log.
    assert_eq!(parse(&format!("{online}hv: error: {FAULT}\n")).stop, None);
}

#[test]
fn reads_only_whole_records() {
    // A reset cut the log in the middle of a record: x2APIC ID 20's, or a refusal's.
    let log = parse(
        "hv: bootstrap processor: CPU 0, x2APIC ID 8\nhv: NMI kick round trip on CPU 1, x2APIC ID 2",
    );
    assert_eq!(log.cpus.into_iter().collect::<Vec<_>>(), [(0, 8)]);
    let log = parse("hv: error: fatal error; hv stops\nhv: error: hv refuses to st");
    assert_eq!((log.errors.len(), log.stop.as_deref()), (1, Some(MARKER)));
    // A gap that `hvctl log` marks may cut the records on either side of it.
    let log = parse(
        "hv: NMI kick round trip on CPU 1, x2APIC ID 2\n\
         [hvctl: hv overwrote 64 bytes of its log here]\n\
         hv: NMI kick round trip on CPU 2, x2APIC ID 4\nhv: NMI kick round trip on CPU 3, x2APIC ID 6\n",
    );
    assert_eq!(log.cpus.into_iter().collect::<Vec<_>>(), [(3, 6)]);
    // So does one whose mark a reset cut short.
    let log = parse("hv: NMI kick round trip on CPU 1, x2APIC ID 2\n[hvctl: hv over");
    assert!(log.cpus.is_empty());
    // hv's stop ends a record that it cut short, x2APIC ID 20's, with a line break before its
    // marker; after the take-over's fallback, a late record may still land after the marker.
    let log = parse(
        "hv: bootstrap processor: CPU 0, x2APIC ID 8\nhv: NMI kick round trip on CPU 1, x2APIC ID 2\n\
         hv: error: fatal error; hv stops\nhv: NMI kick round trip on CPU 2, x2APIC ID 4\n",
    );
    assert_eq!(log.cpus.into_iter().collect::<Vec<_>>(), [(0, 8)]);
}

#[test]
fn leaves_the_previous_boot_out() {
    let log = parse(
        "hv: persistent log: boot 1; boot 0 ended with:\n\
         hv: error: previous boot: fatal error; hv stops\n\
         hv: error: previous boot: panic at hv/src/main.rs:1:2: test-crash\n\
         hv: previous boot: the other CPUs stopped: 1 of 1\nhv: the root runs\n",
    );
    assert!(log.replayed);
    assert!(log.errors.is_empty());
    assert_eq!(log.stop, None);
}

#[test]
fn sees_where_hv_overwrote_records() {
    assert!(!parse("hv: the root runs\n").lost);
    for mark in [
        "[hvctl: hv overwrote 120 bytes of its log here]",
        "[report: hv overwrote the first 64 bytes of its log]",
    ] {
        assert!(
            parse(&format!("{mark}\nhv: the root runs\n")).lost,
            "{mark}"
        );
    }
}
