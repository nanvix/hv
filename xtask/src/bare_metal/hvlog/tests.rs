// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::parse;

#[test]
fn finds_a_refusal_before_the_other_cpus_start() {
    let log = parse(
        "hvloader: starting hv\nhv: version 0.1.0\nhv: bootstrap processor: CPU 0, x2APIC ID 8\n\
         hv: error: hv refuses to start: the firmware lists no DMAR\n",
    );
    let refusal = "hv refuses to start: the firmware lists no DMAR";
    assert_eq!(log.errors, [refusal]);
    assert_eq!(log.stop.as_deref(), Some(refusal));
    assert_eq!(log.cpus.into_iter().collect::<Vec<_>>(), [(0, 8)]);
    assert!(!log.replayed);
}

#[test]
fn finds_a_panic_before_the_stop_path() {
    let log = parse(
        "hv: bootstrap processor: CPU 0, x2APIC ID 0\nhv: NMI kick round trip on CPU 1, x2APIC ID 2\n\
         hv: error: panic at hv/src/main.rs:1:2: test-crash\nhv: error: CPU 1 didn't stop\n\
         hv: error: the other CPUs stopped: 0 of 1\n",
    );
    let panic = "panic at hv/src/main.rs:1:2: test-crash";
    assert_eq!(log.stop.as_deref(), Some(panic));
    // The stop path's errors stay among the errors, after the report's.
    let stopped = [panic, "CPU 1 didn't stop", "the other CPUs stopped: 0 of 1"];
    assert_eq!(log.errors, stopped);
    assert_eq!(log.cpus.into_iter().collect::<Vec<_>>(), [(0, 0), (1, 2)]);
}

#[test]
fn takes_a_reports_first_line_as_its_cause() {
    // An exception's report, then its registers.
    let log = parse(
        "hv: the root runs\nhv: error: exception 14 (#PF), error code 0x2, at 0xffffffff80001234\n\
         hv: error: page-fault address 0x0\nhv: error: cs 0x8, rflags 0x46, rsp 0x1000, ss 0x10\n\
         hv: the other CPUs stopped: 3 of 3\n",
    );
    let fault = "exception 14 (#PF), error code 0x2, at 0xffffffff80001234";
    assert_eq!(log.stop.as_deref(), Some(fault));
    // The watchdog's report, then test-crash's check that the stopped CPUs no longer answer.
    let log = parse(
        "hv: error: watchdog: CPU 1 has been in hv for 2000 ms\n\
         hv: error: watchdog: it was at RIP 0x1000, RSP 0x2000, RFLAGS 0x2\n\
         hv: the other CPUs stopped: 1 of 1\n\
         hv: test-crash: none of the 1 stopped CPUs answers a kick\n",
    );
    let stuck = "watchdog: CPU 1 has been in hv for 2000 ms";
    assert_eq!(log.stop.as_deref(), Some(stuck));
}

#[test]
fn sees_no_stop_after_an_error_that_hv_runs_past() {
    let log = parse("hv: error: CPU 3 (x2APIC ID 6) didn't come online\nhv: 3 of 4 CPUs online\n");
    assert_eq!(log.errors.len(), 1);
    assert_eq!(log.stop, None);
}

#[test]
fn leaves_the_previous_boot_out() {
    let log = parse(
        "hv: persistent log: boot 1; boot 0 ended with:\n\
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
