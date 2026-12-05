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
    assert_eq!(
        log.stop.as_deref(),
        Some("panic at hv/src/main.rs:1:2: test-crash")
    );
    assert_eq!(log.cpus.into_iter().collect::<Vec<_>>(), [(0, 0), (1, 2)]);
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
