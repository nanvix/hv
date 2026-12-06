// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::super::hvlog::HvLog;
use super::{Check, Predictions, compare};

const SMT: &str = "CPUID doesn't give the SMT level: only the bootstrap processor runs a root vCPU";
const UNITS: &str = "hv refuses to start: the DMAR's units: NoCatchAll";

fn check(id: &str, verdict: &str, stops: bool, message: Option<&str>) -> Check {
    Check {
        id: id.into(),
        verdict: verdict.into(),
        stops,
        message: message.map(Into::into),
        detail: None,
    }
}

/// A machine whose probe can't decide BootInfo, and predicts the SMT line and a refusal of the
/// DMAR's units, after which hv runs no check.
fn predictions() -> Predictions {
    Predictions {
        checks: vec![
            check("bootinfo", "unknown", true, None),
            check("locks-host-bridge", "pass", true, None),
            check("survey-smt", "refuse", false, Some(SMT)),
            check("dmar-units", "refuse", true, Some(UNITS)),
            check("x2apic", "unknown", true, None),
        ],
        children_on_every_cpu: Some(false),
        cpus_without_children: vec![6, 9],
    }
}

fn log(errors: &[&str], stop: Option<&str>) -> HvLog {
    HvLog {
        errors: errors.iter().map(|&error| error.into()).collect(),
        stop: stop.map(Into::into),
        cpus: [(0, 0), (3, 6)].into(),
        ..HvLog::default()
    }
}

#[test]
fn agrees_with_a_boot_that_stopped_as_predicted() {
    let found = compare(0, &predictions(), Some(&log(&[SMT, UNITS], Some(UNITS))));
    assert_eq!(found.predicted_stop.as_deref(), Some("dmar-units"));
    assert_eq!(found.stopped_by.as_deref(), Some("dmar-units"));
    assert!(found.mismatches.is_empty() && found.unpredicted.is_empty());
    // hv runs no check after the stop, so x2apic's isn't hv's to decide.
    assert_eq!(found.unknown, ["bootinfo"]);
    assert_eq!(found.cpus_without_children, [(6, Some(3)), (9, None)]);
}

#[test]
fn finds_what_hv_did_otherwise() {
    let other = "hv refuses to start: the firmware lists no DMAR";
    let found = compare(0, &predictions(), Some(&log(&[other], Some(other))));
    assert_eq!(found.mismatches.len(), 2, "{:?}", found.mismatches);
    assert!(found.mismatches[0].starts_with("`survey-smt`: "));
    assert!(found.mismatches[1].ends_with(&format!("but hv stopped on `{other}`")));
    // No check names that line, unless one past the predicted stop does.
    assert_eq!(found.stopped_by, None);
    let mut later = predictions();
    later
        .checks
        .push(check("dmar-present", "refuse", true, Some(other)));
    let found = compare(0, &later, Some(&log(&[other], Some(other))));
    assert_eq!(found.stopped_by.as_deref(), Some("dmar-present"));
    // A refusal whose line the records can't say agrees with a stop that no check names, but names
    // none.
    let mut unsaid = predictions();
    unsaid.checks[3].message = None;
    let panic = "panic at hv/src/main.rs:1:2: oops";
    let found = compare(0, &unsaid, Some(&log(&[panic], Some(panic))));
    assert_eq!(found.predicted_stop.as_deref(), Some("dmar-units"));
    assert_eq!(found.stopped_by, None);

    let found = compare(0, &predictions(), None);
    assert!(found.mismatches[1].ends_with("but hv stopped before its persistent log started"));

    let mut bootinfo = predictions();
    bootinfo.checks[0] = check("bootinfo", "refuse", true, Some("BootInfo is invalid: Map"));
    let found = compare(0, &bootinfo, None);
    assert!(found.mismatches.is_empty() && found.unknown.is_empty());
}

#[test]
fn leaves_unseen_what_a_log_may_have_lost() {
    let mut lost = log(&[UNITS], Some(UNITS));
    lost.lost = true;
    let found = compare(0, &predictions(), Some(&lost));
    assert!(found.mismatches.is_empty(), "{:?}", found.mismatches);
    assert_eq!(found.unseen, ["survey-smt"]);
}

#[test]
fn lists_refusals_that_no_check_predicts() {
    let mut passes = predictions();
    passes.checks.truncate(2);
    let no_root = "the root kernel can't boot: its bzImage header: Magic; hv runs no root";
    let panic = "panic at hv/src/main.rs:1:2: oops";
    let found = compare(0, &passes, Some(&log(&[no_root, panic], Some(panic))));
    assert!(found.mismatches.is_empty());
    assert_eq!(found.unpredicted, [panic, no_root]);
}

#[test]
fn matches_a_stop_whose_line_the_records_cant_say() {
    // The DMAR's units refuse, but the records can't say which unit's line hv logs.
    let mut units = predictions();
    units.checks[3] = check("dmar-units", "refuse", true, None);
    let line = "hv refuses to start: the DMAR's units: OutsideIdentity";
    let found = compare(0, &units, Some(&log(&[SMT, line], Some(line))));
    assert!(found.mismatches.is_empty(), "{:?}", found.mismatches);
    // A stop on a line that another check predicts is that check's.
    let found = compare(0, &units, Some(&log(&[SMT], Some(SMT))));
    assert!(found.mismatches[0].ends_with(&format!("but hv stopped on `{SMT}`")));
    let found = compare(0, &units, Some(&log(&[SMT], None)));
    assert!(found.mismatches[0].ends_with("stops at this check, but hv didn't stop"));
    // BootInfo's refusal stops hv before its log starts, so a log that survived contradicts it.
    let mut bootinfo = predictions();
    bootinfo.checks[0] = check("bootinfo", "refuse", true, None);
    let panic = "panic at hv/src/main.rs:1:2: oops";
    let found = compare(0, &bootinfo, Some(&log(&[panic], Some(panic))));
    let why = format!("stops before its log starts, but hv stopped on `{panic}`");
    assert!(
        found.mismatches[0].ends_with(&why),
        "{:?}",
        found.mismatches
    );
}
