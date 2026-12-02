// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The test harness: it runs every case and reports each check, in the style of kvm-unit-tests.

use crate::catch::Exception;
use crate::cmdline::Env;
use crate::console::println;

/// A test case: its name, and the function that runs its checks.
pub type Case = (&'static str, fn(&mut Harness));

/// Reports the checks of a run, and counts their outcomes.
pub struct Harness {
    env: Env,
    case: &'static str,
    passed: u32,
    failed: u32,
    skipped: u32,
}

impl Harness {
    /// Where the payload runs.
    pub fn env(&self) -> Env {
        self.env
    }

    /// Reports a check, which passed if `ok`.
    pub fn check(&mut self, what: &str, ok: bool) {
        let outcome = if ok {
            self.passed += 1;
            "PASS"
        } else {
            self.failed += 1;
            "FAIL"
        };
        println!("{outcome}: {}: {what}", self.case);
    }

    /// Reports a check that applies only under hv. Native runs skip it, without calling `check`.
    pub fn check_under_hv(&mut self, what: &str, check: impl FnOnce() -> bool) {
        match self.env {
            Env::Hv => self.check(what, check()),
            Env::Native => self.skip(what, "only under hv"),
        }
    }

    /// Reports a check that `result` is the exception `vector`.
    pub fn check_raises<T>(&mut self, what: &str, result: Result<T, Exception>, vector: u8) {
        self.check(
            what,
            result.is_err_and(|exception| exception.vector == vector),
        );
    }

    /// Reports a check that doesn't apply, and why.
    pub fn skip(&mut self, what: &str, why: &str) {
        self.skipped += 1;
        println!("SKIP: {}: {what} ({why})", self.case);
    }
}

/// Runs `cases` in `env`, then prints a summary. Returns whether every check passed.
pub fn run(env: Env, cases: &[Case]) -> bool {
    let mut harness = Harness {
        env,
        case: "",
        passed: 0,
        failed: 0,
        skipped: 0,
    };
    for &(name, case) in cases {
        harness.case = name;
        case(&mut harness);
    }
    let Harness {
        passed,
        failed,
        skipped,
        ..
    } = harness;
    println!("SUMMARY: {passed} passed, {failed} failed, {skipped} skipped");
    failed == 0
}
