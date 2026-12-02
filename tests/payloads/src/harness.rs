// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The test harness: it runs every case and reports each check, in the style of kvm-unit-tests.

use core::fmt::Display;

use crate::boot::Info;
use crate::catch::Exception;
use crate::cmdline::Env;
use crate::console::println;

/// A test case: its name, and the function that runs its checks.
pub type Case = (&'static str, fn(&mut Harness<'_>));

/// Reports the checks of a run, and counts their outcomes.
pub struct Harness<'a> {
    env: Env,
    boot: &'a Info,
    case: &'static str,
    passed: u32,
    failed: u32,
    skipped: u32,
}

impl<'a> Harness<'a> {
    /// Where the payload runs.
    pub fn env(&self) -> Env {
        self.env
    }

    /// What the loader passed to the payload.
    pub fn boot(&self) -> &'a Info {
        self.boot
    }

    /// Reports a check, which passed if `ok`.
    pub fn check(&mut self, what: impl Display, ok: bool) {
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
    pub fn check_under_hv(&mut self, what: impl Display, check: impl FnOnce() -> bool) {
        match self.env {
            Env::Hv => self.check(what, check()),
            Env::Native => self.skip(what, "only under hv"),
        }
    }

    /// Reports a check that `result` is the exception `vector`.
    pub fn check_raises<T>(
        &mut self,
        what: impl Display,
        result: Result<T, Exception>,
        vector: u8,
    ) {
        self.check(
            what,
            result.is_err_and(|exception| exception.vector == vector),
        );
    }

    /// Reports a check that doesn't apply, and why.
    pub fn skip(&mut self, what: impl Display, why: &str) {
        self.skipped += 1;
        println!("SKIP: {}: {what} ({why})", self.case);
    }
}

/// Runs `cases` in `env` with the boot information `boot`, then prints a summary. Returns whether
/// every check passed.
pub fn run(env: Env, boot: &Info, cases: &[Case]) -> bool {
    let mut harness = Harness {
        env,
        boot,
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
