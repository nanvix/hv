// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The test harness: it runs cases on a CPU and reports each check, in the style of
//! kvm-unit-tests. The BSP's checks print as `PASS: <case>: <check>`, and an AP's as
//! `PASS: cpu <x2APIC ID>: <case>: <check>`.

use core::fmt::Display;

use crate::boot::Info;
use crate::catch::Exception;
use crate::cmdline::Env;
use crate::console::println;

/// A test case: its name, and the function that runs its checks.
pub type Case = (&'static str, fn(&mut Harness));

/// How many checks passed, failed, and were skipped.
#[derive(Clone, Copy, Default)]
pub struct Summary {
    pub passed: u32,
    pub failed: u32,
    pub skipped: u32,
}

impl Summary {
    /// Prints the summary line, and returns whether every check passed.
    pub fn report(&self) -> bool {
        let Self {
            passed,
            failed,
            skipped,
        } = self;
        println!("SUMMARY: {passed} passed, {failed} failed, {skipped} skipped");
        *failed == 0
    }
}

/// Reports the checks that a CPU runs, and counts their outcomes.
pub struct Harness {
    env: Env,
    boot: &'static Info,
    cpu: u32,
    bsp: bool,
    case: &'static str,
    summary: Summary,
}

impl Harness {
    /// A harness for the CPU with the x2APIC ID `cpu`, the BSP if `bsp`, which runs in `env` with
    /// what the loader passed in `boot`.
    pub fn new(env: Env, boot: &'static Info, cpu: u32, bsp: bool) -> Self {
        Self {
            env,
            boot,
            cpu,
            bsp,
            case: "",
            summary: Summary::default(),
        }
    }

    /// Where the payload runs.
    pub fn env(&self) -> Env {
        self.env
    }

    /// What the loader passed to the payload.
    pub fn boot(&self) -> &'static Info {
        self.boot
    }

    /// Whether the harness runs on the BSP.
    pub fn bsp(&self) -> bool {
        self.bsp
    }

    /// Runs `cases`, in order.
    pub fn run(&mut self, cases: &[Case]) {
        for &(name, case) in cases {
            self.case = name;
            case(self);
        }
    }

    /// The outcomes so far.
    pub fn summary(&self) -> Summary {
        self.summary
    }

    /// Adds another CPU's outcomes to this one's.
    pub fn absorb(&mut self, other: Summary) {
        self.summary.passed += other.passed;
        self.summary.failed += other.failed;
        self.summary.skipped += other.skipped;
    }

    /// Reports a check, which passed if `ok`.
    pub fn check(&mut self, what: impl Display, ok: bool) {
        let outcome = if ok {
            self.summary.passed += 1;
            "PASS"
        } else {
            self.summary.failed += 1;
            "FAIL"
        };
        self.report(outcome, what);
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
        self.summary.skipped += 1;
        self.report("SKIP", format_args!("{what} ({why})"));
    }

    fn report(&self, outcome: &str, what: impl Display) {
        let case = self.case;
        if self.bsp {
            println!("{outcome}: {case}: {what}");
        } else {
            println!("{outcome}: cpu {}: {case}: {what}", self.cpu);
        }
    }
}
