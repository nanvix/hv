// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-bm.service's program (docs/bare-metal.md, "Unattended runs"): on each boot of an unattended
//! run, it takes the run up from the stick's HVRESULTS volume, runs this boot's part of it, and then
//! reboots into the next boot, or powers the machine off at the run's end.

use std::fs::{self, File};
use std::io::ErrorKind;
use std::path::Path;
use std::process::{Command, ExitCode, Stdio};
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use anyhow::{Context, Result, ensure};
use hv_bm::evidence;
use hv_bm::ladder::{Action, Boot, Cause, Ladder, Lost, REBOOT, Tested};
use hv_bm::linux::{self, Params};
use hv_bm::plan::{Expect, POWEROFF, Plan, Stage};
use hv_bm::records::{self, BootOutcome, BootRecord, TestRecord, TestResult, WrittenBy, boot_dir};
use hv_bm::state::{Outcome, State, Status};
use hv_bm::{FORMAT, time};
use hv_bm_format::prevlog::Prevlog;

/// HVRESULTS, where hv-stick.service mounts it.
const RESULTS: &str = "/run/hv-stick/results";
/// hv's directory on the stick's ESP, which the root mounts at /boot/efi.
const EFI_HV: &str = "/boot/efi/EFI/hv";
/// The tests that steps name, a program each.
const TESTS: &str = "/usr/libexec/hv/bm";
/// The platform watchdog's flags about the last reset. Its WDIOF_CARDRESET says that the watchdog
/// caused it, where the driver can tell: iTCO_wdt can't.
const BOOTSTATUS: &str = "/sys/class/watchdog/watchdog0/bootstatus";
const WDIOF_CARDRESET: u32 = 0x20;

/// What the machine does once the runner is done.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Next {
    Reboot,
    PowerOff,
}

fn main() -> ExitCode {
    let next = run().unwrap_or_else(|error| {
        eprintln!("hv-bm: {error:#}");
        // No one waits at the machine: whatever went wrong, the run stops here.
        Next::PowerOff
    });
    let verb = match next {
        Next::Reboot => "reboot",
        Next::PowerOff => "poweroff",
    };
    if systemctl(&[verb]) {
        return ExitCode::SUCCESS;
    }
    // A machine that can't stop in order stops at once, rather than idle with the watchdog fed.
    let _ = Command::new("sync").status();
    if systemctl(&["--force", "--force", verb]) {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn systemctl(args: &[&str]) -> bool {
    let status = Command::new("systemctl").args(args).status();
    status.is_ok_and(|status| status.success())
}

/// Runs this boot's part of the run, and says what the machine does next.
fn run() -> Result<Next> {
    let params = Params::parse(&fs::read_to_string("/proc/cmdline")?)?;
    let mounts = fs::read_to_string("/proc/self/mountinfo")?;
    ensure!(
        linux::mounted(&mounts, RESULTS),
        "HVRESULTS isn't mounted at {RESULTS}"
    );
    let (results, efi_hv) = (Path::new(RESULTS), Path::new(EFI_HV));
    let start = now();
    let mut seq = records::this_boot(results, params.seq)?;
    let plan_path = results.join("plan.toml");
    if !plan_path.exists() {
        let default =
            fs::read(efi_hv.join("plan.toml")).context("the stick has no default plan")?;
        records::write(&plan_path, &default)?;
    }
    let plan = fs::read(&plan_path)
        .map_err(anyhow::Error::from)
        .and_then(|bytes| Plan::parse(&String::from_utf8(bytes)?))
        .context("plan.toml")?;
    let state = match fs::read_to_string(results.join("state.json")) {
        Err(error) if error.kind() == ErrorKind::NotFound => None,
        text => Some(State::parse(&text?).context("state.json")?),
    };
    if (state.as_ref()).is_none_or(|state| state.run != plan.run) {
        let previous = state.as_ref().map_or("unnamed", |state| state.run.as_str());
        records::start_run(results, previous, seq)?;
        seq = 0;
    }
    let dir = boot_dir(results, seq);
    let before = state.clone();
    let fresh = (before.as_ref()).is_some_and(|state| launched_fresh(&plan, state, &params, seq));
    let mut lost = None;
    let boot = Boot {
        stage: params.stage,
        variant: params.variant.as_deref(),
        seq,
        now: now(),
    };
    let (mut ladder, mut action) = Ladder::start(&plan, state, boot, || {
        let found = find_lost(results, &plan, before.as_ref(), seq);
        let lost = lost.insert(found);
        Lost {
            seq: lost.seq,
            cause: lost.cause.take().expect("taken once"),
        }
    });
    // A launch that hvloader couldn't boot, so that it booted the default in the same boot, is this
    // boot's own failure, which its record keeps.
    let mut failure = None;
    if let (Some(lost), Some(before)) = (lost, &before) {
        if lost.seq == seq {
            failure = lost.reason.map(|reason| (BootOutcome::Failed, reason));
        } else {
            record_lost(results, &plan, before, lost)?;
        }
    }
    if ladder.rebooted {
        write_test(&dir, REBOOT, TestResult::Passed, None, None, None)?;
    }
    let mut record = BootRecord::new(
        &plan.run,
        seq,
        params.stage,
        params.variant.as_deref(),
        efi_hv,
    );
    (record.start, record.fresh) = (Some(time::format(start)), fresh);
    if let Some((step, attempt)) = ladder.hosted {
        (record.step, record.attempt) = (Some(plan.steps[step].name.clone()), attempt);
    }
    if let Some((outcome, reason)) = failure {
        (record.outcome, record.reason) = (outcome, Some(reason));
    }
    let mut msr = params.stage == Stage::Native;
    let next = loop {
        records::write(
            &results.join("state.json"),
            ladder.state.to_json().as_bytes(),
        )?;
        // With the new run's state written, its start's archive is finished.
        records::finish_runs(results)?;
        match action {
            Action::Run { test, deadline } => {
                let step = &plan.steps[ladder.state.step];
                // The probe reads the CPUs' MSRs in a native boot.
                if std::mem::take(&mut msr) {
                    let _ = Command::new("modprobe").arg("msr").status();
                }
                let mut env = vec![
                    ("HV_BM_RUN", plan.run.clone()),
                    ("HV_BM_STEP", step.name.clone()),
                    ("HV_BM_SEQ", format!("{seq:04}")),
                    ("HV_BM_STAGE", stage_name(params.stage).to_owned()),
                    ("HV_BM_RESULTS", RESULTS.to_owned()),
                ];
                env.extend(
                    params
                        .variant
                        .clone()
                        .map(|variant| ("HV_BM_VARIANT", variant)),
                );
                let tested = run_test(&dir, &test, deadline, &env)?;
                let failure = match &tested {
                    Tested::Passed => None,
                    Tested::Failed(reason) => Some((BootOutcome::Failed, reason.clone())),
                    Tested::Timeout => Some((BootOutcome::Timeout, timed_out(&test))),
                };
                if let Some((outcome, reason)) = failure.filter(|_| record.reason.is_none()) {
                    (record.outcome, record.reason) = (outcome, Some(reason));
                }
                action = ladder.tested(tested, now());
            }
            Action::Reboot {
                stage,
                variant,
                fresh,
            } => {
                let oneshot = linux::oneshot(stage, variant.as_deref(), fresh);
                records::write(&efi_hv.join("oneshot"), oneshot.as_bytes())?;
                break Next::Reboot;
            }
            Action::End(_) => break Next::PowerOff,
        }
    };
    // The ladder may end this boot's attempt without a test, as when it came up past the step's
    // time, or up when the step expects hv to refuse.
    let ended = (ladder.state.results.iter())
        .find(|result| result.boots.contains(&seq) && result.result != Outcome::Passed);
    if let Some(result) = ended.filter(|_| record.reason.is_none()) {
        record.outcome = match result.result {
            Outcome::Timeout => BootOutcome::Timeout,
            _ => BootOutcome::Failed,
        };
        record.reason.clone_from(&result.reason);
    }
    // The run's last test, which the machine's power-off does.
    if ladder.powered_off {
        write_test(&dir, POWEROFF, TestResult::Passed, None, None, None)?;
    }
    record.end = Some(time::format(now()));
    records::write_json(&dir.join("boot.json"), &record)?;
    Ok(next)
}

/// What this boot found about the current step's boot that ended without its runner.
struct LostBoot {
    seq: u32,
    /// Whether its one-shot had `fresh`.
    fresh: bool,
    cause: Option<Cause>,
    outcome: BootOutcome,
    reason: Option<String>,
}

/// Finds the current step's boot that ended without its runner, before this boot, `seq`, and why
/// it ended. The state that it left says which boot that was: the one that its last launch made,
/// or the one that last came up, whatever directories later boots left without a record.
fn find_lost(results: &Path, plan: &Plan, before: Option<&State>, seq: u32) -> LostBoot {
    let before = before.expect("only a run in progress has lost boots");
    let step = &plan.steps[before.step];
    // The launched boot is this one, which came up natively, not as launched: hvloader couldn't
    // boot the launch's stage (hvloader.log says why), and booted the default instead.
    if before.status == Status::Launched && before.boots == seq {
        let what = step.variant.as_deref().unwrap_or("native Linux");
        return LostBoot {
            seq,
            fresh: false,
            cause: Some(Cause::Unknown),
            outcome: BootOutcome::Failed,
            reason: Some(format!(
                "hvloader couldn't boot {what} and booted the default instead (hvloader.log)"
            )),
        };
    }
    let lost = match before.status {
        Status::Launched => before.boots,
        _ => before.boots.saturating_sub(1),
    };
    let fresh = step.expect == Expect::PanicThenReplay && before.step_boots.is_empty();
    let prevlog = |seq| fs::read(boot_dir(results, seq).join("prevlog.bin")).ok();
    // After `fresh`, the region that the lost boot found doesn't matter (evidence::cause).
    // The boot right after the lost one found its log, which a later boot of hv may have replaced.
    let (this, then) = (prevlog(lost + 1), if fresh { None } else { prevlog(lost) });
    let (this, then) = (this.as_deref(), then.as_deref());
    let (this, then) = (this.and_then(Prevlog::parse), then.and_then(Prevlog::parse));
    // The live flags tell of the reset before this boot, which is the lost boot's only on the boot
    // right after it. A later one goes without, until bootinfo.bin's section 11 keeps them.
    let flags = (seq == lost + 1)
        .then(|| fs::read_to_string(BOOTSTATUS).ok())
        .flatten();
    let flags = flags.and_then(|flags| flags.trim().parse::<u32>().ok());
    let watchdog = flags.is_some_and(|flags| flags & WDIOF_CARDRESET != 0);
    let cause = evidence::cause(this.as_ref(), then.as_ref(), watchdog);
    let (outcome, reason) = match &cause {
        Cause::Refused(line) | Cause::Stopped(line) => (BootOutcome::HvStopped, Some(line.clone())),
        Cause::Hung => (BootOutcome::Hung, None),
        Cause::Unknown => (BootOutcome::Unknown, None),
    };
    LostBoot {
        seq: lost,
        fresh,
        cause: Some(cause),
        outcome,
        reason,
    }
}

/// Writes the record of the lost boot, `boot.json` in its directory, for it: `before` is the state
/// that it started with.
fn record_lost(results: &Path, plan: &Plan, before: &State, lost: LostBoot) -> Result<()> {
    let dir = boot_dir(results, lost.seq);
    // Without hvloader, a boot that never reached the runner has no directory.
    if !dir.is_dir() || dir.join("boot.json").exists() {
        return Ok(());
    }
    let step = &plan.steps[before.step];
    let mut record = BootRecord::new(
        &plan.run,
        lost.seq,
        step.stage,
        step.variant.as_deref(),
        Path::new(EFI_HV),
    );
    (record.step, record.attempt, record.fresh) =
        (Some(step.name.clone()), before.attempt, lost.fresh);
    (record.outcome, record.reason) = (lost.outcome, lost.reason);
    record.written_by = WrittenBy::NextBoot;
    records::write_json(&dir.join("boot.json"), &record)?;
    Ok(())
}

/// Whether this boot, `seq`, is the first of an attempt of a `panic-then-replay` step, whose
/// one-shot had `fresh`, as `state` says: the boot that its launch made, and no later one.
fn launched_fresh(plan: &Plan, state: &State, params: &Params, seq: u32) -> bool {
    let Some(step) = plan.steps.get(state.step) else {
        return false;
    };
    state.run == plan.run
        && state.boots == seq
        && state.end.is_none()
        && state.status == Status::Launched
        && step.expect == Expect::PanicThenReplay
        && state.step_boots.is_empty()
        && (step.stage, step.variant.as_deref()) == (params.stage, params.variant.as_deref())
}

/// Runs the test `test` (docs/bare-metal.md, "Tests") until `deadline`, with its output in
/// `tests/<test>.log` and its result in `tests/<test>.json`.
fn run_test(dir: &Path, test: &str, deadline: u64, env: &[(&str, String)]) -> Result<Tested> {
    let tests = dir.join("tests");
    fs::create_dir_all(&tests)?;
    let log_path = tests.join(format!("{test}.log"));
    let log = File::create(&log_path)?;
    let start = now();
    // The deadline may pass while the runner writes the state or loads a module.
    if start >= deadline {
        let reason = Some(timed_out(test));
        write_test(
            dir,
            test,
            TestResult::Timeout,
            Some(start),
            Some(start),
            reason,
        )?;
        return Ok(Tested::Timeout);
    }
    // At the deadline, coreutils' timeout asks the test's process group, which it leads, to stop,
    // and kills it 10 s later.
    let seconds = deadline - start;
    let status = Command::new("timeout")
        .args(["--kill-after=10s", &format!("{seconds}s")])
        .arg(Path::new(TESTS).join(test))
        .arg("--out")
        .arg(dir.join(test))
        .envs(env.iter().map(|(key, value)| (*key, value)))
        .stdin(Stdio::null())
        .stdout(log.try_clone()?)
        .stderr(log)
        .spawn()
        .and_then(|mut child| {
            let status = child.wait();
            stop_group(child.id());
            status
        });
    let end = now();
    let (result, tested) = match status {
        // A test that ends at its deadline or later ran past it, whatever its status.
        Ok(_) if end >= deadline => (TestResult::Timeout, Tested::Timeout),
        Ok(status) if status.success() => (TestResult::Passed, Tested::Passed),
        Ok(status) => {
            let reason = File::open(&log_path).and_then(|mut log| linux::reason(&mut log));
            let reason = reason.ok().flatten();
            let reason = reason.unwrap_or_else(|| format!("{test}: {status}"));
            (TestResult::Failed, Tested::Failed(reason))
        }
        Err(error) => {
            let reason = format!("{test} can't run: {error}");
            (TestResult::Failed, Tested::Failed(reason))
        }
    };
    let reason = match &tested {
        Tested::Passed => None,
        Tested::Failed(reason) => Some(reason.clone()),
        Tested::Timeout => Some(timed_out(test)),
    };
    write_test(dir, test, result, Some(start), Some(end), reason)?;
    Ok(tested)
}

fn timed_out(test: &str) -> String {
    format!("{test} ran past the step's timeout")
}

/// Stops what's left of the process group `group` once its leader, coreutils' timeout, has ended:
/// a test's helpers that outlive its own process, which timeout stops only while that process
/// runs. They get SIGTERM, then SIGKILL 10 s later, as a test does at its deadline.
fn stop_group(group: u32) {
    let signal = |signal: &str| {
        let kill = r#"kill -"$1" -- "-$2" 2>/dev/null"#;
        (Command::new("sh").args(["-c", kill, "sh", signal, &group.to_string()]))
            .status()
            .is_ok_and(|status| status.success())
    };
    if !signal("TERM") {
        return;
    }
    for _ in 0..10 {
        thread::sleep(Duration::from_secs(1));
        if !signal("0") {
            return;
        }
    }
    signal("KILL");
}

/// Writes the test's record, `tests/<test>.json`, in the boot's directory `dir`.
fn write_test(
    dir: &Path,
    test: &str,
    result: TestResult,
    start: Option<u64>,
    end: Option<u64>,
    reason: Option<String>,
) -> Result<()> {
    let tests = dir.join("tests");
    fs::create_dir_all(&tests)?;
    let record = TestRecord {
        format: FORMAT,
        test: test.to_owned(),
        result,
        start: start.map(time::format),
        end: end.map(time::format),
        reason,
    };
    records::write_json(&tests.join(format!("{test}.json")), &record)?;
    Ok(())
}

fn stage_name(stage: Stage) -> &'static str {
    match stage {
        Stage::Native => "native",
        Stage::Hv => "hv",
    }
}

/// Now, in seconds since the Unix epoch.
fn now() -> u64 {
    let since = SystemTime::now().duration_since(UNIX_EPOCH);
    since.map_or(0, |since| since.as_secs())
}
