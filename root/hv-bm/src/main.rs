// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-bm.service's program (docs/bare-metal.md, "Unattended runs"): on each boot of an unattended
//! run, it takes the run up from the stick's HVRESULTS volume, runs this boot's part of it, and then
//! reboots into the next boot, or packs the run's bundle and powers the machine off at the run's end.

use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{self, ErrorKind};
use std::path::Path;
use std::process::{Child, Command, ExitCode, Stdio};
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use anyhow::{Context, Result, ensure};
use hv_bm::evidence;
use hv_bm::ladder::{Action, Boot, Cause, Ladder, Lost, REBOOT, Tested};
use hv_bm::linux::{self, Params};
use hv_bm::plan::{Expect, POWEROFF, Plan, Stage, Upload};
use hv_bm::records::{self, BootOutcome, BootRecord, TestRecord, TestResult, WrittenBy, boot_dir};
use hv_bm::state::{End, Outcome, State, Status};
use hv_bm::update::{self, Manifest, Stick, fetch};
use hv_bm::{FORMAT, time};
use hv_bm_format::prevlog::Prevlog;

/// HVRESULTS, where hv-stick.service mounts it.
const RESULTS: &str = "/run/hv-stick/results";
/// hv's directory on the stick's ESP, which the root mounts at /boot/efi.
const EFI_HV: &str = "/boot/efi/EFI/hv";
/// The ESP, where its fstab entry mounts it.
const ESP: &str = "/boot/efi";
/// The persistent journal, on the root's file system.
const JOURNAL: &str = "/var/log/journal";
/// The tests that steps name, a program each.
const TESTS: &str = "/usr/libexec/hv/bm";
/// The status with which a test asks to run again after a reboot, as things stand: sysexits.h's
/// EX_TEMPFAIL.
const AGAIN_STATUS: i32 = 75;
/// The platform watchdog's flags about the last reset, from its driver. Its WDIOF_CARDRESET says
/// that the watchdog caused it, where the driver can tell. On the stick, hvloader clears the TCO's
/// status before Linux starts, so the next boot's record keeps it instead (section 11).
const BOOTSTATUS: &str = "/sys/class/watchdog/watchdog0/bootstatus";
const WDIOF_CARDRESET: u32 = 0x20;

/// What the machine does once the runner is done.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Next {
    Reboot,
    /// A reboot at once, as things stand, for a test that asked to run again.
    Again,
    PowerOff,
}

fn main() -> ExitCode {
    let mut wakes = None;
    let next = run(&mut wakes).unwrap_or_else(|error| {
        eprintln!("hv-bm: {error:#}");
        // No one waits at the machine: whatever went wrong, the run stops here.
        Next::PowerOff
    });
    // Right before the power-off, after any upload, so that the RTC's alarm can't pass first.
    if next == Next::PowerOff
        && let Some(wakes) = wakes
    {
        wakes.arm();
    }
    let verb = match next {
        Next::Reboot | Next::Again => "reboot",
        Next::PowerOff => "poweroff",
    };
    if next == Next::Again {
        // Nothing stops first, so that the reset ends what the test left running. Only the journal,
        // which the next boot exports for this one, and the stick's volumes, with the run's records,
        // its state, and the one-shot, need to be on disk: the reboot skips systemctl's own sync of
        // every file system, which unrelated writes could make slow.
        let _ = Command::new("journalctl").arg("--sync").status();
        let _ = Command::new("sync")
            .args(["--file-system", JOURNAL, RESULTS, ESP])
            .status();
        return if systemctl(&["--force", "--force", "--no-sync", verb]) {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        };
    }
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

/// Runs this boot's part of the run, and says what the machine does next. Once the plan parses,
/// `wakes` holds its wakes, on a stick that updates itself, for any power-off that follows, even
/// one for an error.
fn run(wakes: &mut Option<Wakes>) -> Result<Next> {
    let params = Params::parse(&fs::read_to_string("/proc/cmdline")?)?;
    let mounts = fs::read_to_string("/proc/self/mountinfo")?;
    ensure!(
        linux::mounted(&mounts, RESULTS),
        "HVRESULTS isn't mounted at {RESULTS}"
    );
    let (results, efi_hv) = (Path::new(RESULTS), Path::new(EFI_HV));
    let start = now();
    let mut seq = records::this_boot(results, params.seq)?;
    // A stick with an update key finishes an interrupted update on a native boot, before it reads
    // the plan (docs/bare-metal.md, "Self-update").
    let stick = Stick {
        results,
        esp: Path::new(ESP),
    };
    let keyed = Path::new(fetch::KEY).is_file();
    let updates = params.stage == Stage::Native && keyed;
    if updates {
        update::recover(&stick)?;
    }
    let plan_path = results.join("plan.toml");
    if !plan_path.exists() {
        let default =
            fs::read(efi_hv.join("plan.toml")).context("the stick has no default plan")?;
        records::write(&plan_path, &default)?;
    }
    let plan = fs::read(&plan_path)
        .map_err(anyhow::Error::from)
        .and_then(|bytes| Plan::parse(&String::from_utf8(bytes)?));
    let state = match fs::read_to_string(results.join("state.json")) {
        Err(error) if error.kind() == ErrorKind::NotFound => None,
        text => Some((text.map_err(anyhow::Error::from)).and_then(|text| State::parse(&text))),
    };
    // A plan or a state that doesn't parse ends the run.
    let plan = match plan {
        Ok(plan) => plan,
        Err(error) => {
            // A run in progress ends; otherwise the stop starts a run of its own, as a new plan's
            // run starts, with the boots before it filed away.
            let previous = match state {
                Some(Ok(state)) if state.end.is_none() => {
                    let reason = format!("plan.toml: {error:#}");
                    let ending = Ending {
                        end: End::BadPlan,
                        reason,
                        upload: Upload::None,
                    };
                    return stop(results, seq, &params, start, Some(state), ending);
                }
                Some(Ok(state)) => state.run,
                Some(Err(_)) => {
                    keep_bad_state(results, seq)?;
                    "unnamed".to_owned()
                }
                None => "unnamed".to_owned(),
            };
            records::start_run(results, &previous, seq)?;
            let reason = format!("plan.toml: {error:#}");
            let ending = Ending {
                end: End::BadPlan,
                reason,
                upload: Upload::None,
            };
            return stop(results, 0, &params, start, None, ending);
        }
    };
    *wakes = keyed.then(|| Wakes::of(&plan));
    let state = match state.transpose() {
        Ok(state) => state,
        Err(error) => {
            keep_bad_state(results, seq)?;
            let state = Some(State::new(&plan.run, start));
            let reason = format!("state.json: {error:#}");
            let ending = Ending {
                end: End::BadState,
                reason,
                upload: plan.upload,
            };
            return stop(results, seq, &params, start, state, ending);
        }
    };
    // Once its run has ended, it takes the next from update.conf's directory, if one is new to it,
    // and starts it in this boot. A failure leaves the ended run, and goes in this boot's record.
    let mut plan = plan;
    let mut update_failure = None;
    if updates && update::looks(&plan, state.as_ref()) {
        match fs::read_to_string(results.join(fetch::CONF)) {
            // Without update.conf, the stick has nowhere to look.
            Err(error) if error.kind() == ErrorKind::NotFound => {}
            conf => {
                let key = Path::new(fetch::KEY);
                let taken = (conf.context(fetch::CONF))
                    .and_then(|conf| fetch::take(&stick, key, &conf, &plan, state.as_ref()));
                match taken {
                    Ok(Some(_)) => plan = Plan::parse(&fs::read_to_string(&plan_path)?)?,
                    Ok(None) => {}
                    Err(error) => {
                        // An error that cut the commit short leaves it to the recovery, which
                        // finishes it: then the update is in place after all.
                        let text = fs::read_to_string(&plan_path);
                        let new = (text.ok()).and_then(|text| Plan::parse(&text).ok());
                        match new.filter(|new| new.run != plan.run) {
                            Some(new) => {
                                eprintln!("hv-bm: update: {error:#}; its recovery finished it");
                                plan = new;
                            }
                            None => update_failure = Some(format!("update: {error:#}")),
                        }
                    }
                }
                *wakes = Some(Wakes::of(&plan));
            }
        }
    }
    if (state.as_ref()).is_none_or(|state| state.run != plan.run) {
        let previous = state.as_ref().map_or("unnamed", |state| state.run.as_str());
        records::start_run(results, previous, seq)?;
        seq = 0;
    }
    let dir = boot_dir(results, seq);
    // The kernel's ID for this boot, which names its journal for the next boot (`record_lost`).
    let id = fs::read_to_string("/proc/sys/kernel/random/boot_id");
    if let Err(error) = id.and_then(|id| records::write(&dir.join("boot-id"), id.trim().as_bytes()))
    {
        eprintln!("hv-bm: boot-id: {error}");
    }
    let hv_log = (params.stage == Stage::Hv).then(|| follow_hv_log(&dir));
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
    // A boot that rebooted at once, for a test that asked to run again, left its logs in the
    // journal, under the ID that it saved: this boot saves them in that boot's directory.
    let again = (before.as_ref())
        .filter(|before| before.run == plan.run && before.again > 0)
        .and_then(|before| before.step_boots.last());
    if let Some(&again) = again {
        let again = boot_dir(results, again);
        if !again.join("journal.txt").exists()
            && let Ok(id) = fs::read_to_string(again.join("boot-id"))
        {
            export(&again, id.trim());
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
    if update_failure.is_some() {
        record.reason = update_failure;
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
                // A test that runs again learns how many times in a row it asked to; its first run
                // has no such variable.
                let again = ladder.state.again;
                env.extend((again > 0).then(|| ("HV_BM_AGAIN", again.to_string())));
                let (tested, left) = run_test(&dir, &test, deadline, &env)?;
                let failure = match &tested {
                    Tested::Passed | Tested::Again => None,
                    Tested::Failed(reason) => Some((BootOutcome::Failed, reason.clone())),
                    Tested::Timeout => Some((BootOutcome::Timeout, timed_out(&test))),
                };
                if let Some((outcome, reason)) = failure.filter(|_| record.reason.is_none()) {
                    (record.outcome, record.reason) = (outcome, Some(reason));
                }
                action = ladder.tested(tested, now());
                // A test that asked to run again left its process group running for the reset. When
                // the run doesn't reboot for it after all, since the step's time or the run's boots
                // are spent, the group stops as any test's does, before anything else runs or the
                // bundle is packed.
                if let Some(group) = left
                    && !matches!(action, Action::Again { .. })
                {
                    stop_group(group);
                }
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
            Action::Again { stage, variant } => {
                let oneshot = linux::oneshot(stage, variant.as_deref(), false);
                records::write(&efi_hv.join("oneshot"), oneshot.as_bytes())?;
                break Next::Again;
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
    // A reboot for a test that asked to run again comes at once: the next boot saves this one's
    // logs, and its `prevlog.bin` holds hv's log up to the reset.
    let again = next == Next::Again;
    if !again {
        export(&dir, "0");
    }
    if let Some(mut hv_log) = hv_log.flatten() {
        // hvctl reads the log again every 250 ms at its end: it catches up with hv's last records
        // before it stops.
        if !again {
            thread::sleep(Duration::from_millis(600));
        }
        let _ = hv_log.kill();
        let _ = hv_log.wait();
    }
    if next == Next::PowerOff {
        pack(results, &plan.run)?;
        // The bundle stays on the stick either way.
        if plan.upload == Upload::Https
            && let Err(error) = upload(results, &plan.run)
        {
            eprintln!("hv-bm: upload: {error:#}");
        }
    }
    Ok(next)
}

/// The wakes that a plan asks for after the run's power-off, so that a stick that updates itself
/// looks for the next run.
struct Wakes {
    wake_on_lan: bool,
    rtc_wake_minutes: Option<u32>,
}

impl Wakes {
    fn of(plan: &Plan) -> Self {
        Self {
            wake_on_lan: plan.wake_on_lan,
            rtc_wake_minutes: plan.rtc_wake_minutes,
        }
    }

    /// Arms the wakes before the power-off: Wake-on-LAN for a magic packet on every wired NIC, and
    /// the RTC's alarm. A NIC or an RTC that can't is noted, and the power-off goes on.
    fn arm(&self) {
        let arm = |wake: &str, command: &mut Command| {
            let armed = command.status();
            if !armed.as_ref().is_ok_and(|status| status.success()) {
                eprintln!("hv-bm: {wake}: {armed:?}");
            }
        };
        if self.wake_on_lan {
            for nic in linux::wired_nics(Path::new("/sys/class/net")) {
                let mut ethtool = Command::new("ethtool");
                arm(
                    &format!("Wake-on-LAN on {nic}"),
                    ethtool.args(["-s", &nic, "wol", "g"]),
                );
            }
        }
        if let Some(minutes) = self.rtc_wake_minutes {
            let seconds = (u64::from(minutes) * 60).to_string();
            arm(
                "the RTC's wake",
                Command::new("rtcwake").args(["-m", "no", "-s", &seconds]),
            );
        }
    }
}

/// Keeps the state that doesn't parse with this boot, `seq`, as `state.json.bad`, flushed, for the
/// report, before the runner replaces it.
fn keep_bad_state(results: &Path, seq: u32) -> Result<()> {
    let bad = fs::read(results.join("state.json"))?;
    records::write(&boot_dir(results, seq).join("state.json.bad"), &bad)?;
    Ok(())
}

/// Why a run ends before its plan does, and whether its bundle goes to `upload.conf`'s directory.
struct Ending {
    end: End,
    reason: String,
    upload: Upload,
}

/// Ends the run for `ending`'s reason, since its plan or its state doesn't parse: records its end in
/// this boot's record and in `state`, the run that it ends, or else in a run of its own, `unnamed`,
/// packs that run, uploads it if the plan says so, and powers off.
fn stop(
    results: &Path,
    seq: u32,
    params: &Params,
    start: u64,
    state: Option<State>,
    ending: Ending,
) -> Result<Next> {
    let Ending {
        end,
        reason,
        upload: policy,
    } = ending;
    eprintln!("hv-bm: {reason}");
    let mut state = state.unwrap_or_else(|| State::new("unnamed", start));
    let run = state.run.clone();
    let mut record = BootRecord::new(
        &run,
        seq,
        params.stage,
        params.variant.as_deref(),
        Path::new(EFI_HV),
    );
    (record.start, record.end) = (Some(time::format(start)), Some(time::format(now())));
    (record.outcome, record.reason) = (BootOutcome::Failed, Some(reason));
    let dir = boot_dir(results, seq);
    records::write_json(&dir.join("boot.json"), &record)?;
    export(&dir, "0");
    // The runner doesn't follow hv's log yet, so it saves it as it is.
    if params.stage == Stage::Hv {
        save_hv_log(&dir);
    }
    (state.end, state.boots) = (Some(end), state.boots.max(seq + 1));
    records::write(&results.join("state.json"), state.to_json().as_bytes())?;
    records::finish_runs(results)?;
    pack(results, &run)?;
    if policy == Upload::Https
        && let Err(error) = upload(results, &run)
    {
        eprintln!("hv-bm: upload: {error:#}");
    }
    Ok(Next::PowerOff)
}

/// Saves hv's log as it is now into `hv.log` in this boot's directory `dir`, for a boot that ends
/// before the runner follows the log. It's evidence only, so the run goes on without it.
fn save_hv_log(dir: &Path) {
    let log = File::create(dir.join("hv.log"));
    let saved = log.and_then(|log| {
        (Command::new("hvctl").arg("log"))
            .stdin(Stdio::null())
            .stdout(log)
            .stderr(Stdio::null())
            .status()
    });
    if let Err(error) = saved {
        eprintln!("hv-bm: hv.log: {error}");
    }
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
    // Whether the watchdog reset the machine at the lost boot's end: the records of the boot right
    // after it and of the lost boot say, where hvloader read the TCO. Without one, the live flags
    // tell of the reset before this boot, which is the lost boot's only on the boot right after it.
    let record = |seq| fs::read(boot_dir(results, seq).join("bootinfo.bin")).ok();
    let (next, armed) = (record(lost + 1), record(lost));
    let reset = |next: &[u8]| evidence::watchdog_reset(next, armed.as_deref());
    let watchdog = match next.as_deref().and_then(reset) {
        Some(reset) => reset,
        None => {
            let flags = (seq == lost + 1)
                .then(|| fs::read_to_string(BOOTSTATUS).ok())
                .flatten();
            let flags = flags.and_then(|flags| flags.trim().parse::<u32>().ok());
            flags.is_some_and(|flags| flags & WDIOF_CARDRESET != 0)
        }
    };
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
    // A boot whose OS came up kept its journal on the root's disk, under the ID that it saved.
    if let Ok(id) = fs::read_to_string(dir.join("boot-id")) {
        export(&dir, id.trim());
    }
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
/// `tests/<test>.log` and its result in `tests/<test>.json`. A test that asks to run again leaves
/// its process group running, which this returns too, for the reset to end.
fn run_test(
    dir: &Path,
    test: &str,
    deadline: u64,
    env: &[(&str, String)],
) -> Result<(Tested, Option<u32>)> {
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
        return Ok((Tested::Timeout, None));
    }
    // At the deadline, coreutils' timeout asks the test's process group, which it leads, to stop,
    // and kills it 10 s later.
    let seconds = deadline - start;
    let mut again = None;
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
            // A test that asks to run again leaves what it started running, for the reset to end.
            let asks = now() < deadline
                && matches!(&status, Ok(status) if status.code() == Some(AGAIN_STATUS));
            if asks {
                again = Some(child.id());
            } else {
                stop_group(child.id());
            }
            status
        });
    let end = now();
    let (result, tested) = match status {
        Ok(_) if again.is_some() => (TestResult::Again, Tested::Again),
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
        Tested::Passed | Tested::Again => None,
        Tested::Failed(reason) => Some(reason.clone()),
        Tested::Timeout => Some(timed_out(test)),
    };
    write_test(dir, test, result, Some(start), Some(end), reason)?;
    Ok((tested, again))
}

fn timed_out(test: &str) -> String {
    format!("{test} ran past the step's timeout")
}

/// Follows hv's log into `hv.log` in this boot's directory `dir`, from hv's start, as it comes, so
/// that a boot that hangs keeps what hv logged until then.
fn follow_hv_log(dir: &Path) -> Option<Child> {
    let log = File::create(dir.join("hv.log"));
    let follow = log.and_then(|log| {
        Command::new("hvctl")
            .args(["log", "--follow"])
            .stdin(Stdio::null())
            .stdout(log)
            .stderr(Stdio::null())
            .spawn()
    });
    (follow.inspect_err(|error| eprintln!("hv-bm: hv.log: {error}"))).ok()
}

/// Saves the journal and the kernel's log of the boot `boot`, as `journalctl -b` names it (0 for
/// this boot, or a boot's ID), in its directory `dir`. They're evidence only, so the run goes on
/// without them.
fn export(dir: &Path, boot: &str) {
    for (file, format) in [
        ("journal.txt", &["-o", "short-iso-precise"][..]),
        ("dmesg.txt", &["-k", "-o", "short-monotonic"]),
    ] {
        // journalctl writes into the file itself, so that a long journal needn't fit in memory.
        let saved = records::write_from(&dir.join(file), |out| {
            let status = Command::new("journalctl")
                .args(["--no-pager", "-b", boot])
                .args(format)
                .stdout(out)
                .status()?;
            if status.success() {
                Ok(())
            } else {
                Err(io::Error::other(format!("journalctl: {status}")))
            }
        });
        if let Err(error) = saved {
            eprintln!("hv-bm: {file}: {error}");
        }
    }
}

/// Packs the run `run` into `bundles/<run>.tar.gz`, with `<run>.sha256` beside it in `sha256sum`'s
/// format: its plan, its state, and its boots' directories, under `<run>/`.
fn pack(results: &Path, run: &str) -> Result<()> {
    let bundles = results.join("bundles");
    fs::create_dir_all(&bundles)?;
    let bundle = format!("{run}.tar.gz");
    let tmp = bundles.join(format!("{bundle}.tmp"));
    // The manifest and its signature, if the run came from an update.
    let manifest = fs::read_to_string(results.join("manifest.toml"));
    let updated =
        manifest.is_ok_and(|text| Manifest::parse(&text).is_ok_and(|manifest| manifest.run == run));
    let members = if updated {
        &[
            "plan.toml",
            "manifest.toml",
            "manifest.toml.sig",
            "state.json",
            "boot",
        ][..]
    } else {
        &["plan.toml", "state.json", "boot"]
    };
    let status = Command::new("tar")
        .args(["--create", "--gzip", "--sort=name"])
        .arg(format!("--transform=s,^,{run}/,"))
        .arg("--file")
        .arg(&tmp)
        .arg("--directory")
        .arg(results)
        .args(
            members
                .iter()
                .filter(|member| results.join(member).exists()),
        )
        .status()
        .context("tar")?;
    ensure!(status.success(), "tar: {status}");
    File::open(&tmp)?.sync_all()?;
    fs::rename(&tmp, bundles.join(&bundle))?;
    let sum = Command::new("sha256sum")
        .arg(&bundle)
        .current_dir(&bundles)
        .output()
        .context("sha256sum")?;
    ensure!(sum.status.success(), "sha256sum: {}", sum.status);
    records::write(&bundles.join(format!("{run}.sha256")), &sum.stdout)?;
    Ok(())
}

/// Puts the run's bundle, then its checksum, in the directory whose URL `HVRESULTS\upload.conf`
/// holds (docs/bare-metal.md, "The bundle"), with [`linux::curl`], which keeps the URL's write
/// token out of every message.
fn upload(results: &Path, run: &str) -> Result<()> {
    let conf = fs::read_to_string(results.join("upload.conf")).context("upload.conf")?;
    let base = conf.lines().next().unwrap_or_default();
    for file in [format!("{run}.tar.gz"), format!("{run}.sha256")] {
        let url = linux::file_url("upload.conf", base, &file)?;
        let from = results.join("bundles").join(&file);
        let header = "x-ms-blob-type: BlockBlob";
        let args: [&OsStr; 6] = [
            "--output".as_ref(),
            "/dev/null".as_ref(),
            "--header".as_ref(),
            header.as_ref(),
            "--upload-file".as_ref(),
            from.as_ref(),
        ];
        linux::curl(&url, args).context(file)?;
    }
    Ok(())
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
