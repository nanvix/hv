// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A run's bundle, as the runner and hvloader write it (docs/bare-metal.md, "Formats"). A report
//! is for runs that went wrong, so this reads leniently: only the plan must parse, and any other
//! file that's missing or doesn't parse becomes a problem that the report lists. Every text that
//! a report may quote is scrubbed as it's read.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{ErrorKind, Read, Seek, SeekFrom};
use std::path::Path;

use anyhow::{Context, Result, ensure};
use hv_bm_format::bootinfo::Record;
use hv_bm_format::prevlog::{self, Prevlog};
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use super::machine;
use super::predict::Predictions;
use super::replay;
use super::scrub;
use super::stops;

/// The version of the formats that this reads.
const FORMAT: u64 = 1;

/// `plan.toml`.
#[derive(Deserialize)]
pub struct Plan {
    pub format: u64,
    pub run: String,
    pub budget_minutes: u64,
    pub max_boots: u64,
    #[serde(rename = "step", default)]
    pub steps: Vec<Step>,
}

#[derive(Deserialize, Serialize)]
pub struct Step {
    pub name: String,
    pub stage: String,
    pub variant: Option<String>,
    #[serde(default = "up")]
    pub expect: String,
}

fn up() -> String {
    "up".into()
}

/// `state.json`.
#[derive(Deserialize)]
pub struct State {
    pub run: String,
    pub step: usize,
    #[serde(default)]
    pub step_boots: Vec<u32>,
    pub status: String,
    #[serde(default)]
    pub results: Vec<StepResult>,
    pub end: Option<String>,
}

#[derive(Deserialize)]
pub struct StepResult {
    pub step: String,
    pub result: String,
    #[serde(default)]
    pub boots: Vec<u32>,
    pub reason: Option<String>,
}

/// A boot's directory, `boot/<seq>/`: its `boot.json`, if that reads, and its tests' results.
#[derive(Serialize)]
pub struct Boot {
    pub seq: u32,
    #[serde(flatten)]
    pub summary: Option<Summary>,
    pub tests: Vec<TestResult>,
    /// The boot's copy of hv's persistent log region, if hvloader made one.
    pub prevlog: Option<LogCopy>,
    /// What the runner followed of hv's log while the root ran, `hv.log`, scrubbed.
    #[serde(skip)]
    pub followed: Option<String>,
    /// The last lines of the OS's journal of this boot, `journal.txt`, scrubbed.
    #[serde(skip)]
    pub journal: Option<String>,
    /// Whether the probe ran in this boot, as its `probe/` directory shows.
    pub probe: bool,
    /// Whether this boot found a state that didn't parse, which the runner keeps as its
    /// `state.json.bad`.
    pub bad_state: bool,
    /// The predictions of the probe that ran in this boot, `probe/predict.json`, if they read.
    #[serde(skip)]
    pub predictions: Option<Predictions>,
    /// The probe's records that the machine's record and the stops' facts read, by their paths
    /// under `probe/`: none where another probe ran in the boot right after, since the machine's
    /// record is the last probe's, and a failure's facts the last probe's before it.
    #[serde(skip)]
    pub records: BTreeMap<String, Value>,
    /// hvloader's record of this boot, `bootinfo.bin`, if it's one that reads, for the replay.
    #[serde(skip)]
    pub bootinfo: Option<Vec<u8>>,
}

/// A boot's `prevlog.bin`: the persistent log region as hvloader found it, which holds the log of
/// the last boot of hv before it that took the region over.
#[derive(Serialize)]
pub struct LogCopy {
    /// The region's count of the boots of hv that took it over, the one that wrote this log last.
    pub boot: u64,
    /// The bytes that that boot ever wrote to the log, of which the ring holds the last.
    pub written: u64,
    /// The ring's text, decoded by hv's rule and scrubbed, which the report writes as
    /// `prevlog.txt`.
    #[serde(skip)]
    pub text: String,
}

/// `boot.json`.
#[derive(Deserialize, Serialize)]
pub struct Summary {
    /// The run and boot that the record says it's from, which the report checks against the
    /// plan's and the directory's, and doesn't repeat.
    #[serde(skip_serializing)]
    pub run: String,
    #[serde(skip_serializing)]
    pub seq: u32,
    pub step: Option<String>,
    pub stage: String,
    pub variant: Option<String>,
    pub hv: Option<Build>,
    pub start: Option<String>,
    pub end: Option<String>,
    pub outcome: String,
    pub reason: Option<String>,
    /// Whether the boot's one-shot had `fresh`, so that hv started the persistent log region over.
    #[serde(default)]
    pub fresh: bool,
    pub written_by: String,
}

/// A variant's `build.json`, as `boot.json` repeats it.
#[derive(Deserialize, Serialize)]
pub struct Build {
    pub commit: String,
    pub dirty: bool,
    pub profile: Option<String>,
    #[serde(default)]
    pub features: Vec<String>,
}

/// `tests/<test>.json`.
#[derive(Deserialize, Serialize)]
pub struct TestResult {
    pub test: String,
    /// The runner's result, or [`NO_RESULT`] for a test that left only its output.
    pub result: String,
    pub reason: Option<String>,
    /// The last lines of the test's output, `tests/<test>.log`, scrubbed.
    #[serde(skip)]
    pub output: Option<String>,
}

/// The result of a test whose output is there but whose result isn't, or doesn't read, as when a
/// reset stopped the test.
pub const NO_RESULT: &str = "no result";

pub struct Bundle {
    /// The plan, or none for a run that ended because it didn't parse (`bad-plan`).
    pub plan: Option<Plan>,
    /// Why the runner refused the plan, then: why it doesn't parse, or else the reason that the
    /// runner recorded.
    pub plan_error: Option<String>,
    /// The run's name: the plan's, or else the state's.
    pub run: String,
    pub state: Option<State>,
    /// The boots, by sequence number.
    pub boots: Vec<Boot>,
    /// What couldn't be read, each naming its file within the bundle.
    pub problems: Vec<String>,
}

impl Bundle {
    /// Reads the unpacked bundle in `dir`. It needs a plan of the formats' version, unless the run
    /// ended because its plan didn't parse (`bad-plan`): the runner keeps that plan as evidence, and
    /// the report then names the run as the state does.
    pub fn load(dir: &Path) -> Result<Self> {
        // Read as the runner reads it, with hv-bm's own parser, so that the report refuses the
        // plans that the runner refuses; a plan that can't be read at all stays fatal.
        let bytes = head(dir, "plan.toml", MAX_SMALL)
            .context("reading plan.toml")?
            .with_context(|| format!("{} holds no plan.toml", dir.display()))?;
        ensure!(
            !over(&bytes, MAX_SMALL),
            "plan.toml: more than {MAX_SMALL} bytes"
        );
        let parsed = String::from_utf8(bytes)
            .context("plan.toml")
            .and_then(|text| {
                hv_bm::plan::Plan::parse(&text).context("plan.toml")?;
                plan(&text)
            });
        let mut problems = Vec::new();
        let mut state: Option<State> = json(dir, "state.json", &mut problems);
        let ended = |s: &&State| s.end.as_deref() == Some("bad-plan") && name(&s.run);
        // A run that ended on its plan keeps it as evidence, whatever the report makes of it.
        let (plan, mut plan_error, run) = match (parsed, state.as_ref().filter(ended)) {
            (parsed, Some(state)) => {
                let why = parsed.err().map(|error| {
                    let why: Vec<_> = format!("{error:#}").lines().map(scrub::line).collect();
                    why.join("\n") + "\n"
                });
                (None, why, state.run.clone())
            }
            (Ok(plan), None) => {
                let run = plan.run.clone();
                (Some(plan), None, run)
            }
            (Err(error), None) => return Err(error),
        };
        if let Some(state) = &mut state {
            for result in &mut state.results {
                scrub(&mut result.reason);
            }
            if state.run != run {
                let why = format!("state.json: its run is {}, not {run}", state.run);
                problems.push(why);
            }
        }
        let mut boots: Vec<Boot> = Vec::new();
        let mut last_probe = None;
        for (name, is_dir) in entries(dir, "boot", &mut problems) {
            match seq(&name) {
                Some(seq) if is_dir => {
                    let boot = boot(dir, seq, &name, &run, &mut problems);
                    // The machine's record is the last probe's, and a failure's facts the last
                    // probe's before it, so a probe's records go where another probe follows it
                    // at once: no boot reads them.
                    if boot.probe
                        && let Some(earlier) = last_probe.replace(boots.len())
                        && earlier + 1 == boots.len()
                    {
                        boots[earlier].records.clear();
                    }
                    boots.push(boot);
                }
                _ => problems.push(format!("boot/{name}: not a boot's directory")),
            }
        }
        if boots.is_empty() {
            problems.push("boot/: no boot's directory".into());
        }
        // A plan that parses here, though the run ended on it, as under another runner's parser,
        // has the reason that the runner recorded in the boot that it stopped.
        if plan.is_none() && plan_error.is_none() {
            let recorded = (boots.iter().rev())
                .filter_map(|boot| boot.summary.as_ref()?.reason.as_deref())
                .find(|reason| reason.starts_with("plan.toml: "));
            let why = recorded.unwrap_or("the runner refused it, though it parses here");
            plan_error = Some(format!("{why}\n"));
        }
        let problems = problems.iter().map(|p| scrub::line(p)).collect();
        Ok(Self {
            plan,
            plan_error,
            run,
            state,
            boots,
            problems,
        })
    }
}

/// `plan.toml`'s `text`, if it parses, in the formats' version, with a run's name that keeps the
/// formats' rule for names, since it names the report's directory.
fn plan(text: &str) -> Result<Plan> {
    let plan: Plan = toml::from_str(text).context("plan.toml")?;
    ensure!(
        plan.format == FORMAT,
        "plan.toml has format {}, not {FORMAT}",
        plan.format
    );
    ensure!(
        name(&plan.run),
        "plan.toml: the run's name breaks the formats' rule for names"
    );
    Ok(plan)
}

/// The sequence number that a boot's directory name gives, if `name` is one: four decimal digits.
pub fn seq(name: &str) -> Option<u32> {
    let digits = name.len() == 4 && name.bytes().all(|b| b.is_ascii_digit());
    digits.then(|| name.parse().ok()).flatten()
}

/// The boot whose directory is `boot/<name>/` in `dir`, in the run named `run`.
fn boot(dir: &Path, seq: u32, name: &str, run: &str, problems: &mut Vec<String>) -> Boot {
    let path = format!("boot/{name}/boot.json");
    let mut summary: Option<Summary> = json(dir, &path, problems);
    if let Some(summary) = &mut summary {
        scrub(&mut summary.reason);
        // A record from another run or boot stays, as `state.json` does, but the report says so.
        if summary.run != run {
            problems.push(format!("{path}: its run is {}, not {run}", summary.run));
        }
        if summary.seq != seq {
            problems.push(format!("{path}: its seq is {}, not {seq}", summary.seq));
        }
    }
    let files = entries(dir, &format!("boot/{name}/tests"), problems);
    // Each test that left a result or output: a reset may stop a test before its result.
    let stems: BTreeSet<_> = (files.iter())
        .filter_map(|(file, _)| file.strip_suffix(".json").or(file.strip_suffix(".log")))
        .collect();
    let mut tests = Vec::new();
    for stem in stems {
        let path = format!("boot/{name}/tests/{stem}.json");
        let result = (files
            .iter()
            .any(|(file, _)| *file == format!("{stem}.json")))
        .then(|| json::<TestResult>(dir, &path, problems))
        .flatten();
        let output = text(
            dir,
            &format!("boot/{name}/tests/{stem}.log"),
            true,
            problems,
        );
        let mut test = match result {
            Some(test) => test,
            None if output.is_some() => TestResult {
                test: stem.to_owned(),
                result: NO_RESULT.to_owned(),
                reason: None,
                output: None,
            },
            None => continue,
        };
        scrub(&mut test.reason);
        test.output = output;
        tests.push(test);
    }
    let prevlog = log_copy(dir, &format!("boot/{name}/prevlog.bin"), problems);
    // The runner writes hv.log as hv's log comes, so a reset may cut it short anywhere.
    let followed = text(dir, &format!("boot/{name}/hv.log"), false, problems);
    let journal = text(dir, &format!("boot/{name}/journal.txt"), true, problems);
    let probe = dir.join(format!("boot/{name}/probe")).is_dir();
    let bad_state = dir.join(format!("boot/{name}/state.json.bad")).is_file();
    let path = format!("boot/{name}/probe/predict.json");
    let mut predictions: Option<Predictions> = probe.then(|| json(dir, &path, problems)).flatten();
    for check in predictions.iter_mut().flat_map(|p| &mut p.checks) {
        scrub(&mut check.message);
        scrub(&mut check.detail);
    }
    let mut records = BTreeMap::new();
    let paths = machine::RECORDS.iter().chain(&stops::RECORDS);
    for path in paths.filter(|_| probe) {
        if let Some(record) = record(dir, &format!("boot/{name}/probe/{path}"), problems) {
            records.insert((*path).to_owned(), record);
        }
    }
    let bootinfo = bootinfo(dir, &format!("boot/{name}/bootinfo.bin"), problems);
    Boot {
        seq,
        summary,
        tests,
        prevlog,
        followed,
        journal,
        probe,
        bad_state,
        predictions,
        records,
        bootinfo,
    }
}

/// The JSON record at `path` in `dir`, if there's one, as the probe writes them: with the formats'
/// version. One that doesn't parse, holds more than `MAX_SMALL`, or has another format is a problem.
fn record(dir: &Path, path: &str, problems: &mut Vec<String>) -> Option<Value> {
    let read = || -> Result<Option<Value>> {
        let Some(bytes) = head(dir, path, MAX_SMALL)? else {
            return Ok(None);
        };
        ensure!(!over(&bytes, MAX_SMALL), "more than {MAX_SMALL} bytes");
        Ok(Some(versioned(&bytes)?))
    };
    (read().map_err(|error| problems.push(format!("{path}: {error:#}"))))
        .ok()
        .flatten()
}

/// The most that a boot's record may hold: some 10 KiB under QEMU, and far less than this on any
/// machine.
const MAX_RECORD: u64 = 1 << 20;

/// The most that the report reads of a plan or of a JSON record: far more than any holds.
const MAX_SMALL: u64 = 4 << 20;

/// The most that the report reads of a log, its last bytes: far more than a boot logs.
const MAX_LOG: u64 = 16 << 20;

/// The file at `path` in `dir`, at most `max` bytes of it and one more, so that the caller can tell
/// one that holds more ([`over`]), or `None` if there's no such file.
fn head(dir: &Path, path: &str, max: u64) -> std::io::Result<Option<Vec<u8>>> {
    let file = match fs::File::open(dir.join(path)) {
        Ok(file) => file,
        Err(error) if error.kind() == ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(error),
    };
    let mut bytes = Vec::new();
    file.take(max.saturating_add(1)).read_to_end(&mut bytes)?;
    Ok(Some(bytes))
}

/// Whether `bytes`, which [`head`] read, hold more than `max` bytes.
fn over(bytes: &[u8], max: u64) -> bool {
    u64::try_from(bytes.len()).map_or(true, |len| len > max)
}

/// The last `max` bytes of the file at `path` in `dir`, or all of it, after the one byte before them
/// if there's one, which tells whether they start a line; and how many bytes before them it skipped.
/// `None` if there's no such file.
fn last(dir: &Path, path: &str, max: u64) -> std::io::Result<Option<(Vec<u8>, u64)>> {
    let mut file = match fs::File::open(dir.join(path)) {
        Ok(file) => file,
        Err(error) if error.kind() == ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(error),
    };
    let skip = file.metadata()?.len().saturating_sub(max);
    file.seek(SeekFrom::Start(skip.saturating_sub(1)))?;
    let mut bytes = Vec::new();
    file.take(max.saturating_add(1)).read_to_end(&mut bytes)?;
    Ok(Some((bytes, skip)))
}

/// hvloader's record at `path` in `dir`, `bootinfo.bin`, if there's one that reads. One that
/// doesn't, or that holds more than `MAX_RECORD`, is a problem.
fn bootinfo(dir: &Path, path: &str, problems: &mut Vec<String>) -> Option<Vec<u8>> {
    let why = match head(dir, path, MAX_RECORD) {
        Ok(None) => return None,
        Err(error) => error.to_string(),
        Ok(Some(bytes)) if over(&bytes, MAX_RECORD) => format!("more than {MAX_RECORD} bytes"),
        Ok(Some(bytes)) => {
            // A record whose memory reaches too far would have the replay size its frame table
            // beyond the host's means.
            let fits = Record::parse(&bytes).map(|record| replay::within_means(&record));
            match fits {
                Ok(true) => return Some(bytes),
                Ok(false) => format!(
                    "its memory map reaches past {} TiB, more than the report replays",
                    replay::MAX_MEMORY_END >> 40
                ),
                Err(error) => format!("not a record that reads: {error:?}"),
            }
        }
    };
    problems.push(format!("{path}: {why}"));
    None
}

/// How many of a log's last lines the report keeps, for a failure: of hv's log, of the journal,
/// and of each test's output.
pub const TAIL: usize = 30;

/// The text file at `path` in `dir`, if there's one: every line, or with `tail` only the last
/// `TAIL`, each scrubbed, of its last `MAX_LOG` bytes. A file that a reset cut short, or that isn't
/// UTF-8, reads as far as it goes; one that holds more starts at its first whole line there, and,
/// as its first lines may hold facts, is a problem unless only its tail counts, with [`SKIPPED`]'s
/// mark atop it, which the log's reading takes as records that it may lack.
fn text(dir: &Path, path: &str, tail: bool, problems: &mut Vec<String>) -> Option<String> {
    let (bytes, skip) = match last(dir, path, MAX_LOG) {
        Ok(Some(read)) => read,
        Ok(None) => return None,
        Err(error) => {
            problems.push(format!("{path}: {error}"));
            return None;
        }
    };
    let marked = skip > 0 && !tail;
    if marked {
        let why = format!("more than {MAX_LOG} bytes, of which the report reads the last");
        problems.push(format!("{path}: {why}"));
    }
    let read = String::from_utf8_lossy(&bytes);
    // The byte before the kept ones, which `last` reads too, tells whether they start a line.
    let text: &str = if skip > 0 {
        read.split_once('\n').map_or("", |(_, rest)| rest)
    } else {
        &read
    };
    let start = if tail {
        // After the line break before the last `TAIL` lines, if there are that many, blank ones
        // included.
        let breaks = text.strip_suffix('\n').unwrap_or(text).rmatch_indices('\n');
        breaks.map(|(at, _)| at + 1).nth(TAIL - 1).unwrap_or(0)
    } else {
        0
    };
    let kept = lines(&text[start..], scrub::line);
    Some(if marked {
        format!("{SKIPPED}this log's last {MAX_LOG} bytes]\n{kept}")
    } else {
        kept
    })
}

/// The start of the line that the report puts atop a log of which it reads only the last bytes.
pub const SKIPPED: &str = "[report: the report reads only ";

/// The start of the line that the report puts atop a copy whose ring wrapped.
pub const OVERWROTE: &str = "[report: hv overwrote ";

/// The copy of the persistent log region at `path` in `dir`, if hvloader made one. hvloader makes
/// one only of a region whose header checks out, so a copy that isn't one is a problem.
fn log_copy(dir: &Path, path: &str, problems: &mut Vec<String>) -> Option<LogCopy> {
    // One that holds more than a region fails the size's check below.
    let bytes = match head(dir, path, prevlog::SIZE as u64) {
        Ok(Some(bytes)) => bytes,
        Ok(None) => return None,
        Err(error) => {
            problems.push(format!("{path}: {error}"));
            return None;
        }
    };
    let Some(log) = (bytes.len() == prevlog::SIZE)
        .then(|| Prevlog::parse(&bytes))
        .flatten()
    else {
        let size = prevlog::SIZE;
        problems.push(format!(
            "{path}: not a {size}-byte copy of a persistent log region whose header checks out"
        ));
        return None;
    };
    let (older, newer) = log.text();
    let mut bytes = older.iter().chain(newer).copied();
    let mut text = String::new();
    // A ring that wrapped starts in the middle of a line, whose start is gone with any label in
    // it, so the report leaves that line out rather than show a value without its label. It marks
    // what hv overwrote instead, as `hvctl log` does.
    let lost = log.written.saturating_sub(prevlog::CAPACITY as u64);
    if lost > 0 {
        let _ = bytes.by_ref().find(|&byte| byte == b'\n');
        text = format!("{OVERWROTE}the first {lost} bytes of its log]\n");
    }
    // hv's rule shows a tab as `?`, which would hide a label's separator from the scrubbing, so
    // the tabs stay until each line is scrubbed.
    let decoded: String = bytes
        .map(|byte| match byte {
            b'\t' => '\t',
            byte => char::from(prevlog::printable(byte)),
        })
        .collect();
    let shown = |line: &str| scrub::line(line).replace('\t', "?");
    text += &lines(&decoded, shown);
    Some(LogCopy {
        boot: log.boot,
        written: log.written,
        text,
    })
}

/// Each line of `text` through `show`, each with a line break but a last one that has none: a
/// record that a reset or a copy cut short stays unterminated, so that no reader takes it as whole.
fn lines(text: &str, show: impl Fn(&str) -> String) -> String {
    let mut shown: String = text.lines().map(|line| show(line) + "\n").collect();
    if !text.ends_with('\n') {
        shown.pop();
    }
    shown
}

/// The names of the entries of the directory `path` in `dir`, sorted, each with whether it's a
/// directory. A directory that doesn't exist has none; one that can't be read is a problem.
fn entries(dir: &Path, path: &str, problems: &mut Vec<String>) -> Vec<(String, bool)> {
    let read = || -> std::io::Result<Vec<(String, bool)>> {
        let mut entries = Vec::new();
        for entry in fs::read_dir(dir.join(path))? {
            let entry = entry?;
            let name = entry.file_name().to_string_lossy().into_owned();
            entries.push((name, entry.file_type()?.is_dir()));
        }
        Ok(entries)
    };
    match read() {
        Ok(mut entries) => {
            entries.sort();
            entries
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Vec::new(),
        Err(error) => {
            problems.push(format!("{path}/: {error}"));
            Vec::new()
        }
    }
}

/// The JSON file at `path` in `dir`, if it parses with the formats' version; else a problem.
fn json<T: DeserializeOwned>(dir: &Path, path: &str, problems: &mut Vec<String>) -> Option<T> {
    let parse = || -> Result<T> {
        let bytes = head(dir, path, MAX_SMALL)?.context("there's no such file")?;
        ensure!(!over(&bytes, MAX_SMALL), "more than {MAX_SMALL} bytes");
        Ok(serde_json::from_value(versioned(&bytes)?)?)
    };
    parse()
        .map_err(|error| problems.push(format!("{path}: {error:#}")))
        .ok()
}

/// The JSON in `bytes`, if it has the formats' version.
fn versioned(bytes: &[u8]) -> Result<Value> {
    let value: Value = serde_json::from_slice(bytes)?;
    let format = value.get("format").and_then(Value::as_u64);
    let shown = format.map_or("missing".to_owned(), |format| format.to_string());
    ensure!(
        format == Some(FORMAT),
        "its format is {shown}, not {FORMAT}"
    );
    Ok(value)
}

/// Whether `name` keeps the formats' rule for names, which become file names: 1 to 32 lowercase
/// letters, digits, and `-`, starting with a letter or a digit, and none of Windows' reserved
/// device names, nor `com0` or `lpt0`.
fn name(name: &str) -> bool {
    const RESERVED: [&str; 4] = ["con", "prn", "aux", "nul"];
    let device = |prefix| {
        name.strip_prefix(prefix)
            .is_some_and(|n| n.len() == 1 && n.as_bytes()[0].is_ascii_digit())
    };
    let allowed = |b: u8| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-';
    (1..=32).contains(&name.len())
        && name.bytes().all(allowed)
        && !name.starts_with('-')
        && !RESERVED.contains(&name)
        && !device("com")
        && !device("lpt")
}

fn scrub(text: &mut Option<String>) {
    if let Some(text) = text {
        *text = scrub::line(text);
    }
}
