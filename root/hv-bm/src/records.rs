// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The runner's files on HVRESULTS (docs/bare-metal.md, "A boot's directory"): a directory per
//! boot, numbered from `0000` in each run, and the records that the runner writes there. Every file
//! is written as `<name>.tmp`, flushed, and then renamed, so a reset loses at most the file being
//! written.

use std::ffi::OsString;
use std::fs::{self, File};
use std::io::{self, ErrorKind, Write};
use std::path::{Path, PathBuf};

use serde::Serialize;

use crate::plan::Stage;

/// The directory of boot `seq` in the results volume `results`.
pub fn boot_dir(results: &Path, seq: u32) -> PathBuf {
    results.join("boot").join(format!("{seq:04}"))
}

/// The numbers of the boot directories in `results`, in order.
pub fn boots(results: &Path) -> io::Result<Vec<u32>> {
    let entries = match fs::read_dir(results.join("boot")) {
        Err(error) if error.kind() == ErrorKind::NotFound => return Ok(Vec::new()),
        entries => entries?,
    };
    let mut seqs = Vec::new();
    for entry in entries {
        let entry = entry?;
        let name = entry.file_name();
        let name = name.to_str().unwrap_or_default();
        // A file with a boot's name isn't a boot.
        if name.len() == 4
            && name.bytes().all(|byte| byte.is_ascii_digit())
            && entry.file_type()?.is_dir()
        {
            seqs.push(name.parse().expect("four digits"));
        }
    }
    seqs.sort_unstable();
    Ok(seqs)
}

/// The number of this boot's directory: `seq`, the one that hvloader made, or else a new one after
/// the highest.
pub fn this_boot(results: &Path, seq: Option<u32>) -> io::Result<u32> {
    let seq = match seq {
        Some(seq) => seq,
        None => boots(results)?.last().map_or(0, |last| last + 1),
    };
    // The directories' names have four digits.
    if seq > 9999 {
        return Err(io::Error::other(format!(
            "HVRESULTS has no boot directory number left: {seq} is past 9999"
        )));
    }
    fs::create_dir_all(boot_dir(results, seq))?;
    Ok(seq)
}

/// The boot of the current step that ended without its runner, before this boot, `this`: the
/// newest boot directory without a `boot.json`, which the runner writes last.
pub fn lost_boot(results: &Path, this: u32) -> io::Result<u32> {
    let boots = boots(results)?;
    let lost = (boots.iter().rev())
        .filter(|&&seq| seq < this)
        .find(|&&seq| !boot_dir(results, seq).join("boot.json").exists());
    Ok(lost.copied().unwrap_or(this.saturating_sub(1)))
}

/// Starts a new run's boot directories: moves those of the previous run, `previous`, all but this
/// boot's, `this`, to `runs/<previous>/boot/` (or `runs/<previous>-<n>/boot/` if that's taken),
/// and renames this boot's to `0000`.
pub fn start_run(results: &Path, previous: &str, this: u32) -> io::Result<()> {
    let runs = results.join("runs");
    let mut archive = runs.join(previous);
    for n in 2.. {
        if !archive.exists() {
            break;
        }
        archive = runs.join(format!("{previous}-{n}"));
    }
    let archive = archive.join("boot");
    for seq in boots(results)?.into_iter().filter(|&seq| seq != this) {
        fs::create_dir_all(&archive)?;
        fs::rename(boot_dir(results, seq), archive.join(format!("{seq:04}")))?;
    }
    if this != 0 {
        fs::rename(boot_dir(results, this), boot_dir(results, 0))?;
    }
    Ok(())
}

/// Writes `data` to `path`: to `<path>.tmp`, flushed, then renamed over `path`, with the rename
/// flushed too where the OS can.
pub fn write(path: &Path, data: &[u8]) -> io::Result<()> {
    let mut tmp = OsString::from(path);
    tmp.push(".tmp");
    let mut file = File::create(&tmp)?;
    file.write_all(data)?;
    file.sync_all()?;
    drop(file);
    fs::rename(&tmp, path)?;
    #[cfg(unix)]
    if let Some(dir) = path.parent() {
        // A bare file name's directory is the current one.
        let dir = if dir.as_os_str().is_empty() {
            Path::new(".")
        } else {
            dir
        };
        File::open(dir)?.sync_all()?;
    }
    Ok(())
}

/// Writes `record` to `path` as JSON.
pub fn write_json(path: &Path, record: &impl Serialize) -> io::Result<()> {
    let mut text = serde_json::to_string_pretty(record).map_err(io::Error::other)?;
    text.push('\n');
    write(path, text.as_bytes())
}

/// A boot's summary, its directory's `boot.json`.
#[derive(Debug, Serialize)]
pub struct BootRecord {
    pub format: u32,
    pub run: String,
    pub seq: u32,
    /// The step that the boot belonged to, if any, and its attempt.
    pub step: Option<String>,
    pub attempt: u32,
    pub stage: Stage,
    pub variant: Option<String>,
    /// The stick's image, from `\EFI\hv\image.json`.
    pub image: Option<Build>,
    /// The variant's build of hv, from its `build.json`.
    pub hv: Option<Build>,
    pub start: Option<String>,
    pub end: Option<String>,
    pub outcome: BootOutcome,
    /// The first error line.
    pub reason: Option<String>,
    /// Whether the boot's one-shot had `fresh`, which started the persistent log region over.
    pub fresh: bool,
    pub written_by: WrittenBy,
}

impl BootRecord {
    /// A record of boot `seq` of the run `run`, in `stage` and hv's `variant`, with the builds that
    /// the stick's ESP describes in `efi_hv` (`\EFI\hv\`): done, outside any step, and written by
    /// itself, until the runner says more.
    pub fn new(run: &str, seq: u32, stage: Stage, variant: Option<&str>, efi_hv: &Path) -> Self {
        // A build in a format that this runner doesn't know says nothing that it can read.
        let build = |path: PathBuf| -> Option<Build> {
            let file: Versioned = serde_json::from_str(&fs::read_to_string(path).ok()?).ok()?;
            (file.format == crate::FORMAT).then_some(file.build)
        };
        Self {
            format: crate::FORMAT,
            run: run.to_owned(),
            seq,
            step: None,
            attempt: 0,
            stage,
            variant: variant.map(str::to_owned),
            image: build(efi_hv.join("image.json")),
            hv: variant
                .and_then(|variant| build(efi_hv.join("v").join(variant).join("build.json"))),
            start: None,
            end: None,
            outcome: BootOutcome::Done,
            reason: None,
            fresh: false,
            written_by: WrittenBy::ThisBoot,
        }
    }
}

/// A build that the stick holds: its commit, whether the tree had changes beyond it, and, for hv,
/// its profile and features.
#[derive(Clone, Debug, serde::Deserialize, Serialize)]
pub struct Build {
    pub commit: String,
    pub dirty: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub profile: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub features: Option<Vec<String>>,
}

/// `image.json` or a `build.json`: a build, with its format.
#[derive(serde::Deserialize)]
struct Versioned {
    format: u32,
    #[serde(flatten)]
    build: Build,
}

/// How a boot ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum BootOutcome {
    /// It did its part.
    Done,
    /// A test failed.
    Failed,
    /// The step's timeout ran out.
    Timeout,
    /// hv refused to start, or stopped on a fatal error, before the root came up.
    HvStopped,
    /// The platform's watchdog reset the machine.
    Hung,
    Unknown,
}

/// Which boot wrote a `boot.json`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum WrittenBy {
    ThisBoot,
    /// The next boot, for a boot that never reached its runner, or ended without it.
    NextBoot,
}

/// A test's result, `tests/<test>.json`.
#[derive(Debug, Serialize)]
pub struct TestRecord {
    pub format: u32,
    pub test: String,
    pub result: TestResult,
    pub start: Option<String>,
    pub end: Option<String>,
    pub reason: Option<String>,
}

/// How a test ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum TestResult {
    Passed,
    Failed,
    Timeout,
    Skipped,
}
