// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The runner's files on HVRESULTS (docs/bare-metal.md, "A boot's directory"): a directory per
//! boot, numbered from `0000` in each run, and the records that the runner writes there. Every file
//! is written as `<name>.tmp`, flushed, and then renamed, so a reset loses at most the file being
//! written, and a directory is flushed once its entries change.

use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io::{self, ErrorKind, Write};
use std::path::{Path, PathBuf};

use serde::Serialize;

use crate::plan::Stage;

/// The directory of boot `seq` in the results volume `results`.
pub fn boot_dir(results: &Path, seq: u32) -> PathBuf {
    results.join("boot").join(format!("{seq:04}"))
}

/// The suffix of a run's archive that [`start_run`] began and [`finish_runs`] hasn't finished.
const PARTIAL: &str = ".partial";

/// The numbers of the boot directories in `results`, in order.
pub fn boots(results: &Path) -> io::Result<Vec<u32>> {
    seqs(&results.join("boot"))
}

/// The numbers of the boot directories in `dir`, in order.
fn seqs(dir: &Path) -> io::Result<Vec<u32>> {
    let entries = match fs::read_dir(dir) {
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
    make_dirs(&boot_dir(results, seq))?;
    Ok(seq)
}

/// Starts a new run's boot directories: moves those of the previous run, `previous`, all but this
/// boot's, `this`, to the previous run's archive, and renames this boot's to `0000`. The archive is
/// `runs/<previous>/boot/`, or `runs/<previous>-<n>/boot/` if a finished archive has that name.
///
/// It stays `runs/<name>.partial/` until [`finish_runs`], once the new run's state is written, so a
/// reset before then leaves it partial, and the next start resumes it rather than begin another: a
/// run's boots never split. A boot that such a reset cut short, whose directory may be `0000`
/// already, joins the archive after its last boot.
pub fn start_run(results: &Path, previous: &str, this: u32) -> io::Result<()> {
    let runs = results.join("runs");
    let name = (1..)
        .map(|n| match n {
            1 => previous.to_owned(),
            n => format!("{previous}-{n}"),
        })
        .find(|name| !runs.join(name).exists())
        .expect("a name is free");
    let archive = runs.join(format!("{name}{PARTIAL}")).join("boot");
    let moved: Vec<u32> = (boots(results)?.into_iter())
        .filter(|&seq| seq != this)
        .collect();
    if !moved.is_empty() {
        make_dirs(&archive)?;
        for seq in moved {
            let mut to = archive.join(format!("{seq:04}"));
            if to.exists() {
                let next = seqs(&archive)?.last().map_or(0, |last| last + 1);
                // Four digits hold the directories' numbers: without one left, the boot stays.
                if next > 9999 {
                    return Err(io::Error::other(format!(
                        "the archive has no boot directory number left for boot {seq:04}"
                    )));
                }
                to = archive.join(format!("{next:04}"));
            }
            fs::rename(boot_dir(results, seq), to)?;
        }
        sync_dir(&archive)?;
    }
    if this != 0 {
        fs::rename(boot_dir(results, this), boot_dir(results, 0))?;
    }
    sync_dir(&results.join("boot"))
}

/// Finishes the archives that [`start_run`] began, once the new run's state is written: renames
/// each `runs/<name>.partial/` to `runs/<name>/`.
pub fn finish_runs(results: &Path) -> io::Result<()> {
    let runs = results.join("runs");
    let entries = match fs::read_dir(&runs) {
        Err(error) if error.kind() == ErrorKind::NotFound => return Ok(()),
        entries => entries?,
    };
    let mut partial = Vec::new();
    for entry in entries {
        let name = entry?.file_name();
        if let Some(name) = name.to_str().and_then(|name| name.strip_suffix(PARTIAL)) {
            partial.push(name.to_owned());
        }
    }
    for name in &partial {
        fs::rename(runs.join(format!("{name}{PARTIAL}")), runs.join(name))?;
    }
    if partial.is_empty() {
        Ok(())
    } else {
        sync_dir(&runs)
    }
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
    sync_dir(path.parent().unwrap_or(Path::new("")))
}

/// Writes `path` as [`write`] does, from what `fill` writes into the file that it gets, such as a
/// command's output, so that a large file needn't fit in memory. If `fill` fails, `path` stays as
/// it was.
pub fn write_from(path: &Path, fill: impl FnOnce(File) -> io::Result<()>) -> io::Result<()> {
    let mut tmp = OsString::from(path);
    tmp.push(".tmp");
    if let Err(error) = fill(File::create(&tmp)?) {
        let _ = fs::remove_file(&tmp);
        return Err(error);
    }
    OpenOptions::new().write(true).open(&tmp)?.sync_all()?;
    fs::rename(&tmp, path)?;
    sync_dir(path.parent().unwrap_or(Path::new("")))
}

/// Makes the directory `dir` and its missing ancestors, and flushes each new one's parent, so that
/// a reset doesn't lose them with the records in them.
pub(crate) fn make_dirs(dir: &Path) -> io::Result<()> {
    if dir.as_os_str().is_empty() || dir.is_dir() {
        return Ok(());
    }
    let parent = dir.parent().unwrap_or(Path::new(""));
    make_dirs(parent)?;
    match fs::create_dir(dir) {
        // Something else made it meanwhile, unless it's a file.
        Err(error) if error.kind() == ErrorKind::AlreadyExists && dir.is_dir() => {}
        result => result?,
    }
    sync_dir(parent)
}

/// Flushes the directory `dir`, the current one if `dir` is empty, so that its entries reach the
/// disk, where the OS can.
pub(crate) fn sync_dir(dir: &Path) -> io::Result<()> {
    let dir = if dir.as_os_str().is_empty() {
        Path::new(".")
    } else {
        dir
    };
    #[cfg(unix)]
    File::open(dir)?.sync_all()?;
    #[cfg(not(unix))]
    let _ = dir;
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
    /// It asked to run again after a reboot, and runs again in the next boot's directory.
    Again,
}
