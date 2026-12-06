// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Self-update (docs/bare-metal.md, "Self-update: HVRESULTS\update.conf and the manifest"): what a
//! manifest may hold, when the stick takes one, and the commit that puts its checked files in
//! place, in stages that a reset can't leave half done. It's off unless the stick has an update
//! key; [`fetch`] downloads an update and checks its signature.

use std::collections::BTreeSet;
use std::ffi::OsString;
use std::fs;
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, anyhow, ensure};
use hv_boot::linux::cmdline;
use hvloader_core::config;
use hvloader_core::toml::{Line, parse_line};
use serde::Deserialize;

use crate::linux::Params;
use crate::plan::{Plan, Stage};
use crate::state::State;
use crate::{FORMAT, check_name, records};

pub mod fetch;

/// The most bytes of a manifest, and of its signature, which the runner enforces as it receives
/// them.
pub const MANIFEST_BYTES: u64 = 64 << 10;
pub const SIGNATURE_BYTES: u64 = 4 << 10;

/// The files of a variant's directory on the ESP, `EFI/hv/v/<variant>/`.
const VARIANT_FILES: [&str; 3] = ["hv.elf", "hv.toml", "build.json"];

/// What a variant's `hv.toml` boots besides its own `hv.elf`: the stick's kernel and initramfs,
/// which no update changes.
const KERNEL: &str = r"\EFI\hv\vmlinuz";
const INITRD: &str = r"\EFI\hv\initramfs.img";

/// The most bytes of the command line of the stick's kernel, as of any x86 Linux: its setup
/// header's `cmdline_size`, `COMMAND_LINE_SIZE - 1`.
const CMDLINE_SIZE: u64 = 2047;

/// HVRESULTS's mark of a commit in progress, which names the run.
const COMMIT: &str = "update.commit";

/// HVRESULTS's files that an update stages, the plan last.
const RESULTS_FILES: [&str; 3] = ["manifest.toml", "manifest.toml.sig", "plan.toml"];

/// A manifest, `manifest.toml`: the run that it brings, and its files.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub format: u32,
    pub run: String,
    #[serde(rename = "file", default)]
    pub files: Vec<File>,
}

/// A file of a manifest.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct File {
    pub path: String,
    pub sha256: String,
    pub size: u64,
}

/// Where a manifest's file goes.
#[derive(Debug, PartialEq, Eq)]
pub enum Target<'a> {
    /// HVRESULTS's plan.
    Plan,
    /// A file of a variant's directory: the variant, and the file's name.
    Variant(&'a str, &'a str),
}

impl File {
    /// Where the file goes, if its path has one of the two shapes that a manifest allows.
    pub fn target(&self) -> Option<Target<'_>> {
        if self.path == "plan.toml" {
            return Some(Target::Plan);
        }
        let (variant, file) = self.path.strip_prefix("EFI/hv/v/")?.split_once('/')?;
        let variant_file = VARIANT_FILES.contains(&file);
        (variant_file && check_name("variant", variant).is_ok())
            .then_some(Target::Variant(variant, file))
    }
}

impl Manifest {
    /// The manifest in `text`, if it's shaped as the stick takes one: its format and its run's
    /// name, and files at paths of the allowed shapes, no two the same without regard to case, as
    /// FAT compares them, each with a SHA-256, and the plan among them.
    pub fn parse(text: &str) -> Result<Self> {
        let manifest: Self = toml::from_str(text).context("manifest.toml")?;
        ensure!(
            manifest.format == FORMAT,
            "manifest.toml has the format {}",
            manifest.format
        );
        check_name("run", &manifest.run)?;
        let mut paths = BTreeSet::new();
        for file in &manifest.files {
            let path = &file.path;
            ensure!(
                file.target().is_some(),
                "manifest.toml lists {path:?}, which no update writes"
            );
            let hex = file.sha256.bytes().all(|byte| byte.is_ascii_hexdigit());
            ensure!(
                file.sha256.len() == 64 && hex,
                "manifest.toml's sha256 of {path} isn't 64 hex digits"
            );
            ensure!(
                paths.insert(path.to_ascii_lowercase()),
                "manifest.toml lists {path} twice"
            );
        }
        let plan = manifest
            .files
            .iter()
            .any(|file| file.target() == Some(Target::Plan));
        ensure!(plan, "manifest.toml lists no plan.toml");
        Ok(manifest)
    }

    /// Checks the manifest against the plan that it lists, `plan`: that plan's run is the
    /// manifest's, and the manifest lists all three files of every variant that the plan names, so
    /// that it names everything that the run boots.
    pub fn check_plan(&self, plan: &Plan) -> Result<()> {
        let run = &self.run;
        ensure!(
            plan.run == *run,
            "the manifest's plan.toml runs {}, not {run}",
            plan.run
        );
        for variant in plan.steps.iter().filter_map(|step| step.variant.as_deref()) {
            for name in VARIANT_FILES {
                let listed = (self.files.iter())
                    .any(|file| file.target() == Some(Target::Variant(variant, name)));
                ensure!(
                    listed,
                    "manifest.toml lists no {name} for the plan's variant {variant}"
                );
            }
        }
        Ok(())
    }
}

/// Checks the `hv.toml` of the variant `variant`, `text`, that an update would put in place: it
/// boots nothing but the variant's own `hv.elf` and the stick's kernel and initramfs, hv would take
/// its root's command line, which starts the runner as the variant's boot, and it sets no
/// development-only key (`unsafe_`), which a test machine never sets.
pub fn check_hv_toml(variant: &str, text: &str) -> Result<()> {
    let config = config::parse(text).map_err(|error| anyhow!("{variant}'s hv.toml: {error}"))?;
    let image = format!(r"\EFI\hv\v\{variant}\hv.elf");
    let boots = [
        (config.hv.image.as_str(), image.as_str()),
        (config.root.kernel.as_str(), KERNEL),
        (
            config.root.initrd.as_deref().unwrap_or("no initramfs"),
            INITRD,
        ),
    ];
    for (found, expected) in boots {
        ensure!(
            found == expected,
            "{variant}'s hv.toml boots {found}, not {expected}"
        );
    }
    // hv starts the root only with a command line that its own parameters end (hv-boot's
    // `linux::cmdline::write`). Without quotes, Params::parse reads it as Linux does, and without
    // the runner's parameters, hv-bm.service doesn't start in the variant's boots: either way, the
    // run couldn't go on.
    let line = &config.root.cmdline;
    let mut written = vec![0; CMDLINE_SIZE as usize + 1];
    cmdline::write(&mut written, 0, line.as_bytes(), CMDLINE_SIZE)
        .map_err(|error| anyhow!("hv would refuse {variant}'s root command line: {error:?}"))?;
    ensure!(
        !line.contains('"'),
        "{variant}'s root command line has a quote"
    );
    let params = Params::parse(line).with_context(|| format!("{variant}'s root command line"))?;
    ensure!(
        params.stage == Stage::Hv && params.variant.as_deref() == Some(variant),
        "{variant}'s root command line doesn't have hv.bm.stage=hv hv.bm.variant={variant}"
    );
    let unsafe_key = text.lines().find_map(|line| match parse_line(line) {
        Ok(Line::Pair(key, _)) if key.starts_with("unsafe_") => Some(key),
        _ => None,
    });
    ensure!(
        unsafe_key.is_none(),
        "{variant}'s hv.toml sets {}",
        unsafe_key.unwrap_or_default()
    );
    Ok(())
}

/// Whether the stick looks for an update: only once its plan's run has ended, as `state` says.
pub fn looks(plan: &Plan, state: Option<&State>) -> bool {
    state.is_some_and(|state| state.run == plan.run && state.end.is_some())
}

/// Whether the run `run` is new to the stick whose HVRESULTS is `results`: it isn't the plan's run,
/// the state's, or one under `runs/`, whose partial archive (`<run>.partial`) counts as its own, and
/// whose names count without regard to case, as FAT compares them. So the stick never runs an
/// iteration twice.
pub fn new_run(run: &str, plan: &Plan, state: Option<&State>, results: &Path) -> io::Result<bool> {
    if plan.run == run || state.is_some_and(|state| state.run == run) {
        return Ok(false);
    }
    let entries = match fs::read_dir(results.join("runs")) {
        Err(error) if error.kind() == ErrorKind::NotFound => return Ok(true),
        entries => entries?,
    };
    for entry in entries {
        let name = entry?.file_name().to_string_lossy().to_ascii_lowercase();
        if (name.strip_suffix(".partial").unwrap_or(&name)).eq_ignore_ascii_case(run) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The stick's two volumes, where an update's files go: HVRESULTS, with the plan, and the ESP,
/// with the variants.
pub struct Stick<'a> {
    pub results: &'a Path,
    pub esp: &'a Path,
}

impl Stick<'_> {
    /// Where the manifest's file at `path` goes.
    pub fn target(&self, path: &str) -> PathBuf {
        match path {
            "plan.toml" => self.results.join(path),
            _ => self.esp.join(path),
        }
    }

    /// The staged files on the stick, each `<target>.tmp`: the variants', HVRESULTS's, and the
    /// plan's last. Only a file that isn't there is absent: any other error reading a directory or
    /// a file's metadata stops the commit or the recovery, which leaves the mark for the next boot,
    /// rather than pass over a staged file.
    fn staged(&self) -> io::Result<Vec<PathBuf>> {
        let mut dirs = Vec::new();
        match fs::read_dir(self.esp.join("EFI").join("hv").join("v")) {
            Err(error) if error.kind() == ErrorKind::NotFound => {}
            entries => {
                for entry in entries? {
                    let entry = entry?;
                    if entry.file_type()?.is_dir() {
                        dirs.push(entry.path());
                    }
                }
            }
        }
        let files = (dirs.iter())
            .flat_map(|dir| VARIANT_FILES.map(|name| dir.join(name)))
            .chain(RESULTS_FILES.map(|name| self.results.join(name)));
        let mut staged = Vec::new();
        for file in files {
            let file = staging(&file);
            match fs::metadata(&file) {
                Ok(metadata) if metadata.is_file() => staged.push(file),
                Ok(_) => {}
                Err(error) if error.kind() == ErrorKind::NotFound => {}
                Err(error) => return Err(error),
            }
        }
        Ok(staged)
    }
}

/// Where an update stages the file at `path`: `<path>.tmp`.
pub fn staging(path: &Path) -> PathBuf {
    let mut path = OsString::from(path);
    path.push(".tmp");
    path.into()
}

/// Commits an update to the run `run`, whose files are staged on `stick`, each checked, and flushed
/// with its directory: marks the commit, renames each staged file into place, and then the plan,
/// and removes the mark. Each stage reaches both volumes before the next begins.
pub fn commit(stick: &Stick, run: &str) -> io::Result<()> {
    records::write(&stick.results.join(COMMIT), format!("{run}\n").as_bytes())?;
    finish(stick)
}

/// Finishes an update that a reset interrupted, on a native boot, before the runner reads the
/// plan. Once the commit is marked, the staged files left go into place, as a commit puts them,
/// since each checked out before it. Before then, they're a download's that didn't finish, and go.
pub fn recover(stick: &Stick) -> io::Result<()> {
    // A mark whose presence can't be read stops the recovery, rather than drop checked files.
    if stick.results.join(COMMIT).try_exists()? {
        return finish(stick);
    }
    let mut dirs = BTreeSet::new();
    for file in stick.staged()? {
        fs::remove_file(&file)?;
        dirs.extend(file.parent().map(Path::to_path_buf));
    }
    dirs.iter().try_for_each(|dir| records::sync_dir(dir))
}

/// Renames the staged files on `stick` into place, the plan last, and removes the commit's mark.
fn finish(stick: &Stick) -> io::Result<()> {
    let plan = staging(&stick.results.join("plan.toml"));
    let staged = stick.staged()?;
    let mut dirs = BTreeSet::new();
    for file in staged.iter().filter(|file| **file != plan) {
        fs::rename(file, file.with_extension(""))?;
        dirs.extend(file.parent().map(Path::to_path_buf));
    }
    dirs.iter().try_for_each(|dir| records::sync_dir(dir))?;
    if staged.contains(&plan) {
        fs::rename(&plan, stick.results.join("plan.toml"))?;
        records::sync_dir(stick.results)?;
    }
    match fs::remove_file(stick.results.join(COMMIT)) {
        Err(error) if error.kind() == ErrorKind::NotFound => {}
        result => result?,
    }
    records::sync_dir(stick.results)
}

#[cfg(test)]
mod tests;
