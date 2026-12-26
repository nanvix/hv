// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hvctl manages hv's child partitions (docs/hvctl.md). Each partition has a manifest in
//! `/etc/hv/partitions`, and the systemd service `hv-partition@<name>` supervises its VMM, which
//! `hvctl exec` starts.

mod diag;
mod manifest;
mod sched;
mod systemd;
mod vmm;

use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{self, Write};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{self, Command, ExitCode};
use std::time::{SystemTime, UNIX_EPOCH};

use anyhow::{Context, Result};
use clap::{Parser, Subcommand};
use libhv::Hv;

use crate::manifest::{Manifest, Vmm, check_name};
use crate::systemd::{systemctl, unit};

/// Manages hv's child partitions.
#[derive(Parser)]
#[command(version)]
struct Cli {
    #[command(subcommand)]
    command: Cmd,
}

#[derive(Subcommand)]
enum Cmd {
    /// List the partitions, and their states
    List,
    /// Check a manifest, and install it in /etc/hv/partitions
    Create {
        manifest: PathBuf,
        /// Start the partition too
        #[arg(long)]
        start: bool,
    },
    /// Start a partition's VMM
    Start { name: String },
    /// Stop a partition's VMM, which tears the partition down
    Stop { name: String },
    /// Pause a partition, by freezing its VMM
    Pause { name: String },
    /// Resume a paused partition
    Resume { name: String },
    /// Stop a partition, and remove its manifest
    Destroy { name: String },
    /// Follow a partition's console, as its VMM's service logs it
    Console { name: String },
    /// Print hv's log
    Log {
        /// Keep printing what hv logs next
        #[arg(short, long)]
        follow: bool,
    },
    /// Print hv's counters
    Stats {
        /// Print hv's VM exits by basic exit reason instead, the root's and the children's
        #[arg(long, conflicts_with = "frames")]
        exits: bool,
        /// Print the census of hv's frames by owner instead
        #[arg(long)]
        frames: bool,
    },
    /// Replace hvctl with the partition's VMM, as hv-partition@<NAME>.service does
    Exec { name: String },
}

fn main() -> ExitCode {
    match run(Cli::parse()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("hvctl: {error:#}");
            ExitCode::FAILURE
        }
    }
}

fn run(cli: Cli) -> Result<()> {
    let dir = Path::new(manifest::DIR);
    let service = |name: &str, verb| {
        check_name(name)?;
        systemctl(&[verb, &unit(name)])
    };
    match cli.command {
        Cmd::List => list(dir),
        Cmd::Create { manifest, start } => create(dir, &manifest, start),
        Cmd::Start { name } => {
            set_restarts(&Manifest::load(dir, &name)?)?;
            start_service(&name)
        }
        Cmd::Stop { name } => service(&name, "stop"),
        Cmd::Pause { name } => service(&name, "freeze"),
        Cmd::Resume { name } => service(&name, "thaw"),
        Cmd::Destroy { name } => destroy(dir, &name),
        Cmd::Console { name } => console(&name),
        Cmd::Log { follow } => diag::log(&Hv::open()?, &mut io::stdout().lock(), follow),
        Cmd::Stats { exits: true, .. } => diag::exit_stats(&Hv::open()?, &mut io::stdout().lock()),
        Cmd::Stats { frames: true, .. } => {
            diag::frame_stats(&Hv::open()?, &mut io::stdout().lock())
        }
        Cmd::Stats { .. } => diag::stats(&Hv::open()?, &mut io::stdout().lock()),
        Cmd::Exec { name } => exec(dir, &name),
    }
}

/// Lists the partitions whose manifests are in `dir`.
fn list(dir: &Path) -> Result<()> {
    let mut names = Vec::new();
    match fs::read_dir(dir) {
        Ok(entries) => {
            for entry in entries {
                let path = entry
                    .with_context(|| format!("failed to read {}", dir.display()))?
                    .path();
                if path.extension() == Some(OsStr::new("toml")) {
                    let name = path.file_stem().and_then(OsStr::to_str).unwrap_or_default();
                    match check_name(name) {
                        Ok(()) => names.push(name.to_owned()),
                        Err(error) => eprintln!("hvctl: skipping {}: {error:#}", path.display()),
                    }
                }
            }
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => {}
        Err(error) => {
            return Err(error).with_context(|| format!("failed to read {}", dir.display()));
        }
    }
    names.sort();
    let states = systemd::states(&names)?;
    println!("{:<24} {:<8} STATE", "NAME", "VMM");
    for (name, state) in names.iter().zip(states) {
        let vmm = match Manifest::load(dir, name).map(|manifest| manifest.vmm) {
            Ok(Vmm::Openvmm) => "openvmm",
            Ok(Vmm::Testvmm) => "testvmm",
            Err(_) => "invalid",
        };
        let pid = (state.pid).map_or_else(String::new, |pid| format!(" (pid {pid})"));
        let failure = (state.failure).map_or_else(String::new, |why| format!(" ({why})"));
        let restarts = match state.restarts {
            0 => String::new(),
            1 => " (restarted 1 time)".into(),
            n => format!(" (restarted {n} times)"),
        };
        println!(
            "{name:<24} {vmm:<8} {}{pid}{failure}{restarts}",
            state.state
        );
    }
    Ok(())
}

/// Checks the manifest at `path`, installs it in `dir` under its partition's name, unless that
/// partition exists, and enables or starts its service as asked.
fn create(dir: &Path, path: &Path, start: bool) -> Result<()> {
    let text =
        fs::read_to_string(path).with_context(|| format!("failed to read {}", path.display()))?;
    let stem = path.file_stem().and_then(OsStr::to_str).unwrap_or_default();
    let manifest = Manifest::parse(&text, stem)
        .with_context(|| format!("invalid manifest {}", path.display()))?;
    let name = manifest.name();
    fs::create_dir_all(dir).with_context(|| format!("failed to create {}", dir.display()))?;
    install(&text, &dir.join(format!("{name}.toml")))?;
    set_restarts(&manifest)?;
    if manifest.autostart {
        systemctl(&["enable", &unit(name)])?;
    }
    if start {
        start_service(name)?;
    }
    Ok(())
}

/// Makes the partition's service start it again when the guest resets, or not, as its manifest
/// says (`on_reset`), through hvctl's drop-in for the service, and reloads systemd's units if that
/// changed the drop-in, or if an earlier change's reload didn't happen.
fn set_restarts(manifest: &Manifest) -> Result<()> {
    let drop_in = manifest.restarts().map(systemd::restart_drop_in);
    let units = Path::new(systemd::UNITS);
    let name = manifest.name();
    if systemd::set_drop_in(units, name, drop_in.as_deref())? || systemd::needs_reload(name)? {
        systemctl(&["daemon-reload"])?;
    }
    Ok(())
}

/// Starts the partition `name`'s service. Once it's stopped or failed, its VMM will create a new
/// partition, so hv must hold fewer children than the most it can: hvctl says so here, rather than
/// start a VMM that fails. The service's state goes first, its start limit and restart count
/// included (`systemd::reset_failed`), so that a partition that reached its restart limit, or that
/// was stopped while it waited to restart, starts again; and hvctl notes when it started the
/// partition, for `console`.
fn start_service(name: &str) -> Result<()> {
    let states = systemd::states(&[name.to_owned()])?;
    let state = states.first().map_or("stopped", |state| state.state);
    if matches!(state, "stopped" | "failed") {
        diag::room(&Hv::open()?)?;
        systemd::reset_failed(name, state == "failed")?;
        note_start(name)?;
    }
    systemctl(&["start", &unit(name)])
}

/// Where hvctl notes when it last started each partition, in `<name>.start`: the seconds since the
/// epoch, to the microsecond, from which `hvctl console` follows the partition's runs, its
/// restarts' included, and none that ended before it.
const STARTS: &str = "/run/hv/partitions";

/// The file in which hvctl notes when it last started the partition `name`.
fn start_note(name: &str) -> PathBuf {
    Path::new(STARTS).join(format!("{name}.start"))
}

/// Notes that hvctl starts the partition `name` now.
fn note_start(name: &str) -> Result<()> {
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default();
    fs::create_dir_all(STARTS).with_context(|| format!("failed to create {STARTS}"))?;
    let note = start_note(name);
    let since = format!("{}.{:06}", now.as_secs(), now.subsec_micros());
    // Written whole: a new file gets the time, and a rename publishes it, so that a console that
    // reads the note meanwhile finds the old time or the new one.
    let temporary = note.with_extension(format!("start.{}", process::id()));
    fs::write(&temporary, since)
        .and_then(|()| fs::rename(&temporary, &note))
        .with_context(|| format!("failed to write {}", note.display()))
}

/// Writes `text` to `installed` whole, unless `installed` exists: a new temporary file in the same
/// directory gets the text, and a hard link publishes it under its name, which fails if a file has
/// it, so a failed write leaves no manifest behind.
fn install(text: &str, installed: &Path) -> Result<()> {
    let temporary = installed.with_extension(format!("toml.{}", process::id()));
    // A killed run may have left this file, linked to a manifest: unlinking it leaves that whole.
    fs::remove_file(&temporary).ok();
    let mut file = File::options()
        .write(true)
        .create_new(true)
        .open(&temporary)
        .with_context(|| format!("failed to create {}", temporary.display()))?;
    let result = file
        .write_all(text.as_bytes())
        .and_then(|()| fs::hard_link(&temporary, installed));
    fs::remove_file(&temporary).ok();
    result.with_context(|| format!("failed to create {}", installed.display()))
}

/// Stops the partition `name`, disables its service, and removes its manifest from `dir`, with
/// hvctl's drop-in for the service and its note of the partition's start.
fn destroy(dir: &Path, name: &str) -> Result<()> {
    check_name(name)?;
    systemctl(&["disable", "--now", &unit(name)])?;
    let removed = systemd::set_drop_in(Path::new(systemd::UNITS), name, None)?;
    if removed || systemd::needs_reload(name)? {
        systemctl(&["daemon-reload"])?;
    }
    fs::remove_file(start_note(name)).ok();
    let path = dir.join(format!("{name}.toml"));
    fs::remove_file(&path).with_context(|| format!("failed to remove {}", path.display()))
}

/// Replaces hvctl with `journalctl`, following the console output of the partition's runs since
/// hvctl last started it, its restarts' included, or since the boot, for a partition that it didn't
/// start, such as one that started at boot.
fn console(name: &str) -> Result<()> {
    check_name(name)?;
    let unit = unit(name);
    let mut journal = Command::new("journalctl");
    journal.args(["--unit", &unit]);
    // Each restart is a new run of the service, with a new invocation ID, so a time selects them.
    match fs::read_to_string(start_note(name)) {
        Ok(since) if !since.trim().is_empty() => {
            journal.args(["--since", &format!("@{}", since.trim())])
        }
        _ => journal.arg("--boot"),
    };
    journal.args(["--output", "cat", "--follow", "--lines", "all"]);
    let error = journal.exec();
    Err(error).context("failed to run journalctl")
}

/// Replaces hvctl with the partition's VMM, on the partition's CPUs, under a core-scheduling cookie
/// of its own where the root's CPUs may have SMT siblings (`sched::isolate`).
fn exec(dir: &Path, name: &str) -> Result<()> {
    let manifest = Manifest::load(dir, name)?;
    if let Some(cpus) = manifest.vp_cpus()? {
        pin(&cpus)?;
    }
    sched::isolate()?;
    let (program, args) = vmm::command(&manifest);
    let mut command = Command::new(program);
    command.args(args);
    if program == vmm::OPENVMM {
        command.stdin(vmm::stdin().context("failed to make OpenVMM's standard input")?);
    }
    let error = command.exec();
    Err(error).with_context(|| format!("failed to run {program}"))
}

/// Pins the calling thread to `cpus`, and so the VMM that replaces hvctl, and its threads.
fn pin(cpus: &[usize]) -> Result<()> {
    // SAFETY: Zeros are an empty CPU set.
    let mut set: libc::cpu_set_t = unsafe { std::mem::zeroed() };
    for &cpu in cpus {
        // SAFETY: `cpu` is below CPU_SETSIZE, as the manifest's check makes sure.
        unsafe { libc::CPU_SET(cpu, &mut set) };
    }
    // SAFETY: `set` is a CPU set of its size, and 0 names the calling thread.
    let result = unsafe { libc::sched_setaffinity(0, size_of::<libc::cpu_set_t>(), &set) };
    if result != 0 {
        return Err(io::Error::last_os_error()).context("failed to pin the VMM to vp_cpus");
    }
    Ok(())
}
