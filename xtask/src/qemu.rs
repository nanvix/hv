//! `cargo xtask qemu <scenario>`: boots a scenario in QEMU and checks its outcome (docs/PLAN.md
//! sections 7.4 and 8.2).

mod fixes;
mod ladder;
mod monitor;
mod scenario;
mod screen;

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::env::consts::EXE_SUFFIX;
use std::fs;
use std::io;
use std::iter::Peekable;
use std::path::{self, Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::str::Chars;
use std::thread;
use std::time::{Duration, Instant};

use anyhow::{Context, Result, anyhow, bail, ensure};
use hv_abi::boot::{BOOT_INFO_MAGIC, BOOT_INFO_VERSION, BootInfo};
use hv_acpi::dmar::{Dmar, RemappingStructure};
use hv_bm_format::bootinfo::{Cpuid, Reading, Record, Tag, VtdQueue, VtdUnit, tco};
use hvloader_core::record::{Cpu, IA32_MTRRCAP, lock_msrs, mtrr_msrs, vmx_msrs, vtd_bases};
use hvloader_core::tco::{MIN_TICKS, TMR_TICKS};

use self::scenario::{Bus, Exit, Iommu, Kernel, LocalDisk, Root, Scenario, Serial};
use crate::esp::RootBoot;
use crate::workspace::Workspace;
use crate::{build, elf, esp, image, process, tools};

/// The serial logs: COM1 carries hv's console, and COM2 the root's.
const LOGS: [&str; 2] = ["hv.log", "root.log"];

/// The disk of a scenario with `[esp] results`: the ESP, then HVRESULTS.
const RESULTS_DISK: &str = "disk.img";

/// Where a run copies HVRESULTS's files to, in its directory.
const RESULTS_COPY: &str = "HVRESULTS";
/// How many lines of each serial log a failed run prints.
const TAIL_LINES: usize = 20;

/// What a ladder's stick adds to its root command lines under TCG, whose guest a loaded host slows
/// down: three times systemd's default timeouts for a device to appear, such as the ESP's, and for
/// a unit to start, so that a slow boot doesn't time out into emergency mode.
const TCG_STICK_ARGS: &str =
    "systemd.default_device_timeout_sec=270 systemd.default_timeout_start_sec=270";

/// Under KVM, how long a boot from the ESP may take to start hvloader, which under nested KVM takes
/// a few seconds, before xtask takes the boot for a firmware hang (docs/ci.md, "KVM").
const FIRMWARE_WATCHDOG: Duration = Duration::from_secs(30);
/// Under KVM, how many times a run boots in all, where each boot but the last hung in the firmware.
const FIRMWARE_TRIES: u32 = 3;

/// The CPU flags with which a TCG run of hv lists the fixes against speculation that hv looks for on
/// AMD's processors, the vendor of TCG's CPU: IBRS, IBPB, an LFENCE that always serializes, and that
/// SRSO spares the CPU. TCG never speculates, so nothing is missing without them, and it drops hv's
/// writes to IA32_SPEC_CTRL and IA32_PRED_CMD, which it doesn't emulate. `x-force-features` keeps
/// it from hiding what it doesn't emulate, and `check=off` from warning of each flag on each vCPU.
const TCG_FIXES: &str =
    ",check=off,x-force-features=on,+ibrs,+ibpb,+lfence-always-serializing,+srso-no";

#[derive(clap::Args)]
pub struct Args {
    /// The scenario: tests/scenarios/<SCENARIO>.toml
    scenario: String,
    /// The accelerator. Scenarios that need VT-x run on WHPX, or on KVM where the host nests it
    #[arg(long, value_enum, default_value_t = Accel::Whpx)]
    accel: Accel,
    /// Boot the release images
    #[arg(long)]
    release: bool,
    /// For a ladder's scenario ([usb] ladder): the plan.toml that makes its stick, in place of the
    /// scenario's own, such as an iteration's. The run then passes once the stick powers itself
    /// off, with its bundle whole, whatever its steps' results
    #[arg(long, value_name = "FILE")]
    plan: Option<PathBuf>,
}

#[derive(Clone, Copy, clap::ValueEnum)]
enum Accel {
    Whpx,
    Tcg,
    /// KVM on a Linux host, such as CI's runners: the guest gets the host's CPU, with VT-x or SVM
    /// where the host's KVM nests it, and OVMF's variables stay read-only.
    Kvm,
}

pub fn run(workspace: &Workspace, args: &Args) -> Result<()> {
    let name = &args.scenario;
    let scenarios = workspace.root.join("tests").join("scenarios");
    let mut scenario = Scenario::load(&scenarios.join(format!("{name}.toml")))?;
    if let Some(plan) = &args.plan {
        scenario.with_plan(plan)?;
    }
    // Without its local disk's image, the scenario is skipped, before anything is built.
    if let Some(disk) = &scenario.local_disk
        && let Err(why) = local_image(local_images().as_deref(), disk)
    {
        println!("{name} skipped: {why}");
        return Ok(());
    }
    let ladder = (scenario.usb.as_ref()).is_some_and(|usb| usb.ladder.is_some());
    // Only this run's console may send it round again, so the last run's goes first.
    let console = (workspace.root.join("target").join("qemu").join(name)).join(LOGS[1]);
    match fs::remove_file(&console) {
        Err(error) if error.kind() != io::ErrorKind::NotFound => {
            return Err(error).context("failed to remove the last run's console log");
        }
        _ => {}
    }
    match run_once(workspace, args, &scenario) {
        // Even with systemd's timeouts tripled, a loaded host can slow TCG's guest past one: a
        // ladder's run that failed after systemd timed out runs once more.
        Err(error) if ladder && matches!(args.accel, Accel::Tcg) && timed_out(&console) => {
            eprintln!("warning: {error:#}");
            eprintln!(
                "warning: systemd timed out in the guest, as on a loaded host: {name} runs again"
            );
            run_once(workspace, args, &scenario)
        }
        outcome => outcome,
    }
}

/// Whether systemd timed out in the guest whose console, COM2's, logged to `console`.
fn timed_out(console: &Path) -> bool {
    let log = String::from_utf8_lossy(&fs::read(console).unwrap_or_default()).into_owned();
    systemd_timed_out(&log)
}

/// Whether systemd's console messages in `log` say that a device or a unit ran out of time.
fn systemd_timed_out(log: &str) -> bool {
    [
        "Timed out waiting for device",
        "Timed out starting",
        "Timed out mounting",
    ]
    .iter()
    .any(|message| log.contains(message))
}

/// A boot that didn't start hvloader within [`FIRMWARE_WATCHDOG`].
#[derive(Debug)]
struct FirmwareHang;

impl std::fmt::Display for FirmwareHang {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let seconds = FIRMWARE_WATCHDOG.as_secs();
        write!(f, "firmware hang: hvloader didn't start within {seconds}s")
    }
}

impl std::error::Error for FirmwareHang {}

/// Whether COM1's log, `log`, has a line of hvloader's: the firmware started it.
fn hvloader_started(log: &[u8]) -> bool {
    String::from_utf8_lossy(log).contains("hvloader: ")
}

/// Whether this Linux host's KVM nests the virtualization that CPU flag `flag` names, `vmx` or
/// `svm`: the host's CPUs have the flag (/proc/cpuinfo), and KVM's module for it, `module`, has
/// nesting on (`/sys/module/<module>/parameters/nested`, Y or 1).
fn kvm_nests(flag: &str, module: &str) -> bool {
    let info = fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    let flagged = info
        .lines()
        .find(|line| line.starts_with("flags"))
        .is_some_and(|line| line.split_whitespace().any(|word| word == flag));
    let nested = fs::read_to_string(format!("/sys/module/{module}/parameters/nested"));
    flagged && nested.is_ok_and(|nested| nesting_on(&nested))
}

/// Whether a KVM module's `nested` parameter, `value`, has nesting on: Y (kvm_intel) or 1 (kvm_amd).
fn nesting_on(value: &str) -> bool {
    matches!(value.trim(), "Y" | "y" | "1")
}

/// Runs `scenario`, the scenario that `args` name, once.
fn run_once(workspace: &Workspace, args: &Args, scenario: &Scenario) -> Result<()> {
    let name = &args.scenario;
    let kvm = matches!(args.accel, Accel::Kvm);
    ensure!(
        !(kvm && scenario.persistent_variables),
        "{name} needs UEFI variables that persist from one boot to the next, which KVM runs keep \
         read-only"
    );
    ensure!(
        kvm || scenario.kvm_cpu_flags.is_empty(),
        "{name} changes the CPU that hv sees with kvm-cpu-flags, which only --accel kvm runs take"
    );
    ensure!(
        kvm || !scenario.kvm_only,
        "{name} needs something that only --accel kvm runs do (kvm-only)"
    );
    let qemu = tools::dir(workspace, "qemu", None)?;
    let program = qemu.join(format!("qemu-system-x86_64{EXE_SUFFIX}"));
    let qemu_version = || -> Result<Option<(u32, u32, u32)>> {
        let output = process::stdout(Command::new(&program).arg("--version"))?;
        Ok(version(&String::from_utf8_lossy(&output)))
    };
    // Under WHPX, QEMU before 11.2 can't expose VMX: OVMF faults writing IA32_FEATURE_CONTROL.
    let exposes_vmx =
        || -> Result<bool> { Ok(qemu_version()?.is_some_and(|version| version >= (11, 2, 0))) };
    // The AMD IOMMU translates the DMA of edu alone, which test-dma hands it, through hv's identity
    // domain, whose 2 MiB and 1 GiB pages QEMU must walk as such (docs/testing.md).
    if matches!(scenario.iommu, Iommu::Amd)
        && scenario
            .hv_features
            .iter()
            .any(|feature| feature == "test-dma")
    {
        ensure!(
            qemu_version()?.is_some_and(walks_large_pages),
            "{name} needs QEMU 10.2.4, 11.0.2, 11.1, or later: before them, the AMD IOMMU walks \
             hv's 2 MiB pages as 4 KiB ones (docs/testing.md)"
        );
    }
    let (accel, cpu) = match (args.accel, scenario.vmx, scenario.svm) {
        (Accel::Tcg, false, false) => ("tcg", "max"),
        // TCG runs SVM with nested paging, without next-RIP saving, decode assists, flush-by-ASID,
        // or virtual NMIs, which the SVM backend does without (docs/PLAN.md section 7.6).
        (Accel::Tcg, false, true) => ("tcg", "max,+svm,+npt"),
        (Accel::Tcg, true, _) => bail!("{name} needs VT-x, which only WHPX provides"),
        // On an AMD host, WHPX exposes nested SVM with `host`.
        (Accel::Whpx, false, true) => ("whpx", "host"),
        (Accel::Whpx, _, false) if exposes_vmx()? => ("whpx", "host"),
        (Accel::Whpx, false, false) => ("whpx", "host,-vmx"),
        (Accel::Whpx, true, _) => {
            bail!("{name} needs VT-x: under WHPX, QEMU exposes it from 11.2 on")
        }
        (Accel::Kvm, true, _) if !kvm_nests("vmx", "kvm_intel") => {
            bail!("{name} needs VT-x, which this host's KVM doesn't nest")
        }
        (Accel::Kvm, _, true) if !kvm_nests("svm", "kvm_amd") => {
            bail!("{name} needs SVM, which this host's KVM doesn't nest")
        }
        (Accel::Kvm, _, _) => ("kvm", "host"),
    };
    let mut cpu = cpu.to_owned();
    // The kernels that QEMU boots by itself, such as the SVM probe's, look for none of them.
    if matches!(args.accel, Accel::Tcg) && scenario.kernel.is_none() {
        cpu.push_str(TCG_FIXES);
    }
    for flag in &scenario.kvm_cpu_flags {
        cpu.push(',');
        cpu.push_str(flag);
    }
    let dir = workspace.root.join("target").join("qemu").join(name);
    fs::create_dir_all(&dir).with_context(|| format!("failed to create {}", dir.display()))?;
    let mut command = Command::new(program);
    command.current_dir(&dir).stdin(Stdio::null());
    command.args(["-accel", accel, "-machine", "q35", "-cpu", &cpu]);
    command.args(["-smp", &scenario.smp.unwrap_or(1).to_string()]);
    command.args(["-m", &format!("{}M", scenario.memory_mib.unwrap_or(512))]);
    // The IOMMU must come before the other PCI devices. hv remaps no interrupts. Since QEMU 10.2,
    // the AMD IOMMU translates an emulated device's DMA only with dma-remap, and then only once
    // the device's entry has been invalidated, which hv does for edu with test-dma alone.
    command.args([
        "-device",
        match scenario.iommu {
            Iommu::Intel => "intel-iommu,intremap=off",
            Iommu::Amd => "amd-iommu,intremap=off,dma-remap=on",
        },
    ]);
    match &scenario.kernel {
        Some(kernel) => boot_kernel(
            &mut command,
            workspace,
            kernel,
            &scenario.hv_features,
            args.release,
            &dir,
        )?,
        None => boot_esp(&mut command, workspace, scenario, args, &qemu, &dir)?,
    }
    command.args(["-nic", "none"]);
    // COM1 is hv's console, and COM2 the root's (docs/PLAN.md section 4.7).
    command.args(["-serial", "file:hv.log", "-serial", "file:root.log"]);
    // A ladder's stick runs as on the test machine, which has no isa-debug-exit: hv's fatal errors
    // show the panic screen and reset, which reboots it through its plan's steps, and only its
    // power-off ends the run.
    let ladder = (scenario.usb.as_ref()).is_some_and(|usb| usb.ladder.is_some());
    if !ladder {
        command.args(["-device", "isa-debug-exit,iobase=0xf4,iosize=0x04"]);
    }
    // A [screen] check has QEMU's monitor connect to xtask, which asks it for the dump, and so does
    // a [monitor] command.
    let mut screen = match &scenario.screen {
        Some(screen) => Some(screen::Check::start(screen, &dir)?),
        None => None,
    };
    let mut pending = match &scenario.monitor {
        Some(command) => Some(monitor::Pending::start(command, &dir)?),
        None => None,
    };
    let monitor = (screen.as_ref().map(|(_, monitor)| monitor))
        .or(pending.as_ref().map(|(_, monitor)| monitor))
        .map_or("none", String::as_str);
    command.args(["-display", "none", "-monitor", monitor]);
    if !ladder {
        command.arg("-no-reboot");
    }
    command.args(&scenario.qemu_args);
    // Under KVM, OVMF sometimes hangs before it starts hvloader (docs/ci.md, "KVM"): a boot from the
    // ESP whose COM1 has no line of hvloader's within FIRMWARE_WATCHDOG is a firmware hang, and xtask
    // boots again. Nothing after hvloader starts is ever retried, so no failure of hv's hides.
    let watchdog = kvm && scenario.kernel.is_none() && scenario.screen.is_none();
    let timeout = match scenario.kvm_timeout_secs {
        Some(secs) if kvm => secs,
        _ => scenario.timeout_secs,
    };
    for boot in 1..FIRMWARE_TRIES {
        // Nor may the last run's hung boots' logs stay.
        fs::remove_file(dir.join(format!("hv.firmware-hang-{boot}.log"))).ok();
    }
    let mut boot = 1;
    let exited = loop {
        for log in LOGS {
            // QEMU recreates the logs, but one that fails to start would leave the old ones behind.
            fs::remove_file(dir.join(log)).ok();
        }
        // Nor may a run that copies no HVRESULTS out leave the last run's copy there.
        match fs::remove_dir_all(dir.join(RESULTS_COPY)) {
            Err(error) if error.kind() != io::ErrorKind::NotFound => {
                return Err(error).context("failed to remove the last run's copy of HVRESULTS");
            }
            _ => {}
        }
        let child = command.spawn().context("failed to start QEMU")?;
        let started = Instant::now();
        let mut loaded = !watchdog;
        // A failed poll ends the run too, and its error gets the logs' tails and the context below.
        let exited = wait(child, Duration::from_secs(timeout), || {
            if !loaded {
                loaded = hvloader_started(&fs::read(dir.join(LOGS[0])).unwrap_or_default());
                ensure!(
                    loaded || started.elapsed() < FIRMWARE_WATCHDOG,
                    FirmwareHang
                );
            }
            if let Some((command, _)) = &mut pending {
                command.poll()?;
            }
            screen.as_mut().map_or(Ok(()), |(check, _)| check.poll())
        });
        match exited {
            Err(error) if error.is::<FirmwareHang>() && boot < FIRMWARE_TRIES => {
                // The hung boot's COM1 shows where the firmware stopped.
                let hung = format!("hv.firmware-hang-{boot}.log");
                fs::rename(dir.join(LOGS[0]), dir.join(&hung)).ok();
                boot += 1;
                eprintln!("{name}: retrying after a firmware hang ({boot} of {FIRMWARE_TRIES})");
            }
            exited => break exited,
        }
    };
    let outcome = exited.and_then(|exited| {
        check_outcome(exited.map(|status| status.code()), timeout, scenario.exit())
    });
    // HVRESULTS holds the run's records, which a failed run needs most.
    let extracted = extract_results(scenario, &dir);
    let logs = LOGS.map(|log| {
        String::from_utf8_lossy(&fs::read(dir.join(log)).unwrap_or_default()).into_owned()
    });
    let markers = scenario.serial.for_run(kvm);
    if kvm {
        for marker in &scenario.serial.kvm_skip {
            println!("{name}: not checking {marker:?} under KVM ([serial] kvm-skip)");
        }
    }
    let outcome = outcome
        .and_then(|()| check_markers(&logs, &markers))
        .and_then(|()| screen.as_mut().map_or(Ok(()), |(check, _)| check.finish()))
        .and_then(|()| (pending.as_ref()).map_or(Ok(()), |(command, _)| command.finish()));
    let outcome = match (outcome, extracted) {
        (Ok(()), extracted) => extracted
            .and_then(|()| {
                let native = scenario.esp.native_records.as_deref().unwrap_or_default();
                check_results(&scenario.esp.results, native, &dir, &logs[0])
            })
            .and_then(|()| match ladder {
                true => ladder::check(scenario, &dir),
                false => Ok(()),
            }),
        (Err(error), extracted) => {
            if let Err(lost) = extracted {
                eprintln!("warning: {lost:#}");
            }
            Err(error)
        }
    };
    if outcome.is_err() {
        print_tails(&dir, &logs);
    }
    outcome.with_context(|| format!("{name} failed"))?;
    println!("{name} passed");
    Ok(())
}

/// With `[esp] results`, or for a ladder's run, copies HVRESULTS's files out of the scenario's
/// disk, to [`RESULTS_COPY`] in `dir`, whatever became of the run.
fn extract_results(scenario: &Scenario, dir: &Path) -> Result<()> {
    let ladder = (scenario.usb.as_ref()).is_some_and(|usb| usb.ladder.is_some());
    if scenario.esp.results.is_none() && !ladder {
        return Ok(());
    }
    let disk = if scenario.usb.is_some() {
        "usb.raw"
    } else {
        RESULTS_DISK
    };
    image::copy_results(&dir.join(disk), &dir.join(RESULTS_COPY))
        .context("failed to copy HVRESULTS out of the run's disk")
}

/// With `[esp] results`, the files listed, checks that the copy of HVRESULTS in `dir` holds them,
/// and that each `bootinfo.bin` among them is a record that hvloader could have written, of a
/// native boot if `native` lists it, else of a boot of hv, with the memory map that hv got if hv's
/// log of the boot on COM1, `com1`, says, and with the watchdog that its boot's hvloader.log, if
/// any, reports.
fn check_results(
    results: &Option<Vec<String>>,
    native: &[String],
    dir: &Path,
    com1: &str,
) -> Result<()> {
    let entries = boot_entries(com1);
    for file in results.iter().flatten() {
        let path = dir.join(RESULTS_COPY).join(file);
        ensure!(path.is_file(), "HVRESULTS lacks {file}");
        if path.file_name() == Some("bootinfo.bin".as_ref()) {
            let record = fs::read(&path).with_context(|| format!("failed to read {file}"))?;
            check_record(&record).with_context(|| format!("{file} isn't hvloader's record"))?;
            let native = native.contains(file);
            check_boot(&record, native)
                .with_context(|| format!("{file} isn't its boot's record"))?;
            let log = fs::read_to_string(path.with_file_name("hvloader.log")).ok();
            check_watchdog(&record, log.as_deref())
                .with_context(|| format!("{file}'s watchdog isn't its boot's"))?;
            if !native {
                check_map(
                    &record,
                    boot_dir(file).and_then(|boot| entries.get(boot)).copied(),
                )
                .with_context(|| format!("{file}'s memory map isn't hv's"))?;
            }
        }
    }
    Ok(())
}

/// The spaces of the readings in the section on the processor's own VT-d units.
const VTD_BASES: [u32; 2] = [Reading::CONFIG, Reading::MCHBAR];

/// Checks that `tag`'s section holds a reading of exactly the registers of `spaces` that `plan`
/// reads through its `read`, by their space and index, which gives each one's value from the
/// section: hvloader-core's own conditions, over the record's values.
fn check_readings(
    record: &Record<'_>,
    tag: Tag,
    spaces: &[u32],
    plan: impl FnOnce(&mut dyn FnMut(u32, u32) -> Result<u64>) -> Result<()>,
) -> Result<()> {
    let readings: BTreeMap<(u32, u32), u64> =
        (record.entries::<Reading>(tag).into_iter().flatten())
            .filter(|reading| spaces.contains(&reading.space))
            .map(|reading| ((reading.space, reading.index), reading.value))
            .collect();
    let mut read = BTreeSet::new();
    plan(&mut |space, index| {
        read.insert((space, index));
        (readings.get(&(space, index)).copied()).with_context(|| {
            format!(
                "its section {} lacks register {index:#x} of space {space}, which hvloader reads \
                 there",
                tag.0
            )
        })
    })?;
    if let Some((space, index)) = readings.keys().find(|register| !read.contains(*register)) {
        bail!(
            "its section {} reads register {index:#x} of space {space}, which hvloader doesn't \
             read there",
            tag.0
        );
    }
    Ok(())
}

/// [`check_readings`] of the MSRs in `tag`'s section.
fn check_msrs(
    record: &Record<'_>,
    tag: Tag,
    plan: impl FnOnce(&mut dyn FnMut(u32) -> Result<u64>) -> Result<()>,
) -> Result<()> {
    check_readings(record, tag, &[Reading::MSR], |read| {
        plan(&mut |index| read(Reading::MSR, index))
    })
}

/// hvloader's line on a boot whose TCO2_STS shows SECOND_TO_STS (its `Watchdog::find`).
const SECOND_TIMEOUT: &str =
    "hvloader: the platform's watchdog ran out a second time before this boot";

/// Checks the watchdog of a record from QEMU's q35, whose ICH9 TCO hvloader always finds: the record
/// has TCO2_STS as hvloader found it, whose SECOND_TO_STS is set where the boot's hvloader.log,
/// `log`, if there is one, says that the watchdog ran out a second time, and only there.
fn check_watchdog(file: &[u8], log: Option<&str>) -> Result<()> {
    let record = Record::parse(file).map_err(|error| anyhow!("{error:?}"))?;
    let tco2_sts = (record.reading(Tag::WATCHDOG, Reading::TCO, tco::TCO2_STS))
        .context("it lacks TCO2_STS, though q35 has the ICH9 TCO")?;
    if let Some(log) = log {
        ensure!(
            log.contains(SECOND_TIMEOUT) == (tco2_sts & tco::SECOND_TO_STS != 0),
            "its TCO2_STS's SECOND_TO_STS and its boot's hvloader.log disagree"
        );
    }
    Ok(())
}

/// The name of the boot's directory that holds `file`, a path in HVRESULTS, such as 0000 for
/// `boot/0000/bootinfo.bin`, by the path's components, so that another spelling of the same path,
/// such as `boot//0000/bootinfo.bin`, gives the same name.
fn boot_dir(file: &str) -> Option<&str> {
    let mut parts = Path::new(file).iter().map(|part| part.to_str());
    match (parts.next(), parts.next()) {
        (Some(Some("boot")), Some(Some(boot))) => Some(boot),
        _ => None,
    }
}

/// The memory map's entries that hv's BootInfo line reports in each boot's part of `com1`, by the
/// name of the boot's directory, which hvloader names first.
fn boot_entries(com1: &str) -> BTreeMap<&str, u64> {
    const BOOT: &str = r"hvloader: this boot's directory is HVRESULTS\boot\";
    let mut boot = None;
    let mut entries = BTreeMap::new();
    for line in com1.lines() {
        if let Some((_, name)) = line.split_once(BOOT) {
            boot = Some(name.trim());
        } else if let (Some(boot), Some(count)) = (boot, bootinfo_entries(line)) {
            entries.insert(boot, count);
        }
    }
    entries
}

/// The count of hv's `hv: BootInfo v<version>: <count> memory map entries`, if `line` is it, and
/// not the previous boot's replayed.
fn bootinfo_entries(line: &str) -> Option<u64> {
    let (_, rest) = line
        .trim_end()
        .strip_prefix("hv: BootInfo v")?
        .split_once(": ")?;
    rest.strip_suffix(" memory map entries")?.parse().ok()
}

/// Checks that a boot of hv's record, which [`check_record`] took, has as many memory map
/// descriptors as hv's log says that it got, `entries`, if the log says: a record whose write
/// changed the map, which ExitBootServices then took anew, doesn't.
fn check_map(file: &[u8], entries: Option<u64>) -> Result<()> {
    let Some(entries) = entries else {
        return Ok(());
    };
    let record = Record::parse(file).map_err(|error| anyhow!("{error:?}"))?;
    let map = record.memory_map().context("it has no memory map")?;
    let count = map.descriptors.len() as u64 / u64::from(map.descriptor_size);
    ensure!(
        count == entries,
        "it has {count} descriptors, but hv got {entries}: the map changed after its last write"
    );
    Ok(())
}

/// Checks that a `bootinfo.bin` that [`check_record`] took is a native boot's if `native`, with
/// the memory map alone, else a boot of hv's, with BootInfo.
fn check_boot(file: &[u8], native: bool) -> Result<()> {
    let record = Record::parse(file).map_err(|error| anyhow!("{error:?}"))?;
    let boot_info = record.section(Tag::BOOT_INFO).is_some();
    if native {
        ensure!(!boot_info, "a native boot's record has BootInfo");
    } else {
        ensure!(boot_info, "a boot of hv's record lacks BootInfo");
    }
    Ok(())
}

/// Checks a `bootinfo.bin`: it has a memory map of whole descriptors; CPUID's leaves 0 and
/// 80000000H, and no leaf past the last of its range, which they give, nor twice, and leaf 1 if
/// leaf 0 reaches it; a DMAR, if any, that parses, and a VT-d unit's registers and queue for each
/// of its DRHDs, in its order, or none without it, and neither VT-d section where hv refuses a
/// DRHD's register base; the VMX, lock, and MTRR readings, each in a space of its section's and
/// none twice, the host bridge's 64 configuration doublewords among the locks', and in each section
/// exactly the MSRs that hvloader-core's `record` module reads for the processor and the host
/// bridge that the record describes, IA32_MTRRCAP read alike in the locks' and the MTRRs'; exactly
/// the registers that place that host bridge's own VT-d units, by the same module; the TCO
/// as hvloader found it and as it armed it, with the timer running from at least 2 ticks and
/// NO_REBOOT clear, if hvloader found a TCO; on a boot of hv, this build's BootInfo, whose header
/// hv takes, which locates a map of that size and format, and the command line, which BootInfo
/// locates too, with its NUL; and the end marker.
fn check_record(file: &[u8]) -> Result<()> {
    let record = Record::parse(file).map_err(|error| anyhow!("{error:?}"))?;
    let map = record.memory_map().context("it has no memory map")?;
    let size = map.descriptor_size as usize;
    ensure!(
        size > 0 && map.descriptors.len().is_multiple_of(size),
        "its memory map isn't whole descriptors"
    );
    let last = record.cpuid(0, 0).context("it lacks CPUID's leaf 0")?.eax;
    let last_extended = (record.cpuid(0x8000_0000, 0))
        .context("it lacks CPUID's leaf 80000000H")?
        .eax;
    // hv reads leaves 1 and 7, whose bits decide which of the readings below the record must have,
    // and hvloader records each wherever leaf 0 reaches it.
    for leaf in [1, 7] {
        ensure!(
            last < leaf || record.cpuid(leaf, 0).is_some(),
            "it lacks CPUID's leaf {leaf}, which leaf 0 reaches"
        );
    }
    // One entry for each leaf and subleaf, so that the checks below read the only one.
    let mut leaves = BTreeSet::new();
    for entry in record.entries::<Cpuid>(Tag::CPUID).into_iter().flatten() {
        let last = if entry.leaf >= 0x8000_0000 {
            last_extended
        } else {
            last
        };
        ensure!(
            entry.leaf <= last,
            "it has CPUID's leaf {:#x}, past the last of its range",
            entry.leaf
        );
        ensure!(
            leaves.insert((entry.leaf, entry.subleaf)),
            "it has CPUID's leaf {:#x}, subleaf {:#x}, twice",
            entry.leaf,
            entry.subleaf
        );
    }
    // One unit's registers and queue for each DRHD of the DMAR, in its order, and none without one;
    // neither section where hv refuses a DRHD's register base, 0 or unaligned, at which hvloader
    // reads nothing.
    let drhds: Vec<u64> = match record.section(Tag::DMAR) {
        Some(table) => {
            let dmar = Dmar::parse(table).map_err(|error| anyhow!("its DMAR: {error:?}"))?;
            ensure!(
                dmar.header().length as usize == table.len(),
                "its DMAR's section has bytes past the table"
            );
            (dmar.structures())
                .filter_map(|structure| match structure {
                    RemappingStructure::Drhd(drhd) => Some(drhd.register_base),
                    _ => None,
                })
                .collect()
        }
        None => Vec::new(),
    };
    if drhds.iter().all(|&base| base != 0 && base & 0xfff == 0) {
        let units =
            (record.entries::<VtdUnit>(Tag::VTD)).context("it lacks section 8 of whole units")?;
        let queues = (record.entries::<VtdQueue>(Tag::VTD_QUEUES))
            .context("it lacks section 10 of whole queues")?;
        ensure!(
            units.map(|unit| unit.base).eq(drhds.iter().copied())
                && queues.map(|queue| queue.base).eq(drhds.iter().copied()),
            "its VT-d units aren't the DMAR's"
        );
    } else {
        ensure!(
            record.section(Tag::VTD).is_none() && record.section(Tag::VTD_QUEUES).is_none(),
            "it has VT-d units, though hv refuses a register base of its DMAR's"
        );
    }
    let sections: [(Tag, &[u32]); 4] = [
        (Tag::VMX, &[Reading::MSR]),
        (Tag::LOCKS, &[Reading::HOST_BRIDGE, Reading::MSR]),
        (Tag::MTRRS, &[Reading::MSR]),
        (Tag::VTD_BASES, &VTD_BASES),
    ];
    for (tag, spaces) in sections {
        let readings = (record.entries::<Reading>(tag))
            .with_context(|| format!("it lacks section {} of whole readings", tag.0))?;
        // One reading of each register, so that the checks below see every copy.
        let mut read = BTreeSet::new();
        for reading in readings {
            ensure!(
                spaces.contains(&reading.space),
                "its section {} has a reading in space {}",
                tag.0,
                reading.space
            );
            ensure!(
                read.insert((reading.space, reading.index)),
                "its section {} reads register {:#x} of space {} twice",
                tag.0,
                reading.index,
                reading.space
            );
        }
    }
    let dwords = (record.entries::<Reading>(Tag::LOCKS).into_iter().flatten())
        .filter(|reading| reading.space == Reading::HOST_BRIDGE)
        .map(|reading| reading.index);
    ensure!(
        dwords.eq((0..64).map(|dword| dword * 4)),
        "it lacks the host bridge's 64 configuration doublewords"
    );
    // Exactly the MSRs that hvloader reads in each section, by hvloader-core's own conditions over
    // the processor that CPUID's leaves 1 and 7 describe, zeros for a leaf past leaf 0's maximum,
    // and over the host bridge's IDs; and the locks' and the MTRRs' readings of IA32_MTRRCAP agree.
    let leaf = |number| record.cpuid(number, 0).unwrap_or_default();
    let (basic, structured) = (leaf(1), leaf(7));
    let cpu = Cpu {
        version: basic.eax,
        ecx: basic.ecx,
        edx: basic.edx,
        ecx7: structured.ecx,
        edx7: structured.edx,
    };
    let bridge = |offset: u8| {
        let value = record.reading(Tag::LOCKS, Reading::HOST_BRIDGE, offset.into());
        value.unwrap_or_default() as u32
    };
    let ids = bridge(0);
    check_msrs(&record, Tag::VMX, |read| vmx_msrs(&cpu, read))?;
    check_msrs(&record, Tag::LOCKS, |read| lock_msrs(&cpu, ids, read))?;
    check_msrs(&record, Tag::MTRRS, |read| mtrr_msrs(&cpu, read))?;
    check_readings(&record, Tag::VTD_BASES, &VTD_BASES, |read| {
        vtd_bases(bridge, read)
    })?;
    let cap = |tag| record.reading(tag, Reading::MSR, IA32_MTRRCAP);
    ensure!(
        cap(Tag::LOCKS) == cap(Tag::MTRRS),
        "its two readings of IA32_MTRRCAP differ"
    );
    // The watchdog's sections, where hvloader found a TCO: TCO1_STS, TCO2_STS, TCO1_CNT, and GCS
    // as it found them, then TCO1_CNT, TCO_TMR, and GCS as it left them once it armed the TCO,
    // with the timer running from the 2 to 1023 ticks that it programs and reads back, and
    // NO_REBOOT clear, since it hands over only so.
    let watchdog = |tag, expected: &[(u32, u32)]| -> Result<Vec<Reading>> {
        let readings: Vec<Reading> = (record.entries::<Reading>(tag))
            .with_context(|| {
                format!(
                    "its watchdog's section {} is missing, or isn't whole readings",
                    tag.0
                )
            })?
            .collect();
        ensure!(
            (readings.iter().map(|r| (r.space, r.index))).eq(expected.iter().copied()),
            "its watchdog's section {} isn't {expected:x?}",
            tag.0
        );
        Ok(readings)
    };
    if record.section(Tag::WATCHDOG).is_some() {
        let found = [
            (Reading::TCO, tco::TCO1_STS),
            (Reading::TCO, tco::TCO2_STS),
            (Reading::TCO, tco::TCO1_CNT),
            (Reading::RCBA, tco::GCS),
        ];
        watchdog(Tag::WATCHDOG, &found)?;
        let armed = [
            (Reading::TCO, tco::TCO1_CNT),
            (Reading::TCO, tco::TCO_TMR),
            (Reading::RCBA, tco::GCS),
        ];
        let armed = watchdog(Tag::WATCHDOG_ARMED, &armed)?;
        ensure!(
            armed[0].value & tco::TMR_HLT == 0 && armed[2].value & tco::NO_REBOOT == 0,
            "its watchdog wasn't armed: its timer is halted, or NO_REBOOT is set"
        );
        let ticks = armed[1].value & u64::from(TMR_TICKS);
        ensure!(
            ticks >= u64::from(MIN_TICKS),
            "its watchdog's timer holds {ticks} ticks, fewer than hvloader programs"
        );
    } else {
        ensure!(
            record.section(Tag::WATCHDOG_ARMED).is_none(),
            "it has an armed watchdog that hvloader didn't find"
        );
    }
    ensure!(record.complete(), "it lacks the end marker");
    let Some((_, info)) = record.boot_info() else {
        ensure!(
            record.section(Tag::BOOT_INFO).is_none(),
            "its BootInfo isn't this build's"
        );
        ensure!(
            record.section(Tag::CMDLINE).is_none(),
            "it has a command line without BootInfo"
        );
        return Ok(());
    };
    // hv's own header check (hv-boot's `info::check`).
    ensure!(
        (info.magic, info.version, info.size)
            == (
                BOOT_INFO_MAGIC,
                BOOT_INFO_VERSION,
                size_of::<BootInfo>() as u32
            ),
        "its BootInfo's header isn't one that hv takes"
    );
    let located = &info.memory_map;
    ensure!(
        (
            located.size,
            located.descriptor_size,
            located.descriptor_version
        ) == (
            map.descriptors.len() as u64,
            map.descriptor_size,
            map.descriptor_version
        ),
        "its BootInfo locates another memory map"
    );
    let cmdline = record
        .section(Tag::CMDLINE)
        .context("it has no command line")?;
    ensure!(
        info.root.cmdline.size.checked_add(1) == Some(cmdline.len() as u64)
            && cmdline.last() == Some(&0),
        "its command line isn't the one that its BootInfo locates"
    );
    Ok(())
}

/// Checks that each serial log holds its port's markers, in order.
fn check_markers(logs: &[String; 2], serial: &Serial) -> Result<()> {
    for ((log, text), markers) in LOGS.iter().zip(logs).zip([&serial.com1, &serial.com2]) {
        if let Some(marker) = first_missing(text, markers) {
            bail!("{log} lacks {marker:?}, or has it before an earlier marker");
        }
    }
    Ok(())
}

/// The first of `markers` that `log` doesn't contain after the ones before it.
fn first_missing<'a>(log: &str, markers: &'a [String]) -> Option<&'a str> {
    let mut rest = log;
    for marker in markers {
        match rest.find(marker.as_str()) {
            Some(at) => rest = &rest[at + marker.len()..],
            None => return Some(marker),
        }
    }
    None
}

/// Prints the end of each serial log in a readable form.
fn print_tails(dir: &Path, logs: &[String; 2]) {
    for (log, text) in LOGS.iter().zip(logs) {
        let lines: Vec<_> = text.lines().collect();
        eprintln!("--- the end of {}", dir.join(log).display());
        for line in &lines[lines.len().saturating_sub(TAIL_LINES)..] {
            eprintln!("{}", printable(line));
        }
    }
}

/// `line` without ANSI escape sequences (from the firmware's console) and control characters.
fn printable(line: &str) -> String {
    let mut text = String::new();
    let mut chars = line.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\x1b' {
            skip_escape(&mut chars);
        } else if !c.is_control() {
            text.push(c);
        }
    }
    text
}

/// Skips the rest of an escape sequence whose ESC `chars` just yielded (ECMA-48 and ECMA-35).
fn skip_escape(chars: &mut Peekable<Chars>) {
    match chars.next() {
        // A control sequence: parameter and intermediate bytes, then a final byte in '@'..='~'.
        Some('[') => {
            chars.find(|c| ('@'..='~').contains(c));
        }
        // A control string (OSC, DCS, SOS, PM, or APC), ended by BEL or by ST (ESC \).
        Some(']' | 'P' | 'X' | '^' | '_') => {
            while let Some(c) = chars.next() {
                if c == '\x07' || (c == '\x1b' && chars.next_if_eq(&'\\').is_some()) {
                    break;
                }
            }
        }
        // An nF sequence, such as a character set designation: intermediate bytes in ' '..='/',
        // then a final byte in '0'..='~'.
        Some(' '..='/') => {
            chars.find(|c| ('0'..='~').contains(c));
        }
        // Any other escape is ESC and one byte.
        _ => {}
    }
}

/// Boots `kernel` with `-kernel` under QEMU's own firmware: a bare-metal package's image, which
/// it enters through its PVH note, or a kernel image from the repository, which it boots through
/// the Linux boot protocol. hv, if it's among the packages, is built with the cargo features
/// `hv_features`.
fn boot_kernel(
    command: &mut Command,
    workspace: &Workspace,
    kernel: &Kernel,
    hv_features: &[String],
    release: bool,
    dir: &Path,
) -> Result<()> {
    let images = if kernel.package.is_some() || kernel.initrd.is_some() {
        build::build(workspace, release, hv_features)?
    } else {
        BTreeMap::new()
    };
    let image = |package: &str| {
        images
            .get(package)
            .with_context(|| format!("{package} isn't a bare-metal package"))
    };
    let elf = match (&kernel.package, &kernel.image, &kernel.manifest) {
        (Some(package), _, _) => image(package)?.clone(),
        (None, Some(path), _) => built(workspace, path)?,
        (None, None, Some(manifest)) => {
            build::build_crate(workspace, &workspace.root.join(manifest), release)?
        }
        (None, None, None) => bail!("[kernel] needs package, image, or manifest"),
    };
    command.arg("-kernel").arg(elf);
    if let Some(cmdline) = &kernel.cmdline {
        command.args(["-append", cmdline]);
    }
    if let Some(package) = &kernel.initrd {
        let path = image(package)?;
        let data = fs::read(path).with_context(|| format!("failed to read {}", path.display()))?;
        let flat =
            elf::flatten(&data).with_context(|| format!("failed to flatten {}", path.display()))?;
        fs::write(dir.join("initrd.img"), flat).context("failed to write the initrd")?;
        command.args(["-initrd", "initrd.img"]);
    }
    if let Some(path) = &kernel.initrd_image {
        command.arg("-initrd").arg(built(workspace, path)?);
    }
    Ok(())
}

/// The file at `path`, relative to the repository root, such as an image that `cargo xtask
/// images` builds.
fn built(workspace: &Workspace, path: &str) -> Result<PathBuf> {
    let file = workspace.root.join(path);
    ensure!(
        file.is_file(),
        "{path} doesn't exist: `cargo xtask images` builds the Linux images"
    );
    Ok(file)
}

/// Boots the scenario's ESP under OVMF, with a fresh copy of OVMF's variables in `dir`: from an
/// ESP disk, next to its root disk, if any, whose writes QEMU discards; or, with `[usb]`, from one
/// disk laid out as the bare-metal USB image, with its HVCHILD and HVRESULTS partitions, which the
/// run writes to `dir`.
fn boot_esp(
    command: &mut Command,
    workspace: &Workspace,
    scenario: &Scenario,
    args: &Args,
    qemu: &Path,
    dir: &Path,
) -> Result<()> {
    let release = args.release;
    let kvm = matches!(args.accel, Accel::Kvm);
    let files = match (scenario.usb.as_ref()).and_then(|usb| usb.ladder.as_deref()) {
        Some(plan) => ladder_files(workspace, scenario, plan, release, args.accel)?,
        None => {
            let mut files = esp_files(workspace, scenario, release, kvm)?;
            if let Some(why) = fixes::hidden(args.accel)
                && fixes::allow(&mut files)?
            {
                let name = &args.scenario;
                println!("{name}: its hv.toml sets unsafe_missing_microcode, since {why}");
            }
            files
        }
    };
    let esp = esp::build(&files)?;
    let firmware = qemu.join("share");
    fs::copy(firmware.join("edk2-i386-vars.fd"), dir.join("ovmf-vars.fd"))
        .context("failed to copy the OVMF variables")?;
    let code = firmware.join("edk2-x86_64-code.fd");
    let code = code.to_string_lossy().replace(',', ",,");
    let code = format!("if=pflash,format=raw,readonly=on,file={code}");
    command.args(["-drive", &code]);
    // Under nested KVM, OVMF's writes to its variables' flash hang a fair share of boots, and
    // read-only variables none (docs/ci.md, "KVM"): OVMF and hvloader go on without saving them.
    let vars = match args.accel {
        Accel::Kvm => "if=pflash,format=raw,readonly=on,file=ovmf-vars.fd",
        Accel::Whpx | Accel::Tcg => "if=pflash,format=raw,file=ovmf-vars.fd",
    };
    command.args(["-drive", vars]);
    if let Some(usb) = &scenario.usb {
        let root = scenario
            .root
            .as_ref()
            .context("a [usb] scenario needs a [root] disk")?;
        let disk = root_disk(workspace, root)?;
        let child = (usb.child.as_deref())
            .map(|path| built(workspace, path))
            .transpose()?;
        let stick = image::Stick {
            child: child.as_deref(),
            results: usb.results_mib << 20,
        };
        image::write_usb(&dir.join("usb.raw"), &esp, &disk, &stick, |_| Ok(()))?;
        command.args(["-drive", "if=none,id=usb,format=raw,file=usb.raw"]);
        match usb.bus {
            Bus::Usb => command.args([
                "-device",
                "qemu-xhci,id=xhci",
                "-device",
                "usb-storage,bus=xhci.0,drive=usb",
            ]),
            Bus::Nvme => command.args(["-device", "nvme,serial=hvusb,drive=usb"]),
        };
        return Ok(());
    }
    if scenario.esp.results.is_some() {
        image::write_esp_disk(&dir.join(RESULTS_DISK), &esp)?;
        command.args([
            "-drive",
            &format!("if=none,id=esp,format=raw,file={RESULTS_DISK}"),
        ]);
    } else {
        fs::write(dir.join("esp.img"), esp).context("failed to write the ESP image")?;
        command.args(["-drive", "if=none,id=esp,format=raw,file=esp.img"]);
    }
    command.args(["-device", "nvme,serial=hvesp,drive=esp"]);
    if let Some(root) = &scenario.root {
        let disk = root_disk(workspace, root)?;
        let disk = disk.to_string_lossy().replace(',', ",,");
        command.args([
            "-drive",
            &format!("if=none,id=root,format=raw,file={disk},snapshot=on"),
        ]);
        command.args(["-device", "nvme,serial=hvroot,drive=root"]);
    }
    if let Some(disk) = &scenario.local_disk {
        let image = local_image(local_images().as_deref(), disk).map_err(|why| anyhow!(why))?;
        // QEMU runs in the scenario's directory.
        let image = path::absolute(&image)
            .with_context(|| format!("failed to make {} absolute", image.display()))?;
        let image = image.to_string_lossy().replace(',', ",,");
        let format = disk.format.name();
        command.args([
            "-drive",
            &format!("if=none,id=local,format={format},file={image},snapshot=on"),
        ]);
        let serial = &disk.serial;
        command.args(["-device", &format!("nvme,serial={serial},drive=local")]);
    }
    Ok(())
}

/// The directory of the images that tools make outside the repository, such as the Windows
/// Server child's (docs/windows-images.md): `$HV_IMAGES_DIR` if it's set, else
/// `%LOCALAPPDATA%\hv\images` if that is.
fn local_images() -> Option<PathBuf> {
    match env::var_os("HV_IMAGES_DIR") {
        Some(dir) => Some(PathBuf::from(dir)),
        None => {
            env::var_os("LOCALAPPDATA").map(|local| PathBuf::from(local).join("hv").join("images"))
        }
    }
}

/// The `[local-disk]` image `disk`, in the local images' directory `images`, or, if it isn't
/// there, why the scenario is skipped.
fn local_image(images: Option<&Path>, disk: &LocalDisk) -> Result<PathBuf, String> {
    let images = images.ok_or("there's no local images' directory: set HV_IMAGES_DIR")?;
    let parts = Path::new(&disk.image).components();
    let image = parts.fold(images.to_path_buf(), |path, part| path.join(part));
    match image.is_file() {
        true => Ok(image),
        false => Err(format!(
            "{} isn't there: {} makes it",
            image.display(),
            disk.made_by
        )),
    }
}

/// The `[root]` disk's path, which must exist.
fn root_disk(workspace: &Workspace, root: &Root) -> Result<PathBuf> {
    let disk = workspace.root.join(&root.disk);
    ensure!(
        disk.is_file(),
        "{} is missing: cargo xtask images builds it",
        disk.display()
    );
    Ok(disk)
}

/// The ESP files of the ladder's stick whose default plan is the plan.toml at `plan`, relative to
/// the repository root, as `cargo xtask image usb --ladder` makes them: from the `[root]` disk's
/// kernel and initramfs, and target/images' minimal child. Under TCG, its root command lines end
/// with [`TCG_STICK_ARGS`].
fn ladder_files(
    workspace: &Workspace,
    scenario: &Scenario,
    plan: &str,
    release: bool,
    accel: Accel,
) -> Result<Vec<(String, Vec<u8>)>> {
    let root = (scenario.root.as_ref()).context("a [usb] scenario needs a [root] disk")?;
    let plan = image::ladder::Plan::read(workspace, &workspace.root.join(plan), release)?;
    let boot = workspace.root.join(&root.boot);
    let minimal = workspace.root.join("target").join("images").join("minimal");
    let extra = match accel {
        Accel::Tcg => TCG_STICK_ARGS,
        Accel::Whpx | Accel::Kvm => "",
    };
    image::stick_files(workspace, &boot, &minimal, release, Some(&plan), extra)
}

/// The files of the scenario's ESP, for a run under KVM if `kvm` (`[esp.kvm-files]`).
fn esp_files(
    workspace: &Workspace,
    scenario: &Scenario,
    release: bool,
    kvm: bool,
) -> Result<Vec<(String, Vec<u8>)>> {
    let images = build::build(workspace, release, &scenario.hv_features)?;
    let boot = scenario.esp.boot.as_deref().unwrap_or("hvloader");
    let mut files = esp::hv_files(&images, boot)?;
    if let Some(root) = &scenario.root {
        // A root on a USB stick boots with the stick's command line.
        let stick = (scenario.usb.as_ref()).is_some_and(|usb| usb.bus == Bus::Usb);
        files.extend(root_files(workspace, root, stick)?);
    }
    let esp_path = |path: &str| path.replace('\\', "/").trim_start_matches('/').to_owned();
    for (path, source) in &scenario.esp.files_for(kvm) {
        let source = workspace.root.join(source);
        let data =
            fs::read(&source).with_context(|| format!("failed to read {}", source.display()))?;
        files.push((esp_path(path), data));
    }
    // A kernel goes on the ESP as its flat image, which boots as a bzImage, and so does a payload,
    // which a driver hands to a partition.
    for (path, package) in scenario.esp.kernels.iter().chain(&scenario.esp.payloads) {
        let image = images
            .get(package)
            .with_context(|| format!("{package} isn't a bare-metal package"))?;
        let data =
            fs::read(image).with_context(|| format!("failed to read {}", image.display()))?;
        let flat = elf::flatten(&data)
            .with_context(|| format!("failed to flatten {}", image.display()))?;
        files.push((esp_path(path), flat));
    }
    for (path, package) in &scenario.esp.apps {
        let image = images
            .get(package)
            .with_context(|| format!("{package} isn't a bare-metal package"))?;
        let data =
            fs::read(image).with_context(|| format!("failed to read {}", image.display()))?;
        files.push((esp_path(path), data));
    }
    Ok(files)
}

/// The ESP files that boot the root disk's kernel: the kernel, its initramfs, and an hv.toml that
/// passes them the root's command line in a scenario, with the stick's arguments if `stick`
/// (`root_boot_files`), and sets the scenario's partition cap, if any, and SMT, if on.
fn root_files(workspace: &Workspace, root: &Root, stick: bool) -> Result<Vec<(String, Vec<u8>)>> {
    let boot = RootBoot::read(&workspace.root.join(&root.boot))?;
    root_boot_files(
        boot,
        stick,
        root.cmdline.as_deref(),
        root.partitions,
        root.smt,
    )
}

/// The ESP files that boot `boot`'s kernel and initramfs, with an hv.toml whose command line is the
/// disk's, then the arguments of the USB image's command line if `stick` (`image::STICK_ARGS`, which
/// keep the machine's internal disks down), then `no_timer_check`, then the scenario's arguments, if
/// any, one space apart, whose partition cap is `partitions`, if any, and which turns SMT on if
/// `smt` (`hv_toml`).
///
/// At boot, Linux checks that the PIT's ticks reach it through the I/O APIC: more than 4 must arrive
/// within 40,000,000,000/HZ TSC cycles, which it waits before it knows the TSC's frequency. Under
/// nested virtualization on a loaded host, QEMU's ticks can come that late, and the root then panics
/// with "IO-APIC + timer doesn't work!", although the route works. Only the scenarios skip the
/// check: the disk's own command line, which the bare-metal image boots with (`cargo xtask image
/// usb`), keeps it.
fn root_boot_files(
    boot: RootBoot,
    stick: bool,
    args: Option<&str>,
    partitions: Option<u32>,
    smt: bool,
) -> Result<Vec<(String, Vec<u8>)>> {
    let parts: Vec<&str> = [
        boot.cmdline.as_str(),
        if stick { image::STICK_ARGS } else { "" },
        "no_timer_check",
        args.unwrap_or_default(),
    ]
    .into_iter()
    .map(str::trim)
    .filter(|part| !part.is_empty())
    .collect();
    let toml = hv_toml(&parts.join(" "), partitions, smt)?;
    Ok(boot.files(toml))
}

/// hvloader's configuration for hv and a root kernel and initramfs on the ESP, with `cmdline`, with
/// hv's partition cap at `partitions`, the root's included, or at hv's default without it, and with
/// SMT on if `smt`. It keeps to the TOML subset that hvloader reads (hvloader-core's `toml`):
/// single-line strings only. QEMU's DMAR has no VT-d unit with INCLUDE_PCI_ALL, and its host bridge
/// has none of the lock bits that hv checks, so hv starts only with the unsafe, development-only
/// overrides.
fn hv_toml(cmdline: &str, partitions: Option<u32>, smt: bool) -> Result<String> {
    ensure!(
        !cmdline.chars().any(|c| c.is_ascii_control() && c != '\t'),
        "the root's command line has a control character, which hv.toml can't hold"
    );
    let cmdline = cmdline.replace('\\', r"\\").replace('"', r#"\""#);
    let partitions = partitions.map_or_else(String::new, |count| format!("partitions = {count}\n"));
    let smt = if smt { "smt = true\n" } else { "" };
    Ok(format!(
        r#"[hv]
image = '\EFI\hv\hv.elf'
unsafe_vtd_without_catch_all = true
unsafe_unlocked_platform = true
{partitions}{smt}
[root]
kernel = '\EFI\hv\vmlinuz'
initrd = '\EFI\hv\initramfs.img'
cmdline = "{cmdline}"
"#
    ))
}

/// Waits for `child` to exit, calling `poll` every 100 ms while it runs. Once `timeout` passes,
/// kills it and returns `None`.
fn wait(
    mut child: Child,
    timeout: Duration,
    mut poll: impl FnMut() -> Result<()>,
) -> Result<Option<ExitStatus>> {
    let deadline = Instant::now() + timeout;
    while Instant::now() < deadline {
        if let Some(status) = child.try_wait()? {
            return Ok(Some(status));
        }
        if let Err(error) = poll() {
            child.kill()?;
            child.wait()?;
            return Err(error);
        }
        thread::sleep(Duration::from_millis(100));
    }
    child.kill()?;
    child.wait()?;
    Ok(None)
}

/// Checks how QEMU ended, against `expected`: `exited` is its exit code, or `None` if it ran past
/// `timeout` seconds.
fn check_outcome(exited: Option<Option<i32>>, timeout: u64, expected: Exit) -> Result<()> {
    match exited {
        Some(code) => check_exit(code, expected),
        None => Err(anyhow!("timed out after {timeout}s")),
    }
}

/// Checks QEMU's exit code: a guest that writes `value` to isa-debug-exit makes QEMU exit with
/// `(value << 1) | 1`, and one that powers off, or resets under `-no-reboot`, with 0. Codes from
/// 0xC0000000 up are Windows NTSTATUS errors: QEMU itself failed.
fn check_exit(code: Option<i32>, expected: Exit) -> Result<()> {
    const NTSTATUS_ERROR: u32 = 0xc000_0000;
    let wanted = match expected {
        Exit::DebugExit(value) => format!("{value:#x}"),
        Exit::Shutdown => "a power-off or a reset".to_owned(),
    };
    match (code.map(i32::cast_unsigned), expected) {
        (Some(0), Exit::Shutdown) => Ok(()),
        (Some(code), Exit::DebugExit(value)) if code == (u32::from(value) << 1) | 1 => Ok(()),
        (Some(0), Exit::DebugExit(_)) => {
            bail!("the guest reset or powered off without writing isa-debug-exit")
        }
        (Some(code), _) if code >= NTSTATUS_ERROR => bail!("QEMU failed (exit code {code:#x})"),
        (Some(code), _) if code & 1 == 1 && code != 1 => bail!(
            "the guest wrote {:#x} to isa-debug-exit, expected {wanted}",
            code >> 1
        ),
        (code, _) => bail!("QEMU failed (exit code {code:?})"),
    }
}

/// The major, minor, and micro version in `qemu --version` output. A release candidate, numbered
/// x.y.90 and up, counts as the release it precedes.
fn version(output: &str) -> Option<(u32, u32, u32)> {
    let words = output.split_whitespace();
    let version = words.skip_while(|&word| word != "version").nth(1)?;
    let mut numbers = version.split('.').map(str::parse::<u32>);
    let (major, minor) = (numbers.next()?.ok()?, numbers.next()?.ok()?);
    let micro = numbers.next().and_then(Result::ok).unwrap_or(0);
    Some(if micro >= 90 {
        (major, minor + 1, 0)
    } else {
        (major, minor, micro)
    })
}

/// Whether the AMD IOMMU of QEMU `version` walks an entry that maps a 2 MiB or 1 GiB page with Next
/// Level 0, as hv writes them, as that page. QEMU 10.2.0 to 10.2.3, 11.0.0, and 11.0.1 walk it as a
/// page of the level below, 4 KiB or 2 MiB, so a DMA into the large page reaches its first 4 KiB or
/// 2 MiB, without a fault, until QEMU commit 786550e2d3. Before 10.2, the AMD IOMMU has no
/// dma-remap.
fn walks_large_pages((major, minor, micro): (u32, u32, u32)) -> bool {
    match (major, minor) {
        (10, 2) => micro >= 4,
        (11, 0) => micro >= 2,
        _ => (major, minor) >= (11, 1),
    }
}

#[cfg(test)]
mod tests;
