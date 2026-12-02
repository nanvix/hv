//! `cargo xtask qemu <scenario>`: boots a scenario in QEMU and checks its outcome (docs/PLAN.md
//! sections 7.4 and 8.2).

mod scenario;

use std::env::consts::EXE_SUFFIX;
use std::fs;
use std::path::Path;
use std::process::{Child, Command, ExitStatus, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use anyhow::{Context, Result, bail};

use self::scenario::Scenario;
use crate::workspace::Workspace;
use crate::{build, esp, tools};

#[derive(clap::Args)]
pub struct Args {
    /// The scenario: tests/scenarios/<SCENARIO>.toml
    scenario: String,
    /// The accelerator; scenarios that need VT-x run only on WHPX
    #[arg(long, value_enum, default_value_t = Accel::Whpx)]
    accel: Accel,
    /// Boot the release images
    #[arg(long)]
    release: bool,
}

#[derive(Clone, Copy, clap::ValueEnum)]
enum Accel {
    Whpx,
    Tcg,
}

pub fn run(workspace: &Workspace, args: &Args) -> Result<()> {
    let name = &args.scenario;
    let scenarios = workspace.root.join("tests").join("scenarios");
    let scenario = Scenario::load(&scenarios.join(format!("{name}.toml")))?;
    // Hiding VMX also keeps OVMF from writing IA32_FEATURE_CONTROL, which faults under WHPX.
    let (accel, cpu) = match (args.accel, scenario.vmx) {
        (Accel::Whpx, true) => ("whpx", "host"),
        (Accel::Whpx, false) => ("whpx", "host,-vmx"),
        (Accel::Tcg, false) => ("tcg", "max"),
        (Accel::Tcg, true) => bail!("{name} needs VT-x, which only WHPX provides"),
    };
    let qemu = tools::dir(workspace, "qemu", None)?;
    let dir = workspace.root.join("target").join("qemu").join(name);
    fs::create_dir_all(&dir).with_context(|| format!("failed to create {}", dir.display()))?;
    write_esp(workspace, &scenario, args.release, &dir)?;
    let firmware = qemu.join("share");
    fs::copy(firmware.join("edk2-i386-vars.fd"), dir.join("ovmf-vars.fd"))
        .context("failed to copy the OVMF variables")?;
    let mut command = Command::new(qemu.join(format!("qemu-system-x86_64{EXE_SUFFIX}")));
    command.current_dir(&dir).stdin(Stdio::null());
    command.args(["-accel", accel, "-machine", "q35", "-cpu", cpu]);
    command.args(["-smp", &scenario.smp.unwrap_or(1).to_string()]);
    command.args(["-m", &format!("{}M", scenario.memory_mib.unwrap_or(512))]);
    let code = firmware.join("edk2-x86_64-code.fd");
    let code = code.to_string_lossy().replace(',', ",,");
    let code = format!("if=pflash,format=raw,readonly=on,file={code}");
    command.args(["-drive", &code]);
    command.args(["-drive", "if=pflash,format=raw,file=ovmf-vars.fd"]);
    // intel-iommu must come before the other PCI devices.
    command.args(["-device", "intel-iommu,intremap=off"]);
    command.args(["-drive", "if=none,id=esp,format=raw,file=esp.img"]);
    command.args(["-device", "nvme,serial=hvesp,drive=esp", "-nic", "none"]);
    // COM1 is hv's console, and COM2 the root's (docs/PLAN.md section 4.7).
    command.args(["-serial", "file:hv.log", "-serial", "file:root.log"]);
    command.args(["-device", "isa-debug-exit,iobase=0xf4,iosize=0x04"]);
    command.args(["-display", "none", "-monitor", "none", "-no-reboot"]);
    command.args(&scenario.qemu_args);
    let child = command.spawn().context("failed to start QEMU")?;
    let Some(status) = wait(child, Duration::from_secs(scenario.timeout_secs))? else {
        bail!("{name} timed out after {}s", scenario.timeout_secs);
    };
    check_exit(status.code(), scenario.debug_exit).with_context(|| format!("{name} failed"))?;
    println!("{name} passed");
    Ok(())
}

/// Writes the scenario's ESP image to `dir/esp.img`.
fn write_esp(workspace: &Workspace, scenario: &Scenario, release: bool, dir: &Path) -> Result<()> {
    let images = build::build(workspace, release)?;
    let boot = scenario.esp.boot.as_deref().unwrap_or("hvloader");
    let mut files = esp::hv_files(&images, boot)?;
    for (path, source) in &scenario.esp.files {
        let source = workspace.root.join(source);
        let data =
            fs::read(&source).with_context(|| format!("failed to read {}", source.display()))?;
        let path = path.replace('\\', "/");
        files.push((path.trim_start_matches('/').to_owned(), data));
    }
    fs::write(dir.join("esp.img"), esp::build(&files)?).context("failed to write the ESP image")
}

/// Waits for `child` to exit. Once `timeout` passes, kills it and returns `None`.
fn wait(mut child: Child, timeout: Duration) -> Result<Option<ExitStatus>> {
    let deadline = Instant::now() + timeout;
    while Instant::now() < deadline {
        if let Some(status) = child.try_wait()? {
            return Ok(Some(status));
        }
        thread::sleep(Duration::from_millis(100));
    }
    child.kill()?;
    child.wait()?;
    Ok(None)
}

/// Checks QEMU's exit code: a guest that writes `value` to isa-debug-exit makes QEMU exit with
/// `(value << 1) | 1`.
fn check_exit(code: Option<i32>, expected: u8) -> Result<()> {
    let expected = u32::from(expected);
    match code.map(i32::cast_unsigned) {
        Some(code) if code == (expected << 1) | 1 => Ok(()),
        Some(0) => bail!("the guest reset or powered off without writing isa-debug-exit"),
        Some(code) if code & 1 == 1 && code != 1 => bail!(
            "the guest wrote {:#x} to isa-debug-exit, expected {expected:#x}",
            code >> 1
        ),
        code => bail!("QEMU failed (exit code {code:?})"),
    }
}

#[cfg(test)]
mod tests;
