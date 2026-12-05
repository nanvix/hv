//! The unattended ladder's stick (docs/bare-metal.md, "Unattended runs"): `cargo xtask image usb
//! --ladder <plan>` gives the USB image hvloader's `[ladder]`, the stick's default plan, a build of
//! hv for each variant that the plan names, and the records of what it built.

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, bail};
use serde::Serialize;

use crate::workspace::Workspace;
use crate::{build, process};

/// How long the platform's watchdog runs from hvloader's hand-over, before the OS takes it over.
const WATCHDOG_SECONDS: u16 = 600;

/// What every boot of the stick adds to the root's command line: systemd arms the platform's
/// watchdog (Linux's iTCO_wdt) for 2 minutes, and feeds it while it runs and through a reboot.
const WATCHDOG_ARGS: &str = "systemd.watchdog_sec=120";

/// What the stick's native boots add, for the probe (root/hv-bm-probe): reads of the firmware's
/// ACPI regions through /dev/mem (`iomem=relaxed`), and Linux's own VT-d driver, which lists the
/// units in sysfs, with devices in pass-through (`intel_iommu=on iommu=pt`).
const NATIVE_ARGS: &str = "iomem=relaxed intel_iommu=on iommu=pt";

/// The stick's default plan, and the builds of hv that it names.
pub struct Plan {
    /// The plan's text, which the stick holds as `\EFI\hv\plan.toml`.
    text: String,
    /// hvloader's limit on the boots that HVRESULTS holds: twice the plan's.
    max_boots: u16,
    /// The variants that the plan's steps name, in the order that they first appear.
    variants: Vec<Variant>,
}

/// A variant's build of hv: its profile, and its cargo features.
#[derive(Debug, PartialEq, Eq)]
struct Variant {
    name: String,
    release: bool,
    features: Vec<String>,
}

impl Plan {
    /// Reads the plan in `path` (docs/bare-metal.md, "The plan"), for an image built with the
    /// release profile if `release`.
    pub fn read(workspace: &Workspace, path: &Path, release: bool) -> Result<Self> {
        let text = fs::read_to_string(path)
            .with_context(|| format!("failed to read {}", path.display()))?;
        let manifest = workspace.root.join("hv").join("Cargo.toml");
        let manifest = fs::read_to_string(&manifest)
            .with_context(|| format!("failed to read {}", manifest.display()))?;
        let manifest: toml::Table = manifest.parse().context("hv's Cargo.toml")?;
        let features = (manifest.get("features").and_then(toml::Value::as_table))
            .map(|features| features.keys().cloned().collect())
            .unwrap_or_default();
        Self::new(text, release, &features).with_context(|| format!("{}", path.display()))
    }

    /// The plan in `text`, if the runner takes it, with its variants. `release` and `debug` are
    /// hv's two profiles, without features; any other variant is the cargo feature of hv that
    /// it's named after, one of `features`, in the image's profile, `release` or not.
    fn new(text: String, release: bool, features: &BTreeSet<String>) -> Result<Self> {
        let plan = hv_bm::plan::Plan::parse(&text)?;
        let mut variants: Vec<Variant> = Vec::new();
        for name in plan.steps.iter().filter_map(|step| step.variant.as_deref()) {
            if variants.iter().any(|variant| variant.name == name) {
                continue;
            }
            let (release, features) = match name {
                "release" => (true, Vec::new()),
                "debug" => (false, Vec::new()),
                _ if features.contains(name) => (release, vec![name.to_owned()]),
                _ => {
                    bail!("the variant {name} is neither release, debug, nor one of hv's features")
                }
            };
            let name = name.to_owned();
            variants.push(Variant {
                name,
                release,
                features,
            });
        }
        // hvloader's limit counts every boot, a lost one too, and its 4-digit directories end at
        // 9999.
        let max_boots = plan.max_boots.saturating_mul(2).min(9999);
        Ok(Self {
            text,
            max_boots: u16::try_from(max_boots).expect("at most 9999"),
            variants,
        })
    }

    /// The stick's `\EFI\hv\hv.toml`: the USB image's, with the native boots' arguments on the
    /// root's command line `cmdline`, and hvloader's `[ladder]`, whose default stage is native.
    pub fn hv_toml(&self, cmdline: &str) -> Result<String> {
        let toml = super::hv_toml(&format!("{cmdline} {NATIVE_ARGS} {WATCHDOG_ARGS}"))?;
        Ok(format!(
            "{toml}\n[ladder]\ndefault = \"native\"\nwatchdog_seconds = {WATCHDOG_SECONDS}\n\
             max_boots = {}\n",
            self.max_boots
        ))
    }

    /// The stick's other files: the plan, `image.json`, and each variant's directory, with the
    /// root's command line `cmdline`. Builds hv for each variant.
    pub fn files(&self, workspace: &Workspace, cmdline: &str) -> Result<Vec<(String, Vec<u8>)>> {
        let (commit, dirty) = checkout(&workspace.root)?;
        let target = (workspace.bare_metal())
            .find_map(|(package, target)| (package.name == "hv").then(|| target.to_owned()))
            .context("the workspace has no hv")?;
        let image = Build {
            format: 1,
            commit: &commit,
            dirty,
            profile: None,
            features: None,
        };
        let mut files = vec![
            (
                "EFI/hv/plan.toml".to_owned(),
                self.text.clone().into_bytes(),
            ),
            ("EFI/hv/image.json".to_owned(), record(&image)?),
        ];
        for variant in &self.variants {
            // Every build of hv has the same path, so each is read before the next.
            let elf =
                build::build_package(workspace, "hv", &target, variant.release, &variant.features)?;
            let elf =
                fs::read(&elf).with_context(|| format!("failed to read {}", elf.display()))?;
            let build = Build {
                profile: Some(if variant.release { "release" } else { "dev" }),
                features: Some(&variant.features),
                ..image
            };
            let dir = format!("EFI/hv/v/{}", variant.name);
            files.push((format!("{dir}/hv.elf"), elf));
            let toml = variant_toml(cmdline, &variant.name)?;
            files.push((format!("{dir}/hv.toml"), toml.into_bytes()));
            files.push((format!("{dir}/build.json"), record(&build)?));
        }
        Ok(files)
    }
}

/// The variant `variant`'s `\EFI\hv\v\<variant>\hv.toml`: its own build of hv, which logs in full
/// and shows its panic screen for 10 seconds, and the root's command line `cmdline`, with the
/// stage and the variant that the runner reads.
fn variant_toml(cmdline: &str, variant: &str) -> Result<String> {
    let cmdline = format!("{cmdline} {WATCHDOG_ARGS} hv.bm.stage=hv hv.bm.variant={variant}");
    let cmdline = super::toml_string(&cmdline)?;
    Ok(format!(
        r#"# hvloader's configuration for the variant {variant} on the bare-metal ladder's stick
# (docs/bare-metal.md, "Unattended runs"), which the one-shot `hv {variant}` boots. Like the
# stick's own hv.toml, it has no development-only settings; the stick's [ladder] is there.
[hv]
image = '\EFI\hv\v\{variant}\hv.elf'
log = "debug"
panic_seconds = 10

[root]
kernel = '\EFI\hv\vmlinuz'
initrd = '\EFI\hv\initramfs.img'
cmdline = "{cmdline}"
"#
    ))
}

/// `image.json`, or a variant's `build.json` with its profile and features (docs/bare-metal.md,
/// "The stick").
#[derive(Clone, Copy, Serialize)]
struct Build<'a> {
    format: u32,
    commit: &'a str,
    dirty: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    profile: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    features: Option<&'a [String]>,
}

/// `build`'s JSON.
fn record(build: &Build) -> Result<Vec<u8>> {
    let mut text = serde_json::to_string_pretty(build)?;
    text.push('\n');
    Ok(text.into_bytes())
}

/// The checkout's commit, and whether its tree has changes beyond it, untracked files included,
/// which a build may take in too.
fn checkout(root: &Path) -> Result<(String, bool)> {
    let git = |args: &[&str]| -> Result<String> {
        let mut git = Command::new("git");
        git.arg("-C").arg(root).args(args);
        Ok(String::from_utf8_lossy(&process::stdout(&mut git)?)
            .trim()
            .to_owned())
    };
    let commit = git(&["rev-parse", "HEAD"])?;
    let changes = git(&["status", "--porcelain", "--untracked-files=normal"])?;
    Ok((commit, !changes.is_empty()))
}

#[cfg(test)]
mod tests;
