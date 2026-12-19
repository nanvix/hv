// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Partition manifests: one TOML file per child partition, `<name>.toml` in
//! `/etc/hv/partitions` (docs/hvctl.md).

use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use serde::Deserialize;

/// Where the manifests are.
pub const DIR: &str = "/etc/hv/partitions";

/// A child partition: its VMM, its resources, and how it boots.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    /// The partition's name, which names its manifest and its systemd service. It defaults to
    /// the manifest file's name.
    pub name: Option<String>,
    #[serde(default)]
    pub vmm: Vmm,
    #[serde(default = "one")]
    pub vcpus: u32,
    pub memory_mib: u64,
    /// The CPUs that the VMM's threads run on, as a list such as `"4-5,8"`.
    pub vp_cpus: Option<String>,
    /// Whether the partition starts at boot.
    #[serde(default)]
    pub autostart: bool,
    /// What the partition's service does when the guest resets: end, or start the partition
    /// again (docs/hvctl.md, "Restarts").
    #[serde(default)]
    pub on_reset: OnReset,
    /// With `on_reset = "restart"`, the restart limit: within any hour, systemd starts the service
    /// at most `max_restarts + 1` times, the start that was asked for included, then fails it.
    pub max_restarts: Option<u32>,
    pub boot: Boot,
    #[serde(default, rename = "disk")]
    pub disks: Vec<Disk>,
    #[serde(default, rename = "nic")]
    pub nics: Vec<Nic>,
    /// More arguments for the VMM.
    #[serde(default)]
    pub args: Vec<String>,
}

#[derive(Clone, Copy, Debug, Default, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum Vmm {
    /// OpenVMM, with its hv backend.
    #[default]
    Openvmm,
    /// hv-testvmm, which runs flat test payloads.
    Testvmm,
}

/// What a partition's service does when the guest resets, which its VMM reports by exiting with
/// `vmm::RESET_STATUS`.
#[derive(Clone, Copy, Debug, Default, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum OnReset {
    /// The service ends, and fails with the VMM's status.
    #[default]
    Stop,
    /// systemd starts the partition again, a new one, within `max_restarts`' limit.
    Restart,
}

/// The restart limit of a partition with `on_reset = "restart"`, unless its manifest
/// says otherwise: a Windows update's reboots fit, and a boot loop stops within the hour.
pub const MAX_RESTARTS: u32 = 5;

#[derive(Debug, Deserialize)]
#[serde(tag = "mode", rename_all = "lowercase", deny_unknown_fields)]
pub enum Boot {
    /// A Linux kernel, booted directly (OpenVMM).
    Direct {
        kernel: PathBuf,
        initrd: Option<PathBuf>,
        cmdline: Option<String>,
    },
    /// UEFI firmware, such as OpenVMM's `mu_msvm` build (OpenVMM).
    Uefi { firmware: PathBuf },
    /// A flat test payload (hv-testvmm).
    Flat { image: PathBuf },
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Disk {
    pub path: PathBuf,
    #[serde(default)]
    pub read_only: bool,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Nic {
    /// OpenVMM's network backend, such as `consomme` (user-mode NAT).
    pub backend: String,
}

fn one() -> u32 {
    1
}

impl Manifest {
    /// Parses a manifest, whose file is `<file_name>.toml`, and checks it.
    pub fn parse(text: &str, file_name: &str) -> Result<Self> {
        let mut manifest: Self = toml::from_str(text)?;
        let name = manifest.name.get_or_insert_with(|| file_name.to_owned());
        check_name(name)?;
        manifest.check()?;
        Ok(manifest)
    }

    /// Reads and checks the manifest of the partition `name` in `dir`.
    pub fn load(dir: &Path, name: &str) -> Result<Self> {
        check_name(name)?;
        let path = dir.join(format!("{name}.toml"));
        let text = fs::read_to_string(&path)
            .with_context(|| format!("failed to read {}", path.display()))?;
        let manifest = Self::parse(&text, name)
            .with_context(|| format!("invalid manifest {}", path.display()))?;
        ensure!(
            manifest.name() == name,
            "{} names the partition {:?}",
            path.display(),
            manifest.name()
        );
        Ok(manifest)
    }

    pub fn name(&self) -> &str {
        self.name.as_deref().unwrap_or_default()
    }

    /// The CPUs in `vp_cpus`.
    pub fn vp_cpus(&self) -> Result<Option<Vec<usize>>> {
        self.vp_cpus.as_deref().map(cpu_list).transpose()
    }

    /// The restart limit when the guest resets (`max_restarts`): none, unless
    /// `on_reset = "restart"`.
    pub fn restarts(&self) -> Option<u32> {
        (self.on_reset == OnReset::Restart).then(|| self.max_restarts.unwrap_or(MAX_RESTARTS))
    }

    /// The backend that `args` names for OpenVMM, with its options, such as
    /// `hv:stimer_floor_ms=0`, from `--hypervisor <spec>` or `--hypervisor=<spec>`.
    pub fn hypervisor(&self) -> Result<Option<&str>> {
        let mut spec = None;
        let mut args = self.args.iter();
        while let Some(arg) = args.next() {
            let value = if arg == "--hypervisor" {
                args.next().context("--hypervisor has no value")?.as_str()
            } else if let Some(value) = arg.strip_prefix("--hypervisor=") {
                value
            } else {
                continue;
            };
            ensure!(spec.is_none(), "args sets --hypervisor twice");
            spec = Some(value);
        }
        Ok(spec)
    }

    fn check(&self) -> Result<()> {
        ensure!(self.vcpus >= 1, "vcpus must be at least 1");
        ensure!(self.memory_mib >= 1, "memory_mib must be at least 1");
        self.vp_cpus()?;
        if let Some(restarts) = self.max_restarts {
            ensure!(
                self.on_reset == OnReset::Restart,
                "max_restarts needs on_reset = \"restart\""
            );
            ensure!(
                (1..=100).contains(&restarts),
                "max_restarts must be 1 to 100"
            );
        }
        match (self.vmm, &self.boot) {
            (Vmm::Testvmm, Boot::Flat { .. }) => {
                ensure!(self.vcpus == 1, "hv-testvmm runs one VP");
                ensure!(
                    self.disks.is_empty() && self.nics.is_empty(),
                    "hv-testvmm has no disks or NICs"
                );
            }
            (Vmm::Openvmm, Boot::Direct { .. } | Boot::Uefi { .. }) => {
                if let Some(spec) = self.hypervisor()? {
                    let backend = spec.split_once(':').map_or(spec, |(backend, _)| backend);
                    ensure!(
                        backend == "hv",
                        "the root runs OpenVMM's hv backend only, not --hypervisor {spec:?}"
                    );
                }
            }
            (Vmm::Testvmm, _) => bail!("hv-testvmm boots only flat payloads (mode = \"flat\")"),
            (Vmm::Openvmm, _) => bail!("OpenVMM boots \"direct\" or \"uefi\", not flat payloads"),
        }
        let mut paths: Vec<&Path> = (self.disks.iter())
            .map(|disk| disk.path.as_path())
            .collect();
        if let Boot::Uefi { firmware } = &self.boot {
            paths.push(firmware);
        }
        // OpenVMM takes these paths inside option strings, whose syntax reserves these characters.
        for path in &paths {
            ensure!(
                !path.to_string_lossy().contains([',', ';', '[', ']']),
                "{} has a character that OpenVMM's options reserve: ',', ';', '[', or ']'",
                path.display()
            );
        }
        match &self.boot {
            Boot::Direct { kernel, initrd, .. } => {
                paths.push(kernel);
                paths.extend(initrd.as_deref());
            }
            Boot::Uefi { .. } => {}
            Boot::Flat { image } => paths.push(image),
        }
        for path in paths {
            ensure!(
                path.is_absolute(),
                "{} isn't an absolute path",
                path.display()
            );
        }
        Ok(())
    }
}

/// Checks a partition's name: 1 to 64 ASCII letters, digits, `-`, and `_`, from a letter or a
/// digit, so that it names a file and a systemd service as it is.
pub fn check_name(name: &str) -> Result<()> {
    let valid = (1..=64).contains(&name.len())
        && name.starts_with(|c: char| c.is_ascii_alphanumeric())
        && (name.chars()).all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_');
    ensure!(
        valid,
        "invalid partition name {name:?}: use letters, digits, '-', and '_'"
    );
    Ok(())
}

/// The CPUs in a list such as `"0-3,8"`, sorted, without duplicates, each below the number that a
/// CPU affinity mask holds.
fn cpu_list(list: &str) -> Result<Vec<usize>> {
    let mut cpus = Vec::new();
    for range in list.split(',') {
        let invalid = || format!("invalid CPU list {list:?}");
        let (first, last) = range.split_once('-').unwrap_or((range, range));
        let first: usize = first.trim().parse().with_context(invalid)?;
        let last: usize = last.trim().parse().with_context(invalid)?;
        ensure!(
            first <= last && last < libc::CPU_SETSIZE as usize,
            "{}",
            invalid()
        );
        cpus.extend(first..=last);
    }
    cpus.sort_unstable();
    cpus.dedup();
    Ok(cpus)
}

#[cfg(test)]
mod tests;
