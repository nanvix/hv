//! The scenario format (tests/scenarios/README.md).

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use anyhow::{Context, Result, ensure};
use serde::Deserialize;

/// How to boot a scenario, and what passing means.
#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct Scenario {
    /// Whether the guest needs VT-x, which only WHPX provides.
    #[serde(default)]
    pub vmx: bool,
    pub timeout_secs: u64,
    /// The value that the guest writes to isa-debug-exit when it passes.
    pub debug_exit: u8,
    pub smp: Option<u32>,
    pub memory_mib: Option<u32>,
    /// Cargo features to build hv with, such as a test hook.
    #[serde(default)]
    pub hv_features: Vec<String>,
    #[serde(default)]
    pub qemu_args: Vec<String>,
    #[serde(default)]
    pub esp: Esp,
    #[serde(default)]
    pub serial: Serial,
}

/// The text that each serial log must contain, in order, for the scenario to pass.
#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Serial {
    #[serde(default)]
    pub com1: Vec<String>,
    #[serde(default)]
    pub com2: Vec<String>,
}

/// The ESP's contents besides hv.
#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Esp {
    /// The bare-metal package that boots as `\EFI\BOOT\BOOTX64.EFI` (default: hvloader).
    pub boot: Option<String>,
    /// More files: each ESP path, with its source path relative to the repository root.
    #[serde(default)]
    pub files: BTreeMap<String, String>,
}

impl Scenario {
    pub fn load(path: &Path) -> Result<Self> {
        let text = fs::read_to_string(path)
            .with_context(|| format!("failed to read {}", path.display()))?;
        Self::parse(&text).with_context(|| format!("failed to parse {}", path.display()))
    }

    /// Parses and checks a scenario, with its hv features sorted and deduplicated, so that equal
    /// sets build hv the same way.
    pub(super) fn parse(text: &str) -> Result<Self> {
        let mut scenario: Self = toml::from_str(text)?;
        // QEMU's own errors exit with 1, as debug-exit 0 would, and POSIX keeps 8 bits of status.
        ensure!(
            (1..0x80).contains(&scenario.debug_exit),
            "debug-exit must be in 0x01..=0x7f"
        );
        for feature in &scenario.hv_features {
            ensure!(
                !feature.is_empty()
                    && feature
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_'),
                "hv-features: {feature:?} isn't the name of one of hv's cargo features"
            );
        }
        scenario.hv_features.sort();
        scenario.hv_features.dedup();
        Ok(scenario)
    }
}
