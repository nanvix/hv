//! External tools, pinned in tools/versions.toml and installed by tools/setup-windows.ps1 under
//! `%LOCALAPPDATA%\hv\tools\<tool>\<version>`.

use std::env;
use std::fs;
use std::path::{self, PathBuf};

use anyhow::{Context, Result, ensure};

use crate::workspace::Workspace;

/// The directory that holds `tool`: `$HV_<TOOL>_DIR` if it's set, else
/// `%LOCALAPPDATA%\hv\tools\<tool>\<version>\<subdir>`. It's absolute, because the tools run in
/// other working directories.
pub fn dir(workspace: &Workspace, tool: &str, subdir: Option<&str>) -> Result<PathBuf> {
    let var = format!("HV_{}_DIR", tool.to_uppercase());
    let dir = match env::var_os(&var) {
        Some(dir) => PathBuf::from(dir),
        None => {
            let local = env::var_os("LOCALAPPDATA")
                .with_context(|| format!("LOCALAPPDATA isn't set: set {var}"))?;
            let version = pin(workspace, &format!("{tool}.version"))?;
            let mut dir = PathBuf::from(local);
            dir.extend(["hv", "tools", tool, &version]);
            dir.extend(subdir);
            dir
        }
    };
    ensure!(
        dir.is_dir(),
        "{tool} isn't in {}: install it with tools/setup-windows.ps1, or set {var}",
        dir.display()
    );
    path::absolute(&dir).with_context(|| format!("failed to make {} absolute", dir.display()))
}

/// The value that tools/versions.toml pins for `key`, written `<section>.<name>`.
pub fn pin(workspace: &Workspace, key: &str) -> Result<String> {
    let path = workspace.root.join("tools").join("versions.toml");
    let text =
        fs::read_to_string(&path).with_context(|| format!("failed to read {}", path.display()))?;
    let pins: toml::Table =
        toml::from_str(&text).with_context(|| format!("failed to parse {}", path.display()))?;
    let (section, name) = key.split_once('.').unwrap_or((key, ""));
    let value = pins
        .get(section)
        .and_then(|section| section.get(name))
        .and_then(toml::Value::as_str);
    value
        .map(str::to_owned)
        .with_context(|| format!("{} pins no {key}", path.display()))
}

#[cfg(test)]
mod tests;
