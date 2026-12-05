//! `cargo xtask build`: the bare-metal images.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use serde_json::Value;

use crate::process;
use crate::workspace::Workspace;

#[derive(clap::Args)]
pub struct Args {
    /// Build with the release profile
    #[arg(long)]
    pub release: bool,
}

pub fn run(workspace: &Workspace, args: &Args) -> Result<()> {
    let images = build(workspace, args.release, &[])?;
    if images.is_empty() {
        println!("no bare-metal package to build");
    }
    for image in images.values() {
        println!("{}", image.display());
    }
    Ok(())
}

/// Builds every bare-metal package for its target, hv with the cargo features `hv_features`, and
/// returns the images by package name.
pub fn build(
    workspace: &Workspace,
    release: bool,
    hv_features: &[String],
) -> Result<BTreeMap<String, PathBuf>> {
    let mut images = BTreeMap::new();
    for (package, target) in workspace.bare_metal() {
        let features = if package.name == "hv" {
            hv_features
        } else {
            &[]
        };
        let image = build_package(workspace, &package.name, target, release, features)?;
        images.insert(package.name.clone(), image);
    }
    Ok(images)
}

/// Builds the bare-metal package `name` for `target`, with the cargo features `features`, and
/// returns its image. Builds of one package share the image's path, whatever their features.
pub fn build_package(
    workspace: &Workspace,
    name: &str,
    target: &str,
    release: bool,
    features: &[String],
) -> Result<PathBuf> {
    let profile = if release { "release" } else { "dev" };
    let mut cargo = workspace.cargo();
    cargo.args(["build", "--package", name, "--target", target]);
    cargo.args([
        "--profile",
        profile,
        "--message-format=json-render-diagnostics",
    ]);
    if !features.is_empty() {
        cargo.args(["--features", &features.join(",")]);
    }
    executable(&process::stdout(&mut cargo)?)
        .with_context(|| format!("cargo built no executable for {name}"))
}

/// Builds the bare-metal crate whose manifest is `manifest`, a workspace of its own such as a
/// probe's under tests/probes, for `x86_64-unknown-none`, and returns its executable.
pub fn build_crate(workspace: &Workspace, manifest: &Path, release: bool) -> Result<PathBuf> {
    let profile = if release { "release" } else { "dev" };
    let mut cargo = workspace.cargo();
    cargo.arg("build").arg("--manifest-path").arg(manifest);
    cargo.args([
        "--target",
        "x86_64-unknown-none",
        "--profile",
        profile,
        "--message-format=json-render-diagnostics",
    ]);
    executable(&process::stdout(&mut cargo)?)
        .with_context(|| format!("cargo built no executable for {}", manifest.display()))
}

/// The last executable that the JSON messages of `cargo build` report.
fn executable(messages: &[u8]) -> Option<PathBuf> {
    messages
        .split(|&byte| byte == b'\n')
        .rev()
        .find_map(|line| {
            let message: Value = serde_json::from_slice(line).ok()?;
            message["executable"].as_str().map(PathBuf::from)
        })
}
