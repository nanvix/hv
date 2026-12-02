// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The Linux build container (docker/README.md): `cargo xtask build-image`, and `rpms`, `images`,
//! and `openvmm`, which run `docker/scripts/<command>.sh` in it.

use std::env;
use std::fs;
use std::io;
use std::num::NonZeroUsize;
use std::process::{Command, Stdio};
use std::thread;

use anyhow::{Context, Result, ensure};
use sha2::{Digest, Sha256};

use crate::workspace::Workspace;
use crate::{process, tools};

/// `HV_JOBS`'s default outside CI: the development host is shared, so a build leaves CPUs to the
/// others.
const LOCAL_JOBS: usize = 5;

/// The build arguments, and the tools/versions.toml pins that make up each one (joined by `@`), in
/// docker/README.md's order.
const BUILD_ARGS: [(&str, &[&str]); 8] = [
    (
        "BUILD_IMAGE",
        &["azurelinux.build-image", "azurelinux.build-image-digest"],
    ),
    ("KERNEL_RUST", &["rust-kernel.toolchain"]),
    ("KERNEL_LLVM", &["rust-kernel.llvm"]),
    ("BINDGEN_CLI", &["rust-kernel.bindgen-cli"]),
    ("RUSTUP", &["azurelinux.rustup"]),
    ("RUSTUP_INIT_SHA256", &["azurelinux.rustup-init-sha256"]),
    ("RUST_TOOLCHAIN", &["rust.toolchain"]),
    ("OPENVMM_RUST_TOOLCHAIN", &["openvmm.rust-toolchain"]),
];

/// Builds the image unless its tag already exists, and returns the tag.
pub fn build_image(workspace: &Workspace) -> Result<String> {
    let dir = workspace.root.join("docker");
    let path = dir.join("Dockerfile");
    let dockerfile = fs::read(&path).with_context(|| {
        format!(
            "failed to read {}: the azurelinux-images todo adds it",
            path.display()
        )
    })?;
    let mut args = Vec::new();
    for (name, keys) in BUILD_ARGS {
        let values: Vec<_> = keys
            .iter()
            .map(|key| tools::pin(workspace, key))
            .collect::<Result<_>>()?;
        args.push(format!("{name}={}", values.join("@")));
    }
    let tag = tag(&dockerfile, &args);
    let inspect = Command::new("docker")
        .args(["image", "inspect", &tag])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .context("failed to run docker: is Docker Desktop installed and running?")?;
    if !inspect.success() {
        let mut build = Command::new("docker");
        build.args(["build", "--tag", &tag]);
        build.args(args.iter().flat_map(|arg| ["--build-arg", arg]));
        // The tag is this command's only output, so the build's log goes to stderr, as BuildKit's
        // does: the legacy builder writes it to stdout.
        build.stdout(io::stderr());
        process::run(build.arg(&dir))?;
    }
    Ok(tag)
}

/// The image's tag: a digest of the Dockerfile and the build arguments, so that a pin change makes
/// a new image.
fn tag(dockerfile: &[u8], args: &[String]) -> String {
    let lines: String = args.iter().map(|arg| format!("{arg}\n")).collect();
    format!(
        "hv-build:{}",
        &sha256(&[dockerfile, lines.as_bytes()])[..12]
    )
}

/// The hexadecimal SHA-256 digest of the concatenated `parts`.
fn sha256(parts: &[&[u8]]) -> String {
    let mut digest = Sha256::new();
    for part in parts {
        digest.update(part);
    }
    digest
        .finalize()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

/// Runs `docker/scripts/<command>.sh` in a throwaway container of the image.
pub fn run(workspace: &Workspace, command: &str) -> Result<()> {
    let script = workspace
        .root
        .join("docker")
        .join("scripts")
        .join(format!("{command}.sh"));
    ensure!(
        script.is_file(),
        "{} doesn't exist yet: the azurelinux-images todo adds it",
        script.display()
    );
    let tag = build_image(workspace)?;
    let out = workspace.root.join("target").join("images");
    fs::create_dir_all(&out).with_context(|| format!("failed to create {}", out.display()))?;
    // Name the cache volume after the checkout, and the container too: Docker refuses a second
    // container with the same name, so commands in one checkout never share the cache at once.
    let root = workspace.root.to_string_lossy();
    let name = workspace
        .root
        .file_name()
        .unwrap_or_default()
        .to_string_lossy();
    let name = name
        .to_lowercase()
        .replace(|c: char| !c.is_ascii_alphanumeric(), "-");
    let checkout = format!("{name}-{}", &sha256(&[root.as_bytes()])[..8]);
    // A CI runner runs one job at a time, so a build there takes every CPU (GitHub sets $CI).
    let jobs = env::var("HV_JOBS").unwrap_or_else(|_| match env::var_os("CI") {
        Some(_) => thread::available_parallelism()
            .map_or(1, NonZeroUsize::get)
            .to_string(),
        None => LOCAL_JOBS.to_string(),
    });
    let mut docker = Command::new("docker");
    docker.args(["run", "--rm", "--name", &format!("hv-build-{checkout}")]);
    docker.args(["--env", &format!("HV_JOBS={jobs}")]);
    docker.args(["--volume", &format!("{root}:/src:ro")]);
    docker.args(["--volume", &format!("hv-cache-{checkout}:/cache")]);
    docker.args(["--volume", &format!("{}:/out", out.display())]);
    docker.args([&tag, "bash", &format!("/src/docker/scripts/{command}.sh")]);
    process::run(&mut docker)
}

#[cfg(test)]
mod tests;
