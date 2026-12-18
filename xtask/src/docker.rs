// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The Linux build container (docker/README.md): `cargo xtask build-image`, and `rpms`, `images`,
//! and `openvmm`, which run `docker/scripts/<command>.sh` in it (`images` also runs the Image
//! Customizer).

use std::env;
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;

use anyhow::{Context, Result, bail, ensure};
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

/// Checks the `third_party/openvmm` submodule before a build of it. `rpms` (`strict`) needs it
/// checked out at the commit that tools/versions.toml pins, without local changes: it keys
/// openvmm-hv's rebuilds on that pin, and builds whatever the submodule holds. `openvmm`, which
/// builds only the binary, takes any checkout and says when it isn't the pinned one.
pub fn check_openvmm(workspace: &Workspace, strict: bool) -> Result<()> {
    let pinned = tools::pin(workspace, "openvmm.commit")?;
    let git = |args: &[&str]| {
        let mut git = Command::new("git");
        git.arg("-C").arg(&workspace.root).args(args);
        process::stdout(&mut git).map(|output| String::from_utf8_lossy(&output).into_owned())
    };
    let status = git(&["submodule", "status", "--", "third_party/openvmm"])?;
    let head = submodule_head(&status).with_context(|| {
        "third_party/openvmm isn't checked out: run git submodule update --init third_party/openvmm"
    })?;
    // Changes to tracked files, and untracked files, which can steer a build too, as a
    // .cargo/config does. The fork's .gitignore covers only build outputs and local artifacts.
    let changes = git(&[
        "-C",
        "third_party/openvmm",
        "status",
        "--porcelain",
        "--untracked-files=all",
    ])?;
    let (off_pin, changed) = (head != pinned, !changes.trim().is_empty());
    if strict {
        ensure!(
            !off_pin,
            "third_party/openvmm is at {head}, but tools/versions.toml pins {pinned}: run git \
             submodule update third_party/openvmm, or bump the pin together with the submodule"
        );
        ensure!(
            !changed,
            "third_party/openvmm has local changes or untracked files, which the openvmm-hv RPM \
             mustn't build under the pinned commit's name: commit them to the fork and bump the pin, \
             or stash or remove them (git -C third_party/openvmm status)"
        );
    } else if off_pin || changed {
        eprintln!(
            "note: building third_party/openvmm at {head}{}, not the pinned {pinned}",
            if changed {
                " with local changes or untracked files"
            } else {
                ""
            }
        );
    }
    Ok(())
}
/// The commit that a submodule has checked out, from `git submodule status`'s line for it: a
/// status character (`-` when it isn't checked out), the commit, and the path.
fn submodule_head(status: &str) -> Option<&str> {
    let line = status.lines().next()?;
    let (state, rest) = line.split_at_checked(1)?;
    let head = rest.split_ascii_whitespace().next()?;
    (state != "-" && head.len() == 40 && head.bytes().all(|byte| byte.is_ascii_hexdigit()))
        .then_some(head)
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

/// Runs `docker/scripts/<command>.sh` with `args` in a throwaway container of the image, holding
/// the checkout's lock.
pub fn run(workspace: &Workspace, command: &str, args: &[&str]) -> Result<()> {
    let _lock = lock(&workspace.root)?;
    run_locked(workspace, command, args)
}

/// [`run`], for a caller that already holds the checkout's lock.
pub fn run_locked(workspace: &Workspace, command: &str, args: &[&str]) -> Result<()> {
    run_mounted(workspace, &[], command, args)
}

/// [`run_locked`], with the `--volume` arguments `volumes` too.
fn run_mounted(
    workspace: &Workspace,
    volumes: &[OsString],
    command: &str,
    args: &[&str],
) -> Result<()> {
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
    let checkout = checkout(&workspace.root);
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
    docker.arg("--volume").arg(cache_mount(&checkout)?);
    docker.args(["--volume", &format!("{}:/out", out.display())]);
    for volume in volumes {
        docker.arg("--volume").arg(volume);
    }
    docker.args([&tag, "bash", &format!("/src/docker/scripts/{command}.sh")]);
    docker.args(args);
    process::run(&mut docker)
}

/// `cargo xtask images`' options, which let a build without `rpms`, such as CI's KVM lane, take
/// the RPMs and the minimal child from another build, such as linux-artifacts' artifact.
#[derive(clap::Args)]
pub struct ImagesArgs {
    /// Install hv's packages from the RPMs in DIR, such as the linux-artifacts artifact's rpms/,
    /// rather than from those of `cargo xtask rpms`. The build copies DIR's *.rpm into a
    /// repository of its own, and leaves DIR as it is, repodata/ included
    #[arg(long, value_name = "DIR")]
    rpms: Option<PathBuf>,
    /// Publish DIR's vmlinuz and initramfs.img as the minimal child, such as the linux-artifacts
    /// artifact's minimal/, rather than build its kernel
    #[arg(long, value_name = "DIR")]
    minimal: Option<PathBuf>,
    /// Build only the minimal child, into target/images/minimal, from the pinned kernel source RPM
    #[arg(long, conflicts_with_all = ["rpms", "minimal"])]
    minimal_only: bool,
}

/// The minimal child's files, as images/minimal/build.sh publishes them.
const MINIMAL: [&str; 2] = ["vmlinuz", "initramfs.img"];

/// The host's AppArmor policy. Ubuntu 26.04's profile for `lsblk` leaves loop devices out, unless
/// its local override lets `lsblk` read them, and it confines the Image Customizer's `lsblk` too,
/// which then finds no partitions on the loop device that it attaches
/// (azure-linux-image-tools#953).
const APPARMOR: &str = "/etc/apparmor.d";

/// `cargo xtask images`. The Image Customizer needs a privileged container of its own, so
/// `images.sh stage` prepares its inputs in the cache volume, the Image Customizer builds each
/// `images/azurelinux/<name>.yaml` into `<name>.raw` there, and `images.sh finish` checks and
/// publishes the results. The checkout's lock covers all of these steps.
pub fn images(workspace: &Workspace, args: &ImagesArgs) -> Result<()> {
    let _lock = lock(&workspace.root)?;
    if args.minimal_only {
        return run_locked(workspace, "images", &["minimal"]);
    }
    // Before the build, which takes minutes, rather than after it.
    let rpms = args.rpms.as_deref().map(rpm_dir).transpose()?;
    let minimal = args.minimal.as_deref().map(read_minimal).transpose()?;
    let customizer = [
        tools::pin(workspace, "azurelinux.image-customizer")?,
        tools::pin(workspace, "azurelinux.image-customizer-digest")?,
    ]
    .join("@");
    let names = configs(&workspace.root.join("images").join("azurelinux"))?;
    // `images.sh stage` copies `--rpms`' RPMs into the cache's own repository, which the Image
    // Customizer indexes in place.
    let source = match &rpms {
        Some(dir) => {
            let mut mount = dir.clone().into_os_string();
            mount.push(":/rpms:ro");
            run_mounted(workspace, &[mount], "images", &["stage", "--external-rpms"])?;
            "/cache/images/rpms"
        }
        None => {
            run_locked(workspace, "images", &["stage"])?;
            "/cache/rpms"
        }
    };
    let checkout = checkout(&workspace.root);
    let cache = cache_mount(&checkout)?;
    for name in names {
        // The build container's name, so that no build of the checkout starts meanwhile, even one
        // after a killed xtask that left this container running.
        let mut docker = Command::new("docker");
        docker.args(["run", "--rm", "--privileged"]);
        docker.args(["--name", &format!("hv-build-{checkout}")]);
        // A privileged container's /dev holds the host's devices as they were when it started, so
        // the partitions of the loop device that the Image Customizer attaches never show there.
        // On a Linux host, it gets the host's /dev instead, as the Image Customizer's documentation
        // runs it. Docker Desktop's builds find the partitions without it.
        if cfg!(target_os = "linux") {
            docker.args(["--volume", "/dev:/dev"]);
        }
        docker.arg("--volume").arg(&cache);
        docker.args([&customizer, "--build-dir", "/build"]);
        docker.args(["--image-file", "/cache/images/base.vhdx"]);
        docker.args([
            "--config-file",
            &format!("/cache/images/config/{name}.yaml"),
        ]);
        docker.args(["--rpm-source", source]);
        docker.args(["--output-image-format", "raw"]);
        docker.args(["--output-image-file", &format!("/cache/images/{name}.raw")]);
        docker.arg("--disable-telemetry");
        let ran = process::run(&mut docker);
        if ran.is_err() && cfg!(target_os = "linux") && hides_loop_devices(Path::new(APPARMOR)) {
            return ran.context(
                "the host's AppArmor profile for lsblk may hide loop devices from the Image \
                 Customizer (azure-linux-image-tools#953): see docker/README.md, \"images\"",
            );
        }
        ran?;
    }
    match minimal {
        None => run_locked(workspace, "images", &["finish"]),
        Some(files) => {
            run_locked(workspace, "images", &["finish", "--no-minimal"])?;
            let dir = workspace.root.join("target").join("images").join("minimal");
            publish_minimal(&dir, &files)
        }
    }
}

/// `--rpms`' directory, absolute for Docker, once it's known to hold RPMs, as `images.sh stage`
/// checks the cache's.
fn rpm_dir(dir: &Path) -> Result<PathBuf> {
    let entries = fs::read_dir(dir).with_context(|| format!("failed to read {}", dir.display()))?;
    let mut found = false;
    for entry in entries {
        let path = entry?.path();
        found |= path.is_file() && path.extension().is_some_and(|extension| extension == "rpm");
    }
    ensure!(
        found,
        "{} holds no *.rpm: --rpms takes a directory of RPMs, such as the linux-artifacts \
         artifact's rpms/",
        dir.display()
    );
    std::path::absolute(dir).with_context(|| format!("failed to make {} absolute", dir.display()))
}

/// Reads `--minimal`'s files before the build, so that a missing one stops it before it starts,
/// and so that the directory may be target/images/minimal itself.
fn read_minimal(dir: &Path) -> Result<Vec<(&'static str, Vec<u8>)>> {
    MINIMAL
        .into_iter()
        .map(|name| {
            let path = dir.join(name);
            let contents = fs::read(&path).with_context(|| {
                format!(
                    "failed to read {}: --minimal takes a directory with the minimal child's \
                     vmlinuz and initramfs.img, such as the linux-artifacts artifact's minimal/",
                    path.display()
                )
            })?;
            ensure!(!contents.is_empty(), "{} is empty", path.display());
            Ok((name, contents))
        })
        .collect()
}

/// Publishes the minimal child's files as `dir`, which then holds only them, as after
/// images/minimal/build.sh.
fn publish_minimal(dir: &Path, files: &[(&str, Vec<u8>)]) -> Result<()> {
    if dir.exists() {
        fs::remove_dir_all(dir).with_context(|| format!("failed to remove {}", dir.display()))?;
    }
    fs::create_dir_all(dir).with_context(|| format!("failed to create {}", dir.display()))?;
    for (name, contents) in files {
        let path = dir.join(name);
        fs::write(&path, contents)
            .with_context(|| format!("failed to write {}", path.display()))?;
    }
    Ok(())
}

/// Whether the AppArmor policy in `dir` confines `lsblk` without letting it read loop devices'
/// partitions: it has a profile for `lsblk`, and no rule of its local override reads them
/// (`APPARMOR`).
fn hides_loop_devices(dir: &Path) -> bool {
    let local = fs::read_to_string(dir.join("local").join("lsblk")).unwrap_or_default();
    dir.join("lsblk").is_file() && !local.lines().any(reads_loop_partitions)
}

/// Whether AppArmor rule `line` lets its profile read loop devices' partitions, as the workaround's
/// `/dev/loop@{int}p@{int} rk,` does, or a glob such as `/dev/loop* r,`. Comments, deny rules, and
/// other loop paths, such as `/dev/loop-control`'s, don't.
fn reads_loop_partitions(line: &str) -> bool {
    let rule = line.split('#').next().unwrap_or_default();
    let mut words = rule.split_whitespace();
    let Some(path) = words
        .by_ref()
        .find(|word| word.starts_with('/') || *word == "deny")
    else {
        return false;
    };
    // What follows the loop device's number names its partitions: `p@{int}`, or a glob.
    path.strip_prefix("/dev/loop")
        .is_some_and(|rest| rest.contains('p') || rest.ends_with('*'))
        && words.next().is_some_and(|access| access.contains('r'))
}

/// Takes the checkout's lock, `target/docker.lock`, until the returned file is dropped (or xtask
/// exits): a command that runs several containers, such as `images`, must not interleave with
/// another command on the checkout's cache volume, nor `image usb`, which reads what `images`
/// writes, with another build of the checkout.
pub fn lock(root: &Path) -> Result<File> {
    let dir = root.join("target");
    fs::create_dir_all(&dir).with_context(|| format!("failed to create {}", dir.display()))?;
    let path = dir.join("docker.lock");
    let file = OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&path)
        .with_context(|| format!("failed to open {}", path.display()))?;
    match file.try_lock() {
        Ok(()) => Ok(file),
        Err(TryLockError::WouldBlock) => bail!(
            "another build of this checkout is running ({} is locked)",
            path.display()
        ),
        Err(TryLockError::Error(error)) => {
            Err(error).with_context(|| format!("failed to lock {}", path.display()))
        }
    }
}

/// The names of the Image Customizer configurations in `dir` (its `*.yaml` files), sorted.
fn configs(dir: &Path) -> Result<Vec<String>> {
    let entries = fs::read_dir(dir).with_context(|| format!("failed to read {}", dir.display()))?;
    let mut names = Vec::new();
    for entry in entries {
        let path = entry?.path();
        if path.is_file()
            && path
                .extension()
                .is_some_and(|extension| extension == "yaml")
            && let Some(stem) = path.file_stem()
        {
            names.push(stem.to_string_lossy().into_owned());
        }
    }
    ensure!(!names.is_empty(), "{} holds no *.yaml", dir.display());
    names.sort();
    Ok(names)
}

/// The checkout's name in its cache volume and containers: the directory's name and 8 hex digits
/// of its path's SHA-256, so that concurrent builds never share a cache volume.
fn checkout(root: &Path) -> String {
    let name = root
        .file_name()
        .unwrap_or_default()
        .to_string_lossy()
        .to_lowercase()
        .replace(|c: char| !c.is_ascii_alphanumeric(), "-");
    format!(
        "{name}-{}",
        &sha256(&[root.to_string_lossy().as_bytes()])[..8]
    )
}

/// The `--volume` argument for `/cache`: the checkout's named volume, or the host directory
/// `$HV_CACHE_DIR`, which CI saves and restores between runs (a named volume is out of its
/// reach). It stays an `OsString`, so a path that isn't UTF-8 reaches Docker unchanged.
fn cache_mount(checkout: &str) -> Result<OsString> {
    let mut mount = match env::var_os("HV_CACHE_DIR") {
        None => OsString::from(format!("hv-cache-{checkout}")),
        Some(dir) => {
            let dir = std::path::absolute(&dir)
                .with_context(|| format!("failed to make HV_CACHE_DIR ({dir:?}) absolute"))?;
            fs::create_dir_all(&dir)
                .with_context(|| format!("failed to create {}", dir.display()))?;
            dir.into_os_string()
        }
    };
    mount.push(":/cache");
    Ok(mount)
}

#[cfg(test)]
mod tests;
