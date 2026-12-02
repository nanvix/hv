//! Repository automation, invoked as `cargo xtask <command>` (docs/PLAN.md section 9.4).

mod build;
mod docker;
mod elf;
mod esp;
mod image;
mod lint;
mod process;
mod qemu;
mod tools;
mod trust;
mod verify;
mod workspace;

use std::process::ExitCode;

use anyhow::Result;
use clap::{Parser, Subcommand};

use crate::workspace::Workspace;

/// hv repository automation.
#[derive(Parser)]
#[command(bin_name = "cargo xtask")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Build the bare-metal images: hv (an ELF) and hvloader.efi
    Build(build::Args),
    /// Run the host unit tests (every package except the bare-metal ones)
    Test,
    /// Check formatting, and run clippy with -D warnings on every package for its target
    Lint,
    /// Verify the Verus crates with cargo verus
    Verify(verify::Args),
    /// Build the bare-metal test machine's ESP image (target/images/esp.img)
    Image(build::Args),
    /// Boot a QEMU scenario from tests/scenarios and check its outcome
    Qemu(qemu::Args),
    /// List what the verified crates trust (external_body, assume_specification, ...), and check
    /// it against docs/TRUSTED.md
    TrustReport,
    /// Build the Linux build container (docker/Dockerfile) unless it exists, and print its tag
    BuildImage,
    /// Build the RPMs in the build container (docker/scripts/rpms.sh)
    Rpms,
    /// Build the Linux images with docker/scripts/images.sh and the Image Customizer
    Images,
    /// Build OpenVMM in the build container (docker/scripts/openvmm.sh)
    Openvmm,
}

fn main() -> ExitCode {
    match run(Cli::parse().command) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("error: {error:#}");
            ExitCode::FAILURE
        }
    }
}

fn run(command: Command) -> Result<()> {
    let workspace = Workspace::load()?;
    match command {
        Command::Build(args) => build::run(&workspace, &args),
        Command::Test => process::run(&mut workspace.cargo_host("test")),
        Command::Lint => lint::run(&workspace),
        Command::Verify(args) => verify::run(&workspace, &args),
        Command::Image(args) => image::run(&workspace, &args),
        Command::Qemu(args) => qemu::run(&workspace, &args),
        Command::TrustReport => trust::run(&workspace),
        Command::BuildImage => docker::build_image(&workspace).map(|tag| println!("{tag}")),
        Command::Rpms => docker::run(&workspace, "rpms", &[]),
        Command::Images => docker::images(&workspace),
        Command::Openvmm => docker::run(&workspace, "openvmm", &[]),
    }
}
