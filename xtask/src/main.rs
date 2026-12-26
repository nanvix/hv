//! Repository automation, invoked as `cargo xtask <command>` (docs/PLAN.md section 9.4).

mod affected;
mod bare_metal;
mod build;
mod docker;
mod elf;
mod esp;
mod fuzz;
mod gpt;
mod image;
mod lint;
mod process;
mod qemu;
mod tools;
mod trust;
mod verify;
mod workspace;

use std::process::ExitCode;

use anyhow::{Result, ensure};
use clap::{Parser, Subcommand};

use crate::workspace::Workspace;

/// hv repository automation.
#[derive(Parser)]
#[command(bin_name = "cargo xtask")]
struct Cli {
    /// Build, test, lint, or verify only the packages that the changes since this git ref can
    /// affect: those with changed files, and their dependents (docs/ci.md)
    #[arg(long, global = true, value_name = "BASE")]
    affected: Option<String>,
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
    /// Print one table of a branch's proof margins, beside its base's, and the proofs whose margins
    /// swing between the variants, from the shares that `verify --margins --save` wrote
    Margins(verify::table::Args),
    /// Build a bare-metal image: `usb`, the test machine's USB image (target/images/usb.raw)
    Image(image::Args),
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
    Images(docker::ImagesArgs),
    /// Build OpenVMM in the build container (docker/scripts/openvmm.sh)
    Openvmm,
    /// Build and run a fuzz target from fuzz/ in the build container (docker/scripts/fuzz.sh), or
    /// minimize a crash that it found
    Fuzz(fuzz::Args),
    /// The unattended runs on the bare-metal test machine: `report`, a run's report from its bundle
    BareMetal(bare_metal::Args),
}

fn main() -> ExitCode {
    match run(Cli::parse()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("error: {error:#}");
            ExitCode::FAILURE
        }
    }
}

fn run(cli: Cli) -> Result<()> {
    let mut workspace = Workspace::load()?;
    if let Some(base) = &cli.affected {
        ensure!(
            matches!(
                cli.command,
                Command::Build(_) | Command::Test | Command::Lint | Command::Verify(_)
            ),
            "--affected applies only to build, test, lint, and verify"
        );
        workspace.limit(affected::affected(&workspace, base));
    }
    match cli.command {
        Command::Build(args) => build::run(&workspace, &args),
        Command::Test => test(&workspace),
        Command::Lint => lint::run(&workspace),
        Command::Verify(args) => {
            // `--no-cheating` depends on the macros of what each crate builds on.
            workspace.resolve()?;
            verify::run(&workspace, &args)
        }
        Command::Margins(args) => verify::table::run(&args),
        Command::Image(args) => image::run(&workspace, &args),
        Command::Qemu(args) => qemu::run(&workspace, &args),
        Command::TrustReport => {
            workspace.resolve()?;
            trust::run(&workspace)
        }
        Command::BuildImage => docker::build_image(&workspace).map(|tag| println!("{tag}")),
        Command::Rpms => {
            docker::check_openvmm(&workspace, true)?;
            docker::run(&workspace, "rpms", &[])
        }
        Command::Images(args) => docker::images(&workspace, &args),
        Command::Openvmm => {
            docker::check_openvmm(&workspace, false)?;
            docker::run(&workspace, "openvmm", &[])
        }
        Command::Fuzz(args) => fuzz::run(&workspace, &args),
        Command::BareMetal(args) => bare_metal::run(&workspace, &args),
    }
}

/// `cargo xtask test`: the host tests of the packages in scope, and fuzz/'s if it's in scope. A
/// stale fuzz/Cargo.lock in CI leaves fuzz/'s tests out, and fails the run after the others.
fn test(workspace: &Workspace) -> Result<()> {
    let stale = fuzz::stale_lock(workspace)?;
    let mut tests: Vec<_> = workspace.cargo_host("test").into_iter().collect();
    if stale.is_none() {
        tests.extend(fuzz::test(workspace)?);
    }
    if tests.is_empty() && stale.is_none() {
        println!("no affected package has host tests");
        return Ok(());
    }
    fuzz::finish(process::run_all(tests), stale)
}
