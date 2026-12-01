//! Repository automation, invoked as `cargo xtask <command>`.

use std::process::ExitCode;

fn main() -> ExitCode {
    eprintln!("usage: cargo xtask <command>");
    eprintln!(
        "no commands yet; they arrive with the xtask-build-test todo (docs/PLAN.md section 9.4)"
    );
    ExitCode::FAILURE
}
