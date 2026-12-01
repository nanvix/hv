//! Running external programs, with errors that name the failed command.

use std::process::{Command, Stdio};

use anyhow::{Context, Result, ensure};

/// Runs `command` with inherited standard streams and fails unless it exits successfully.
pub fn run(command: &mut Command) -> Result<()> {
    let line = describe(command);
    let status = command
        .status()
        .with_context(|| format!("failed to start `{line}`"))?;
    ensure!(status.success(), "`{line}` failed ({status})");
    Ok(())
}

/// Runs every command, even after a failure, and fails if any of them failed.
pub fn run_all(commands: Vec<Command>) -> Result<()> {
    let total = commands.len();
    let mut failures = 0;
    for mut command in commands {
        if let Err(error) = run(&mut command) {
            eprintln!("error: {error:#}");
            failures += 1;
        }
    }
    ensure!(failures == 0, "{failures} of {total} checks failed");
    Ok(())
}

/// Runs `command`, fails unless it exits successfully, and returns its standard output.
pub fn stdout(command: &mut Command) -> Result<Vec<u8>> {
    let line = describe(command);
    let output = command
        .stderr(Stdio::inherit())
        .output()
        .with_context(|| format!("failed to start `{line}`"))?;
    ensure!(
        output.status.success(),
        "`{line}` failed ({})",
        output.status
    );
    Ok(output.stdout)
}

fn describe(command: &Command) -> String {
    let mut line = command.get_program().to_string_lossy().into_owned();
    for arg in command.get_args() {
        line.push(' ');
        line.push_str(&arg.to_string_lossy());
    }
    line
}
