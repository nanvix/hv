//! QEMU's monitor during a run, which QEMU connects to xtask: for a scenario's `[screen]` check
//! (`super::screen`), or for its `[monitor]` command.

use std::fs;
use std::io::{ErrorKind, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use anyhow::{Context, Result, ensure};

use super::LOGS;
use super::scenario::MonitorCommand;

/// What the monitor says during a run, which QEMU writes in the run's directory.
const LOG: &str = "monitor.log";

/// How long after its marker a `[monitor]` command goes out. The guest writes the marker right before
/// what the command is for, such as a child's run, and has got there by then.
const SETTLE: Duration = Duration::from_secs(1);

/// The monitor's connection, which takes one command.
pub struct Monitor {
    listener: TcpListener,
    /// The connection that took the command, which stays open until the run ends.
    stream: Option<TcpStream>,
}

impl Monitor {
    /// Listens for QEMU. It returns the `-monitor` value that makes QEMU connect, too.
    pub fn listen() -> Result<(Self, String)> {
        let listener =
            TcpListener::bind("127.0.0.1:0").context("failed to listen for QEMU's monitor")?;
        listener.set_nonblocking(true)?;
        let port = listener.local_addr()?.port();
        let monitor = Self {
            listener,
            stream: None,
        };
        Ok((monitor, format!("tcp:127.0.0.1:{port},logfile={LOG}")))
    }

    /// Gives the monitor `command`.
    pub fn send(&mut self, command: &str) -> Result<()> {
        // A run that boots again after a firmware hang has connected once for each boot, and only the
        // last boot's QEMU runs.
        loop {
            match self.listener.accept() {
                Ok((stream, _)) => self.stream = Some(stream),
                Err(error) if error.kind() == ErrorKind::WouldBlock => break,
                Err(error) => return Err(error).context("QEMU's monitor failed to connect"),
            }
        }
        let stream = self
            .stream
            .as_mut()
            .context("QEMU's monitor didn't connect")?;
        // Platforms differ on whether the stream inherits the listener's non-blocking mode.
        stream.set_nonblocking(false)?;
        writeln!(stream, "{command}").context("QEMU's monitor failed")
    }
}

/// A scenario's `[monitor]` command during a run.
pub struct Pending<'a> {
    command: &'a MonitorCommand,
    dir: PathBuf,
    monitor: Monitor,
    /// When xtask saw the marker.
    seen: Option<Instant>,
    sent: bool,
}

impl<'a> Pending<'a> {
    /// Starts to look for `command`'s marker in a run in `dir`. It returns the `-monitor` value that
    /// makes QEMU connect, too.
    pub fn start(command: &'a MonitorCommand, dir: &Path) -> Result<(Self, String)> {
        let (monitor, value) = Monitor::listen()?;
        let pending = Self {
            command,
            dir: dir.to_owned(),
            monitor,
            seen: None,
            sent: false,
        };
        Ok((pending, value))
    }

    /// Moves on while QEMU runs: the command goes out [`SETTLE`] after a serial log shows the marker.
    pub fn poll(&mut self) -> Result<()> {
        if self.sent {
            return Ok(());
        }
        let shows = |log: &&str| holds(&self.dir.join(log), &self.command.after);
        if self.seen.is_none() && LOGS.iter().any(shows) {
            self.seen = Some(Instant::now());
        }
        if self.seen.is_some_and(|seen| seen.elapsed() >= SETTLE) {
            self.monitor.send(&self.command.command)?;
            self.sent = true;
        }
        Ok(())
    }

    /// The outcome, once QEMU has ended: whether the command went out.
    pub fn finish(&self) -> Result<()> {
        let MonitorCommand { after, command } = self.command;
        ensure!(
            self.sent,
            "QEMU ended before its monitor got {command:?}, {SETTLE:?} after a serial log shows \
             {after:?}"
        );
        Ok(())
    }
}

/// Whether the log at `path` holds `marker`.
pub fn holds(path: &Path, marker: &str) -> bool {
    let log = fs::read(path).unwrap_or_default();
    String::from_utf8_lossy(&log).contains(marker)
}

#[cfg(test)]
mod tests;
