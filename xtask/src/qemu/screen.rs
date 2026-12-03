//! A scenario's `[screen]` check: once `hv.log` holds the check's marker, xtask has QEMU dump the
//! display through its monitor, which connects to xtask, and counts the dump's pixels of the
//! check's color.

use std::fs;
use std::io::{ErrorKind, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};

use super::scenario::Screen;

/// The dump, which QEMU writes in the run's directory, and which xtask leaves there.
pub const FILE: &str = "screen.ppm";

/// A `[screen]` check during a run.
pub struct Check<'a> {
    screen: &'a Screen,
    log: PathBuf,
    dump: PathBuf,
    listener: TcpListener,
    monitor: Option<TcpStream>,
    /// Whether xtask asked QEMU for the dump.
    asked: bool,
    /// The share of the dump's pixels that have the check's color, once QEMU wrote it.
    share: Option<f64>,
}

impl<'a> Check<'a> {
    /// Starts `screen`'s check for a run in `dir`. It returns the check and the `-monitor` value
    /// that makes QEMU connect to it.
    pub fn start(screen: &'a Screen, dir: &Path) -> Result<(Self, String)> {
        let dump = dir.join(FILE);
        // An earlier run's dump would pass for this run's.
        match fs::remove_file(&dump) {
            Err(error) if error.kind() != ErrorKind::NotFound => {
                return Err(error).with_context(|| format!("failed to remove {}", dump.display()));
            }
            _ => {}
        }
        let listener =
            TcpListener::bind("127.0.0.1:0").context("failed to listen for QEMU's monitor")?;
        listener.set_nonblocking(true)?;
        let port = listener.local_addr()?.port();
        let check = Self {
            screen,
            log: dir.join("hv.log"),
            dump,
            listener,
            monitor: None,
            asked: false,
            share: None,
        };
        Ok((check, format!("tcp:127.0.0.1:{port}")))
    }

    /// Moves the check on while QEMU runs: it takes the monitor's connection, asks for the dump
    /// once `hv.log` holds the marker, and reads the dump once QEMU has written all of it.
    pub fn poll(&mut self) -> Result<()> {
        if self.share.is_some() {
            return Ok(());
        }
        if self.monitor.is_none() {
            match self.listener.accept() {
                // Platforms differ on whether the stream inherits the listener's non-blocking mode.
                Ok((stream, _)) => {
                    stream.set_nonblocking(false)?;
                    self.monitor = Some(stream);
                }
                Err(error) if error.kind() == ErrorKind::WouldBlock => {}
                Err(error) => return Err(error).context("QEMU's monitor failed to connect"),
            }
            return Ok(());
        }
        if !self.asked {
            if self.marked()
                && let Some(monitor) = &mut self.monitor
            {
                writeln!(monitor, "screendump {FILE}").context("QEMU's monitor failed")?;
                self.asked = true;
            }
            return Ok(());
        }
        let data = fs::read(&self.dump).unwrap_or_default();
        if let Some((_, _, pixels)) = ppm(&data) {
            self.share = Some(share(pixels, self.screen.color));
        }
        Ok(())
    }

    /// The check's outcome, once QEMU has ended: it may have written the dump after the last poll.
    pub fn finish(&mut self) -> Result<()> {
        if self.asked && self.share.is_none() {
            let data = fs::read(&self.dump).unwrap_or_default();
            self.share = ppm(&data).map(|(_, _, pixels)| share(pixels, self.screen.color));
        }
        let (wanted, color) = (self.screen.at_least, self.screen.color);
        match self.share {
            Some(share) if share >= wanted => Ok(()),
            Some(share) => bail!(
                "{:.1}% of the screen is {color:#08x}, not at least {:.1}% ({})",
                share * 100.0,
                wanted * 100.0,
                self.dump.display()
            ),
            None if self.asked => bail!("QEMU ended before it wrote the screen dump"),
            // The guest may have written the marker and ended between two polls.
            None if self.marked() => bail!(
                "QEMU ended right after hv.log showed {:?}, before xtask could ask for the screen \
                 dump",
                self.screen.after
            ),
            None => bail!(
                "QEMU ended before hv.log showed {:?}, the [screen] check's marker",
                self.screen.after
            ),
        }
    }

    /// Whether `hv.log` holds the check's marker.
    fn marked(&self) -> bool {
        let log = fs::read(&self.log).unwrap_or_default();
        String::from_utf8_lossy(&log).contains(&self.screen.after)
    }
}

/// The width, height, and RGB pixels of a whole binary PPM image (P6) whose samples are bytes, or
/// `None` if `data` isn't one, or ends before its last pixel.
fn ppm(data: &[u8]) -> Option<(usize, usize, &[u8])> {
    let mut rest = data.strip_prefix(b"P6")?;
    let mut fields = [0usize; 3];
    for field in &mut fields {
        loop {
            rest = rest.trim_ascii_start();
            match rest.strip_prefix(b"#") {
                Some(comment) => {
                    let end = comment.iter().position(|&byte| byte == b'\n')?;
                    rest = &comment[end..];
                }
                None => break,
            }
        }
        let digits = rest.iter().take_while(|byte| byte.is_ascii_digit()).count();
        *field = std::str::from_utf8(&rest[..digits]).ok()?.parse().ok()?;
        rest = &rest[digits..];
    }
    let [width, height, maximum] = fields;
    // One whitespace byte ends the header.
    let pixels = rest.get(1..)?;
    let size = width.checked_mul(height)?.checked_mul(3)?;
    (maximum == 255 && rest.first()?.is_ascii_whitespace() && pixels.len() >= size)
        .then(|| (width, height, &pixels[..size]))
}

/// The share of the RGB `pixels` that are exactly `color`, a 24-bit RGB value.
fn share(pixels: &[u8], color: u32) -> f64 {
    let [_, red, green, blue] = color.to_be_bytes();
    let (pixels, _) = pixels.as_chunks::<3>();
    if pixels.is_empty() {
        return 0.0;
    }
    let matching = pixels
        .iter()
        .filter(|&&pixel| pixel == [red, green, blue])
        .count();
    matching as f64 / pixels.len() as f64
}

#[cfg(test)]
mod tests;
