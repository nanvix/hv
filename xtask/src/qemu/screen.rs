//! A scenario's `[screen]` check: once `hv.log` holds the check's marker, xtask has QEMU dump the
//! display through its monitor, which connects to xtask, and counts the dump's pixels of the
//! check's color.

use std::fs;
use std::io::{ErrorKind, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};

use super::scenario::Screen;

/// The dump, which QEMU writes in the run's directory, and which xtask leaves there.
pub const FILE: &str = "screen.ppm";

/// A `[screen]` check during a run.
#[allow(dead_code)]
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
            log: dir.join("root.log"),
            dump,
            listener,
            monitor: None,
            asked: false,
            share: None,
        };
        Ok((check, format!("tcp:127.0.0.1:{port}")))
    }

    /// A probe for #3183, not for main: once `root.log` holds the marker, xtask raises a machine check
    /// on CPU 0, and prints what QEMU's monitor says.
    pub fn poll(&mut self) -> Result<()> {
        // A boot after a firmware hang connects again.
        if let Ok((stream, _)) = self.listener.accept() {
            stream.set_nonblocking(true)?;
            self.monitor = Some(stream);
        }
        let marked = self.marked();
        let Some(monitor) = &mut self.monitor else {
            return Ok(());
        };
        let mut answer = [0; 4096];
        while let Ok(n @ 1..) = std::io::Read::read(monitor, &mut answer) {
            println!("monitor: {:?}", String::from_utf8_lossy(&answer[..n]));
        }
        if marked && !self.asked {
            std::thread::sleep(std::time::Duration::from_secs(1));
            println!("monitor: xtask raises a machine check on CPU 0");
            for line in [
                "info version",
                "info status",
                "mce 0 9 0xbd000000000000c0 0x5 0x1234000 0x8c",
                "info status",
            ] {
                writeln!(monitor, "{line}").context("QEMU's monitor failed")?;
            }
            self.asked = true;
        }
        Ok(())
    }

    /// The probe has no outcome of its own.
    pub fn finish(&mut self) -> Result<()> {
        println!(
            "monitor: asked {}, share {:?}, wanted {}",
            self.asked, self.share, self.screen.at_least
        );
        Ok(())
    }

    /// Whether `hv.log` holds the check's marker.
    fn marked(&self) -> bool {
        let log = fs::read(&self.log).unwrap_or_default();
        String::from_utf8_lossy(&log).contains(&self.screen.after)
    }
}

/// The width, height, and RGB pixels of a whole binary PPM image (P6) whose samples are bytes, or
/// `None` if `data` isn't one, or ends before its last pixel.
#[allow(dead_code)]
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
#[allow(dead_code)]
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
