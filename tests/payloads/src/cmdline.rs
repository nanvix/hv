// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The payload's command-line options:
//!
//! - `env=native` or `env=hv`: where the payload runs, which sets what the tests expect. The
//!   default is `native`.
//! - `console=ttyS<n>`, as Linux spells it (COM1 to COM4, optionally followed by `,` and the UART
//!   settings): the console. The default is `ttyS1`, COM2.
//! - `chain`: booted through PVH, boot the PVH loader's first module, the payload's own flat
//!   image, through the Linux boot protocol, as hv's root loader would but off the image's
//!   alignment (`chain`), instead of running the cases. The payload that boots ignores `chain`.
//! - `child`: the payload is the kernel of one of hv's children, under OpenVMM, so it runs a child's
//!   cases in place of the root's, and then powers the machine off. `child=resets` and
//!   `child=rounds` run a case for a child on two VPs or more instead, the second one without end.
//! - `smi`: on QEMU's Q35, run the case that puts an SMI handler of its own into SMM, in place of the
//!   root's cases.
//! - `machine-check`: with `env=hv`, run the case in which a machine check hits a child, in place of
//!   the root's cases. hv's report then ends the run.
//! - `nested`: with `env=hv`, hv runs under another hypervisor that forces MWAIT and MONITOR exits,
//!   as QEMU's WHPX does, so hv hides MONITOR and MWAIT from the root. `nested=kvm` instead: hv
//!   runs under KVM, which forces neither, so hv leaves their leaf to the root. The cpuid case, the
//!   world case, for a child's MWAIT and MONITOR, and the stage_b case, for hv's floor under a
//!   periodic timer, read them with [`has`] and [`value`].
//! - `partitions=<n>`: with `env=hv`, the partition cap that hv.toml gives hv (`partitions`), the
//!   root's included, which hv's limits leaf reports. The default is hv.toml's, 256. The cpuid case
//!   reads it with [`value`].
//!
//! The payload ignores every other word, such as the options of a Linux root's command line.

use core::fmt;

use crate::harness::Case;
use crate::{cases, console};

/// Where the payload runs.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Env {
    /// On the machine itself, or in a plain VM such as QEMU's.
    Native,
    /// As hv's root partition.
    Hv,
}

impl fmt::Display for Env {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(match self {
            Self::Native => "native",
            Self::Hv => "hv",
        })
    }
}

pub struct Options {
    pub env: Env,
    /// The console's I/O port base.
    pub console: u16,
    /// Whether to boot the PVH module through the Linux boot protocol.
    pub chain: bool,
    /// The child's cases to run in place of the root's, before the machine powers off, if any.
    pub child: Option<&'static [Case]>,
    /// The case to run in place of the root's, if any: `smi`'s or `machine-check`'s.
    pub own: Option<&'static [Case]>,
}

impl Options {
    pub fn parse(cmdline: &[u8]) -> Result<Self, &'static str> {
        let mut options = Self {
            env: Env::Native,
            console: console::DEFAULT,
            chain: false,
            child: None,
            own: None,
        };
        for word in cmdline.split(u8::is_ascii_whitespace) {
            if word == b"chain" {
                options.chain = true;
            } else if word == b"smi" {
                options.own = Some(cases::SMI);
            } else if word == b"machine-check" {
                options.own = Some(cases::MACHINE_CHECK);
            } else if word == b"child" {
                options.child = Some(cases::CHILD);
            } else if let Some(cases) = word.strip_prefix(b"child=") {
                options.child = Some(match cases {
                    b"resets" => cases::RESETS,
                    b"rounds" => cases::ROUNDS,
                    _ => return Err("child= takes resets or rounds"),
                });
            } else if let Some(env) = word.strip_prefix(b"env=") {
                options.env = match env {
                    b"native" => Env::Native,
                    b"hv" => Env::Hv,
                    _ => return Err("env= takes native or hv"),
                };
            } else if let Some(console) = word.strip_prefix(b"console=") {
                let device = console
                    .split(|&byte| byte == b',')
                    .next()
                    .unwrap_or(console);
                // Other consoles, such as tty0, aren't serial ports.
                if let Some(index) = device.strip_prefix(b"ttyS") {
                    let [digit @ b'0'..=b'3'] = index else {
                        return Err("console= takes ttyS0 to ttyS3");
                    };
                    options.console = console::PORTS[usize::from(digit - b'0')];
                }
            }
        }
        Ok(options)
    }
}

/// Whether `cmdline` has the word `word`.
pub fn has(cmdline: &[u8], word: &[u8]) -> bool {
    cmdline
        .split(u8::is_ascii_whitespace)
        .any(|each| each == word)
}

/// The value of `cmdline`'s option `key`, as in `key=value`: the last one, if `key` repeats.
pub fn value<'a>(cmdline: &'a [u8], key: &[u8]) -> Option<&'a [u8]> {
    cmdline
        .split(u8::is_ascii_whitespace)
        .filter_map(|word| word.strip_prefix(key)?.strip_prefix(b"="))
        .next_back()
}
