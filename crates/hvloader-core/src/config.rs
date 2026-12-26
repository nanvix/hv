//! `hv.toml`, hvloader's configuration file.
//!
//! hvloader reads `\EFI\hv\hv.toml` from the volume that it was started from:
//!
//! ```toml
//! [hv]
//! image = '\EFI\hv\hv.elf'    # required: hv's ELF image
//! log = "info"                # error, warn, info (the default), debug, or trace
//! serial = "com1"             # com1 (the default) to com4, or none
//! reserve_mib = 256           # memory reserved for hv, in MiB (256 by default)
//! deposit_mib = 1024          # the most the root may deposit, in MiB (1/64 of its RAM by default)
//! partitions = 256            # the most partitions, the root's included (256 by default)
//! panic_seconds = 30          # how long hv shows its panic screen before it resets (30 by default)
//! smt = false                 # a root vCPU on every hardware thread: see below
//! unsafe_vtd_without_catch_all = false  # development only, unsafe: see below
//! unsafe_unlocked_platform = false      # development only, unsafe: see below
//! unsafe_missing_microcode = false      # development only, unsafe: see below
//!
//! [root]
//! kernel = '\EFI\hv\vmlinuz'  # required: the root partition's kernel, a bzImage
//! initrd = '\EFI\hv\initramfs.img'
//! cmdline = "root=PARTUUID=<uuid> ro console=ttyS1,115200"
//!
//! [ladder]                    # the bare-metal ladder's unattended stick only
//! default = "native"          # the stage without a one-shot: "native" (also without the key) or "hv"
//! watchdog_seconds = 600      # required: the platform's watchdog, from hand-over, 1 to 65535; the TCO takes at most 1227
//! max_boots = 48              # required: the most boots in HVRESULTS, 1 to 10000
//! ```
//!
//! Paths are absolute on the boot volume: they start with `\`. `initrd` is optional, and `cmdline`
//! is empty by default. `deposit_mib` is at most 256 times `reserve_mib`, since hv keeps the
//! deposit pool's free list in the memory it reserves. `partitions` is from 1 to 16384, and hvloader
//! reserves 120 KiB for each on top of `reserve_mib`, and 2 MiB and 16 KiB for the hv-ctl device
//! ([`Hv::reserve`]). `panic_seconds` is from 0,
//! which resets at once, to 65535. The file is UTF-8, possibly with a
//! byte-order mark, in the TOML subset of [`crate::toml`]. Unknown and repeated tables and keys
//! are errors.
//!
//! `smt = true` runs a root vCPU on every hardware thread, and so the root and its children, where
//! by default hv runs one on a single thread of each core and parks the others after starting them
//! once. Two partitions' VPs may then run at once on the threads of one core, which share its
//! caches, buffers, and branch predictors, so isolation between them rests on the root's core
//! scheduling: hvctl starts each partition's VMM under a core-scheduling cookie of its own
//! (docs/threat-model.md). An hvctl from before the key gives none, so set it only with a root image
//! whose hv-tools is built from the same tree as hv. hv logs a warning on every boot with it,
//! whatever `log` says. It takes effect only where CPUID gives the SMT level, without which hv
//! warns that SMT stays off.
//!
//! `unsafe_vtd_without_catch_all = true` is for development platforms only, such as QEMU, whose
//! DMAR lists every device in a VT-d unit's device scope. It weakens hv's protections: hv then
//! starts even if no VT-d unit has INCLUDE_PCI_ALL set, so a device that no unit lists does DMA
//! without translation and can reach any memory, hv's included. hv also starts where the DMAR leaves
//! out one of the processor's own units whose device is there, such as the graphics', where one of
//! these is off, or where hv can't tell where they are, and the DMA of the devices behind such a
//! unit may then go untranslated. hv logs a warning on every boot with it, whatever `log` says.
//! Never set it on a machine whose devices aren't trusted.
//!
//! `unsafe_unlocked_platform = true` is for development platforms only too, such as QEMU, whose
//! host bridge has none of the lock bits that firmware sets on real platforms. It weakens hv's
//! protections: hv then starts even if it can't tell that firmware locked the registers that
//! place memory and closed SMRAM, so the root may remap memory around hv, or write SMM code, which
//! runs above hv. hv also starts where the firmware doesn't vouch for its SMI handlers, through
//! which the root may then reach hv's memory, where it left the chipset's switch for SMIs open,
//! with which the root may have a handler change hv's registers, and where it left on a CPU feature
//! that writes memory by itself, and takes an AMD IOMMU whose capability block doesn't lock, as
//! QEMU's doesn't. hv logs a warning on every boot with it, whatever `log` says. Never set it on a
//! machine whose root isn't trusted.
//!
//! `unsafe_missing_microcode = true` is for test setups only, such as CI's hosted runners, whose
//! outer hypervisor hides the CPU's fixes against speculation vulnerabilities, most of which only
//! microcode brings. It weakens hv's protections: hv then starts even on a CPU that's known to lack
//! a fix that it needs, so a child may read hv's memory, or another partition's, through the CPU's
//! side channels. hv logs a warning on every boot with it, whatever `log` says, and one for each CPU
//! that names what it lacks. On a real machine, update the firmware instead: hv loads no microcode,
//! and drops the root's loads, so only the firmware brings a fix.
//!
//! `[ladder]` is for the bare-metal ladder's unattended stick (docs/bare-metal.md, "Unattended
//! runs"), and hvloader reads it from `\EFI\hv\hv.toml` alone, whatever the one-shot chooses. With
//! it, hvloader powers the machine off rather than return to the firmware, which could boot the
//! machine's own OS.

use alloc::format;
use alloc::string::String;
use core::{fmt, mem};

use hv_abi::boot::{
    DEFAULT_PANIC_SECONDS, DEFAULT_PARTITIONS, HVCTL_BYTES, LogLevel, MAX_PARTITIONS, PAGE_SIZE,
    PARTITION_BYTES,
};

use crate::results;
use crate::toml::{self, Line, Value};

/// A parsed `hv.toml`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Config {
    pub hv: Hv,
    pub root: Root,
    pub ladder: Option<Ladder>,
}

/// The `[hv]` table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hv {
    pub image: String,
    pub log_level: LogLevel,
    /// The UART's I/O port base, or 0 for none.
    pub serial_port: u16,
    pub reserve_mib: u32,
    /// The most memory that the root may deposit for hv's metadata; `None` for hv's default.
    pub deposit_mib: Option<u32>,
    /// The most partitions that hv hosts, the root's included.
    pub partitions: u32,
    /// How long hv shows its panic screen before it resets the platform, in seconds.
    pub panic_seconds: u16,
    /// Whether every hardware thread runs a root vCPU, SMT siblings included.
    pub smt: bool,
    /// Whether hv starts when no VT-d unit has INCLUDE_PCI_ALL set, or when the DMAR leaves out one
    /// of the processor's own units: development only, and unsafe.
    pub unsafe_vtd_without_catch_all: bool,
    /// Whether hv starts when it can't tell that firmware closed the platform's lock bits:
    /// development only, and unsafe.
    pub unsafe_unlocked_platform: bool,
    /// Whether hv starts on a CPU that's known to lack a fix against a speculation vulnerability:
    /// development only, and unsafe.
    pub unsafe_missing_microcode: bool,
}

impl Hv {
    /// The bytes that hvloader reserves for hv: `reserve_mib`, [`PARTITION_BYTES`] for each
    /// partition, in whole pages, and [`HVCTL_BYTES`] for the hv-ctl device.
    pub fn reserve(&self) -> u64 {
        let partitions = u64::from(self.partitions) * PARTITION_BYTES;
        (u64::from(self.reserve_mib) << 20) + partitions.next_multiple_of(PAGE_SIZE) + HVCTL_BYTES
    }
}

/// The `[root]` table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Root {
    pub kernel: String,
    pub initrd: Option<String>,
    pub cmdline: String,
}

/// The `[ladder]` table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ladder {
    /// The stage that hvloader boots without a one-shot.
    pub default: Stage,
    /// How long the platform's watchdog runs from hand-over before it resets the machine.
    pub watchdog_seconds: u16,
    /// The most boots' directories in `HVRESULTS`: hvloader powers the machine off instead of
    /// booting once it holds this many.
    pub max_boots: u16,
}

/// A stage of the bare-metal ladder.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    /// The root's kernel, without hv.
    Native,
    /// hv.
    Hv,
}

/// Why `hv.toml` was rejected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    /// The line, counting from 1; 0 for the file as a whole.
    pub line: usize,
    pub message: String,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.line != 0 {
            write!(f, "line {}: ", self.line)?;
        }
        f.write_str(&self.message)
    }
}

/// Parses `hv.toml`.
pub fn parse(text: &str) -> Result<Config, Error> {
    let text = text.strip_prefix('\u{feff}').unwrap_or(text);
    let mut draft = Draft::default();
    for (index, line) in text.lines().enumerate() {
        let error = |message: String| Error {
            line: index + 1,
            message,
        };
        match toml::parse_line(line).map_err(|message| error(message.into()))? {
            Line::Empty => {}
            Line::Table(name) => draft.table(name).map_err(error)?,
            Line::Pair(key, value) => draft.set(key, value).map_err(error)?,
        }
    }
    draft.finish().map_err(|message| Error { line: 0, message })
}

/// Whether `bytes`, a configuration file's, have a `[ladder]` table, whether they parse or not, or
/// are even UTF-8: with one, hvloader powers the machine off rather than return to the firmware,
/// even if the rest is invalid.
pub fn has_ladder(bytes: &[u8]) -> bool {
    let text = String::from_utf8_lossy(bytes);
    let text = text.strip_prefix('\u{feff}').unwrap_or(&text);
    text.lines()
        .any(|line| toml::parse_line(line) == Ok(Line::Table("ladder")))
}

const COM1: u16 = 0x3f8;

/// How many MiB the root may deposit per MiB that hv reserves: the deposit pool's free list takes
/// 8 bytes per 4 KiB page, 1/512 of the deposits, and may fill at most half of hv's reserve.
const DEPOSITS_PER_RESERVED: u64 = 256;

/// The tables, in `Draft::seen` order.
const TABLES: [&str; 3] = ["hv", "root", "ladder"];

/// The keys seen so far.
#[derive(Default)]
struct Draft {
    table: Option<&'static str>,
    seen: [bool; TABLES.len()],
    image: Option<String>,
    log_level: Option<LogLevel>,
    serial_port: Option<u16>,
    reserve_mib: Option<u32>,
    deposit_mib: Option<u32>,
    partitions: Option<u32>,
    panic_seconds: Option<u16>,
    smt: Option<bool>,
    unsafe_vtd_without_catch_all: Option<bool>,
    unsafe_unlocked_platform: Option<bool>,
    unsafe_missing_microcode: Option<bool>,
    kernel: Option<String>,
    initrd: Option<String>,
    cmdline: Option<String>,
    default: Option<Stage>,
    watchdog_seconds: Option<u16>,
    max_boots: Option<u16>,
}

impl Draft {
    fn table(&mut self, name: &str) -> Result<(), String> {
        let index = TABLES
            .iter()
            .position(|&table| table == name)
            .ok_or_else(|| format!("unknown table `[{name}]`"))?;
        if mem::replace(&mut self.seen[index], true) {
            return Err(format!("duplicate table `[{name}]`"));
        }
        self.table = Some(TABLES[index]);
        Ok(())
    }

    fn set(&mut self, key: &str, value: Value) -> Result<(), String> {
        let name = match self.table {
            Some(table) => format!("{table}.{key}"),
            None => key.into(),
        };
        match name.as_str() {
            "hv.image" => put(&mut self.image, &name, path(value)),
            "hv.log" => put(&mut self.log_level, &name, log_level(value)),
            "hv.serial" => put(&mut self.serial_port, &name, serial_port(value)),
            "hv.reserve_mib" => put(&mut self.reserve_mib, &name, mebibytes(value)),
            "hv.deposit_mib" => put(&mut self.deposit_mib, &name, mebibytes(value)),
            "hv.partitions" => put(&mut self.partitions, &name, partitions(value)),
            "hv.panic_seconds" => put(&mut self.panic_seconds, &name, seconds(value)),
            "hv.smt" => put(
                &mut self.smt,
                &name,
                boolean(value).ok_or("`true` or `false`"),
            ),
            "hv.unsafe_vtd_without_catch_all" => put(
                &mut self.unsafe_vtd_without_catch_all,
                &name,
                boolean(value).ok_or("`true` or `false`"),
            ),
            "hv.unsafe_unlocked_platform" => put(
                &mut self.unsafe_unlocked_platform,
                &name,
                boolean(value).ok_or("`true` or `false`"),
            ),
            "hv.unsafe_missing_microcode" => put(
                &mut self.unsafe_missing_microcode,
                &name,
                boolean(value).ok_or("`true` or `false`"),
            ),
            "root.kernel" => put(&mut self.kernel, &name, path(value)),
            "root.initrd" => put(&mut self.initrd, &name, path(value)),
            "root.cmdline" => put(&mut self.cmdline, &name, string(value).ok_or("a string")),
            "ladder.default" => put(&mut self.default, &name, stage(value)),
            "ladder.watchdog_seconds" => put(
                &mut self.watchdog_seconds,
                &name,
                integer(value, 1, u16::MAX).ok_or("an integer from 1 to 65535"),
            ),
            "ladder.max_boots" => put(
                &mut self.max_boots,
                &name,
                integer(value, 1, results::MAX).ok_or("an integer from 1 to 10000"),
            ),
            _ => Err(format!("unknown key `{name}`")),
        }
    }

    fn finish(self) -> Result<Config, String> {
        let missing = |name| format!("missing key `{name}`");
        let reserve_mib = self.reserve_mib.unwrap_or(256);
        let most = DEPOSITS_PER_RESERVED * u64::from(reserve_mib);
        if let Some(deposit_mib) = self.deposit_mib
            && u64::from(deposit_mib) > most
        {
            return Err(format!(
                "`hv.deposit_mib` must be at most {most} MiB, {DEPOSITS_PER_RESERVED} times \
                 `hv.reserve_mib` ({reserve_mib} MiB): the deposit pool's free list, 8 bytes per \
                 4 KiB page, may take at most half of hv's reserved memory"
            ));
        }
        Ok(Config {
            hv: Hv {
                image: self.image.ok_or_else(|| missing("hv.image"))?,
                log_level: self.log_level.unwrap_or(LogLevel::INFO),
                serial_port: self.serial_port.unwrap_or(COM1),
                reserve_mib,
                deposit_mib: self.deposit_mib,
                partitions: self.partitions.unwrap_or(DEFAULT_PARTITIONS),
                panic_seconds: self.panic_seconds.unwrap_or(DEFAULT_PANIC_SECONDS),
                smt: self.smt.unwrap_or(false),
                unsafe_vtd_without_catch_all: self.unsafe_vtd_without_catch_all.unwrap_or(false),
                unsafe_unlocked_platform: self.unsafe_unlocked_platform.unwrap_or(false),
                unsafe_missing_microcode: self.unsafe_missing_microcode.unwrap_or(false),
            },
            root: Root {
                kernel: self.kernel.ok_or_else(|| missing("root.kernel"))?,
                initrd: self.initrd,
                cmdline: self.cmdline.unwrap_or_default(),
            },
            ladder: if self.seen[2] {
                // `[ladder]`, `TABLES[2]`.
                Some(Ladder {
                    default: self.default.unwrap_or(Stage::Native),
                    watchdog_seconds: self
                        .watchdog_seconds
                        .ok_or_else(|| missing("ladder.watchdog_seconds"))?,
                    max_boots: self.max_boots.ok_or_else(|| missing("ladder.max_boots"))?,
                })
            } else {
                None
            },
        })
    }
}

/// Stores a key's value; the error describes the values that the key accepts.
fn put<T>(slot: &mut Option<T>, name: &str, value: Result<T, &str>) -> Result<(), String> {
    let value = value.map_err(|expected| format!("`{name}` must be {expected}"))?;
    if slot.replace(value).is_some() {
        return Err(format!("duplicate key `{name}`"));
    }
    Ok(())
}

fn string(value: Value) -> Option<String> {
    match value {
        Value::String(string) => Some(string),
        Value::Integer(_) | Value::Boolean(_) => None,
    }
}

fn boolean(value: Value) -> Option<bool> {
    match value {
        Value::Boolean(value) => Some(value),
        Value::String(_) | Value::Integer(_) => None,
    }
}

fn path(value: Value) -> Result<String, &'static str> {
    let path = string(value).filter(|path| path.len() > 1 && path.starts_with('\\'));
    path.ok_or("an absolute path, starting with `\\`")
}

fn log_level(value: Value) -> Result<LogLevel, &'static str> {
    Ok(match string(value).as_deref() {
        Some("error") => LogLevel::ERROR,
        Some("warn") => LogLevel::WARN,
        Some("info") => LogLevel::INFO,
        Some("debug") => LogLevel::DEBUG,
        Some("trace") => LogLevel::TRACE,
        _ => return Err("\"error\", \"warn\", \"info\", \"debug\", or \"trace\""),
    })
}

fn serial_port(value: Value) -> Result<u16, &'static str> {
    Ok(match string(value).as_deref() {
        Some("com1") => COM1,
        Some("com2") => 0x2f8,
        Some("com3") => 0x3e8,
        Some("com4") => 0x2e8,
        Some("none") => 0,
        _ => return Err("\"com1\", \"com2\", \"com3\", \"com4\", or \"none\""),
    })
}

fn mebibytes(value: Value) -> Result<u32, &'static str> {
    match value {
        Value::Integer(mib @ 1..) => u32::try_from(mib).ok(),
        _ => None,
    }
    .ok_or("an integer from 1 to 4294967295")
}

fn partitions(value: Value) -> Result<u32, &'static str> {
    match value {
        Value::Integer(count @ 1..) => u32::try_from(count)
            .ok()
            .filter(|&count| count <= MAX_PARTITIONS),
        _ => None,
    }
    .ok_or("an integer from 1 to 16384")
}

fn seconds(value: Value) -> Result<u16, &'static str> {
    match value {
        Value::Integer(seconds) => u16::try_from(seconds).ok(),
        _ => None,
    }
    .ok_or("an integer from 0 to 65535")
}

fn stage(value: Value) -> Result<Stage, &'static str> {
    match string(value).as_deref() {
        Some("native") => Ok(Stage::Native),
        Some("hv") => Ok(Stage::Hv),
        _ => Err("\"native\" or \"hv\""),
    }
}

/// `value`, if it's an integer from `low` to `high`.
fn integer(value: Value, low: u16, high: u16) -> Option<u16> {
    match value {
        Value::Integer(integer) => u16::try_from(integer)
            .ok()
            .filter(|integer| (low..=high).contains(integer)),
        _ => None,
    }
}

#[cfg(test)]
mod tests;
