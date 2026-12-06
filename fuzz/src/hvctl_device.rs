// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `hvctl-device` target: hv-ctl's device (`hv_partition::hvctl::device`), which hv routes the
//! root's accesses to its ECAM range and its register window to, on accesses of any size at any
//! offset of either range, and on hv's raises. The ranges sit where the fuzzer puts them, aligned
//! and apart. It checks hv-ctl.md's routing rules, restated here:
//! - hv refuses, with #GP in the root, an access of the ECAM range that isn't 1, 2, or 4 bytes, and
//!   one of the window that isn't 4 or 8 bytes, naturally aligned: `read` and `write` return
//!   `Refused` for exactly those;
//! - a function other than bus 0's function 0, and the window while BAR0 doesn't hold its address
//!   or Memory Space Enable is clear, read all ones, as an address that nothing decodes;
//! - a refused write, and one that nothing decodes, change nothing that the root can see and send
//!   nothing: function 0's header, BAR0's table and PBA where the window decodes, and hv's
//!   deliveries stay as they were;
//! - the table changes only through window writes that reach it: the target keeps it while the
//!   window decodes, and checks it whenever the window decodes again.

use arbitrary::Arbitrary;
use hv_partition::hvctl::device::Device;
use hv_partition::hvctl::message::{Delivery, Ipi};
use hv_partition::root::cpus::RootCpus;

#[cfg(test)]
mod tests;

/// The steps that a run takes at most, so that each input stays quick.
const STEPS: usize = 128;

/// The ECAM range's bytes (bus 0: 32 devices of 8 functions), a function's, and the register
/// window's, BAR0's size, as hv-ctl.md gives them.
const ECAM_BYTES: u64 = 0x10_0000;
const PAGE: u64 = 0x1000;
const WINDOW_BYTES: u64 = 0x2000;

/// The header's doublewords that the root can see change: hv-ctl.md's table, through MSI-X's.
const HEADER: u64 = 19;

/// The root's vCPUs that a run has at most.
const CPUS: usize = 8;

/// The device's ranges, its table's size, the root's vCPUs, and the steps.
#[derive(Arbitrary, Debug)]
pub struct Input {
    /// The ECAM range's and the window's addresses, which the target aligns down to 1 MByte and to
    /// BAR0's 8 KBytes; it moves the window to the other half of the address space if they overlap.
    pub ecam: u64,
    pub window: u64,
    /// The table's size, N, from 1 to 255 (0 stands for 1).
    pub entries: u8,
    /// The root's vCPUs' x2APIC IDs; a table that repeats one stands for one without vCPUs.
    pub cpus: Vec<Option<u8>>,
    pub steps: Vec<Step>,
}

/// A step: the root's access of `size` bytes (modulo 9) at `offset` in the ECAM range (if `ecam`)
/// or the window, a write of `value` if it's set; or hv's raise of an entry.
#[derive(Arbitrary, Debug)]
pub enum Step {
    Access {
        ecam: bool,
        offset: u32,
        size: u8,
        value: Option<u64>,
    },
    Raise(u8),
}

/// hv's deliveries, in order.
#[derive(Default)]
struct Log(Vec<Option<Ipi>>);

impl Delivery for Log {
    fn deliver(&mut self, ipi: Option<Ipi>) {
        self.0.push(ipi);
    }
}

/// Whether hv refuses an access of `size` bytes at `offset` in the ECAM range (if `ecam`), where a
/// function's page takes 1, 2, or 4 bytes, or in the window, which takes 4 or 8, naturally aligned.
fn refused(ecam: bool, offset: u64, size: u8) -> bool {
    if ecam {
        !matches!(size, 1 | 2 | 4) || !(offset % PAGE).is_multiple_of(u64::from(size))
    } else {
        !matches!(size, 4 | 8) || !offset.is_multiple_of(u64::from(size))
    }
}

/// The device's ranges, as placed.
struct Ranges {
    ecam: u64,
    window: u64,
}

impl Ranges {
    /// A doubleword of function 0's configuration space.
    fn config(&self, d: &Device, offset: u64) -> u64 {
        d.read(self.ecam + offset, 4).unwrap()
    }

    /// Whether an access at `offset` of the ECAM range (if `ecam`) or the window reaches the
    /// device: function 0's page, or the window while BAR0 holds its address and Memory Space
    /// Enable (Command bit 1) is set.
    fn reaches(&self, d: &Device, ecam: bool, offset: u64) -> bool {
        if ecam {
            offset < PAGE
        } else {
            let bar0 = (self.config(d, 0x14) << 32) | (self.config(d, 0x10) & !0xf);
            bar0 == self.window && self.config(d, 0x4) & 0x2 != 0
        }
    }

    /// What the root can see of the device, as it reads it: function 0's header, then BAR0's
    /// table of `entries` and its PBA, all ones where the window doesn't decode.
    fn snapshot(&self, d: &Device, entries: u64) -> Vec<u64> {
        let header = (0..HEADER).map(|i| self.ecam + 4 * i);
        let bar0 = (0..4 * entries)
            .chain(0x400..0x408)
            .map(|i| self.window + 4 * i);
        header.chain(bar0).map(|a| d.read(a, 4).unwrap()).collect()
    }

    /// BAR0's table of `entries`, as the window reads it.
    fn table(&self, d: &Device, entries: u64) -> Vec<u64> {
        (0..4 * entries)
            .map(|i| d.read(self.window + 4 * i, 4).unwrap())
            .collect()
    }
}

/// Runs access `step` on `d`, checks it against the routing rules, and returns whether it was a
/// window write that reached BAR0.
fn access(
    d: &mut Device,
    ranges: &Ranges,
    cpus: &RootCpus,
    log: &mut Log,
    entries: u64,
    step: &Step,
) -> bool {
    let Step::Access {
        ecam,
        offset,
        size,
        value,
    } = *step
    else {
        return false;
    };
    let (base, bytes) = if ecam {
        (ranges.ecam, ECAM_BYTES)
    } else {
        (ranges.window, WINDOW_BYTES)
    };
    let (offset, size) = (u64::from(offset) % bytes, size % 9);
    let refuse = refused(ecam, offset, size);
    let reached = ranges.reaches(d, ecam, offset);
    let Some(value) = value else {
        let r = d.read(base + offset, size);
        assert_eq!(r.is_err(), refuse, "{step:?}");
        if !refuse && !reached {
            let ones = u64::MAX >> (64 - 8 * u32::from(size));
            assert_eq!(r.ok(), Some(ones), "{step:?}");
        }
        return false;
    };
    let before = (refuse || !reached).then(|| (ranges.snapshot(d, entries), log.0.len()));
    let r = d.write(base + offset, size, value, cpus, log);
    assert_eq!(r.is_err(), refuse, "{step:?}");
    if let Some(before) = before {
        let after = (ranges.snapshot(d, entries), log.0.len());
        assert_eq!(after, before, "{step:?}");
    }
    !ecam && !refuse && reached
}

/// Runs `input`'s steps on a device at reset, checking each against the routing rules.
pub fn run(input: Input) {
    let ecam = input.ecam & !(ECAM_BYTES - 1);
    let mut window = input.window & !(WINDOW_BYTES - 1);
    let (e, w) = (u128::from(ecam), u128::from(window));
    if w < e + u128::from(ECAM_BYTES) && e < w + u128::from(WINDOW_BYTES) {
        window ^= 1 << 63;
    }
    let ranges = Ranges { ecam, window };
    let n = u16::from(input.entries.max(1));
    let ids: Vec<Option<u32>> = input
        .cpus
        .iter()
        .take(CPUS)
        .map(|id| id.map(u32::from))
        .collect();
    let cpus = RootCpus::new(&ids).unwrap_or_else(|| RootCpus::new(&[]).unwrap());
    let mut d = Device::new(ecam, window, n);
    let mut log = Log::default();
    let mut seen: Option<Vec<u64>> = None;
    for step in input.steps.iter().take(STEPS) {
        let wrote = match *step {
            Step::Raise(k) => {
                d.raise(u16::from(k), &cpus, &mut log);
                false
            }
            Step::Access { .. } => access(&mut d, &ranges, &cpus, &mut log, u64::from(n), step),
        };
        // The table changes only through window writes that reach it: the target keeps it while
        // the window decodes, and checks it whenever the window decodes again.
        if ranges.reaches(&d, false, 0) {
            let table = ranges.table(&d, u64::from(n));
            if let (Some(last), false) = (&seen, wrote) {
                assert_eq!(&table, last, "the table changed: {step:?}");
            }
            seen = Some(table);
        }
    }
}
