// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `hvctl-msix` target: hv-ctl's MSI-X table and pending bit array in BAR0
//! (`hv_partition::hvctl::msix`), on the root's accesses, which the fuzzer picks at every width and
//! offset, misaligned ones and ones that span two pages included, and on hv's raises and flushes of
//! its entries, with the function's gates open or closed. hv refuses any access that isn't 4 or 8
//! bytes, naturally aligned, with #GP (hv-ctl.md), and the model takes only the others, so the
//! target drops the refused ones and runs the rest. It keeps a shadow of BAR0, as hv-ctl.md gives
//! it at reset and as each step changes it, and of the messages that hv must send, and checks that:
//! - at reset, every entry is masked, with its address and data 0, and every other offset reads 0;
//! - a read returns its doublewords, and changes nothing;
//! - after each write, the table and the PBA read as the shadow: a write changes only the table's
//!   doublewords that it covers, but Vector Control's reserved bits, and the PBA, which is
//!   read-only, and every other offset ignore it;
//! - a raise of an entry within N sends its message, read then, while the gates are open and its
//!   mask is clear, and sets its pending bit otherwise;
//! - a flush sends, in entry order, each pending entry that nothing masks, and clears its bit;
//! - what hv sends is hv-ctl.md's message rule, restated here: an IPI, or a dropped message.
//!
//! At the end, all of BAR0 reads as the shadow.

use core::ops::Range;

use arbitrary::Arbitrary;
use hv_partition::hvctl::message::{Delivery, Ipi};
use hv_partition::hvctl::msix::Msix;
use hv_partition::root::cpus::RootCpus;

#[cfg(test)]
mod tests;

/// The steps that a run takes at most, so that each input stays quick.
const STEPS: usize = 128;

/// BAR0's size, 8 KBytes, and its doublewords, as hv-ctl.md gives them.
const BAR0_SIZE: u16 = 0x2000;
const BAR0_DWORDS: usize = 0x800;

/// The PBA's doublewords, from offset 1000h: a bit for each of at most 255 entries.
const PBA: Range<usize> = 0x400..0x408;

/// The root's vCPUs that a run has at most.
const CPUS: usize = 8;

/// The root's accesses to BAR0, and hv's raises and flushes, with N entries in the table.
#[derive(Arbitrary, Debug)]
pub struct Input {
    /// The table's size, N, from 1 to 255 (0 stands for 1).
    pub entries: u8,
    /// The root's vCPUs' x2APIC IDs, `None` for a CPU without one. A table that repeats an ID
    /// stands for one without vCPUs.
    pub cpus: Vec<Option<u8>>,
    pub steps: Vec<Step>,
}

/// A step: an access of the root, or hv's raise of entry `k` or flush, with the function's gates
/// `open` (`Config::open`).
#[derive(Arbitrary, Debug)]
pub enum Step {
    Access(Access),
    Raise { k: u8, open: bool },
    Flush { open: bool },
}

/// An access of the root: a read, or a write of `value`, of 1, 2, 4, or 8 bytes (`size` modulo 4
/// picks one) at `offset` in BAR0.
#[derive(Arbitrary, Debug)]
pub struct Access {
    pub write: bool,
    pub offset: u16,
    pub size: u8,
    pub value: u64,
}

/// hv's deliveries, in order.
#[derive(Default)]
struct Log(Vec<Option<Ipi>>);

impl Delivery for Log {
    fn deliver(&mut self, ipi: Option<Ipi>) {
        self.0.push(ipi);
    }
}

/// The bits of BAR0's doubleword `i` that a write keeps, with `entries` entries: all of an entry's
/// Message Address and Message Data, only the mask (bit 0) of its Vector Control, and none past
/// the table.
fn kept(i: usize, entries: usize) -> u32 {
    if i >= 4 * entries {
        0
    } else if i % 4 == 3 {
        1
    } else {
        u32::MAX
    }
}

/// What hv sends for entry `k` of `shadow` (hv-ctl.md, "Delivery"), with the root's vCPUs `ids`:
/// an IPI for a message whose address is 0000_0000_FEEx_xxxxh, with bit 2 (logical) and bits 11:4
/// clear, and whose data has fixed or lowest-priority delivery (bits 10:8), an edge trigger (bit 15
/// clear), and a vector of 16 or more, to the root vCPU whose x2APIC ID is in address bits 19:12;
/// `None`, a dropped message, for any other.
fn sent(shadow: &[u32], k: usize, ids: &[Option<u32>]) -> Option<Ipi> {
    let address = u64::from(shadow[4 * k]) | (u64::from(shadow[4 * k + 1]) << 32);
    let data = shadow[4 * k + 2];
    let destination = ((address >> 12) & 0xff) as u32;
    let accepted = address >> 20 == 0xfee
        && address & 0xff4 == 0
        && (data >> 8) & 7 <= 1
        && data & 0x8000 == 0
        && data & 0xff >= 16;
    let vector = data as u8;
    (accepted && ids.contains(&Some(destination))).then_some(Ipi {
        destination,
        vector,
    })
}

/// Where entry `k`'s pending bit is in the shadow: its PBA doubleword, and the bit.
fn pending_bit(k: usize) -> (usize, u32) {
    (PBA.start + k / 32, 1 << (k % 32))
}

/// Checks that BAR0's doublewords in `range` read as `shadow`.
fn check(m: &Msix, shadow: &[u32], range: Range<usize>) {
    for i in range {
        let offset = u16::try_from(4 * i).unwrap();
        assert_eq!(m.read(offset, 4), u64::from(shadow[i]), "doubleword {i:#x}");
    }
}

/// Runs `access` on `m`, unless hv refuses it, and checks it against `shadow`.
fn apply(m: &mut Msix, shadow: &mut [u32], entries: usize, access: &Access) {
    let size = [1, 2, 4, 8][usize::from(access.size % 4)];
    let offset = access.offset % BAR0_SIZE;
    if size < 4 || !offset.is_multiple_of(u16::from(size)) {
        // hv refuses it with #GP, before the model.
        return;
    }
    let (i, span) = (usize::from(offset / 4), usize::from(size / 4));
    if access.write {
        m.write(offset, size, access.value);
        for k in 0..span {
            let (keep, part) = (kept(i + k, entries), (access.value >> (32 * k)) as u32);
            shadow[i + k] = (shadow[i + k] & !keep) | (part & keep);
        }
        check(m, shadow, 0..4 * entries);
        check(m, shadow, PBA);
        check(m, shadow, i..i + span);
    } else {
        let expected = (0..span).fold(0, |v, k| v | (u64::from(shadow[i + k]) << (32 * k)));
        assert_eq!(m.read(offset, size), expected, "{access:?}");
    }
}

/// Runs `input`'s steps on a table at reset, checking each against the shadow.
pub fn run(input: Input) {
    let n = u16::from(input.entries.max(1));
    let entries = usize::from(n);
    let ids: Vec<Option<u32>> = input
        .cpus
        .iter()
        .take(CPUS)
        .map(|id| id.map(u32::from))
        .collect();
    let cpus = RootCpus::new(&ids).unwrap_or_else(|| RootCpus::new(&[]).unwrap());
    let mut m = Msix::new(n);
    let (mut log, mut expected) = (Log::default(), Vec::new());
    // At reset, each entry's Vector Control masks it, and every other doubleword is 0.
    let mut shadow: Vec<u32> = (0..BAR0_DWORDS)
        .map(|i| u32::from(i < 4 * entries && i % 4 == 3))
        .collect();
    check(&m, &shadow, 0..BAR0_DWORDS);
    for step in input.steps.iter().take(STEPS) {
        match step {
            Step::Access(a) => apply(&mut m, &mut shadow, entries, a),
            Step::Raise { k, open } => {
                m.raise(u16::from(*k), *open, &cpus, &mut log);
                let k = usize::from(*k);
                if k < entries {
                    let (i, bit) = pending_bit(k);
                    if *open && shadow[4 * k + 3] & 1 == 0 {
                        expected.push(sent(&shadow, k, cpus.ids()));
                        shadow[i] &= !bit;
                    } else {
                        shadow[i] |= bit;
                    }
                }
            }
            Step::Flush { open } => {
                m.flush(*open, &cpus, &mut log);
                for k in 0..entries {
                    let (i, bit) = pending_bit(k);
                    if *open && shadow[4 * k + 3] & 1 == 0 && shadow[i] & bit != 0 {
                        expected.push(sent(&shadow, k, cpus.ids()));
                        shadow[i] &= !bit;
                    }
                }
            }
        }
        assert_eq!(log.0, expected, "{step:?}");
        check(&m, &shadow, PBA);
    }
    check(&m, &shadow, 0..BAR0_DWORDS);
}
