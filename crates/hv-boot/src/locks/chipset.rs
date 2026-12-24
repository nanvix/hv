// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What decides where the PM1 ports are, on Intel's chipsets, and what hv keeps from the root of
//! it: hv's hardware model of these chipsets (docs/TRUSTED.md, "Hardware models").
//!
//! hv polices the ports of the PM1 control registers that the FADT names, so that the root puts the
//! platform into no sleep state but S5 (T3). The chipset decides where those ports are. A root that
//! moved them could ask for S3 at the new ones, which hv doesn't police, and the platform would
//! resume without hv. The datasheets of the chipsets in [`CHIPSETS`] name no lock for that, so hv
//! keeps the root from each way to it:
//! - The power-management controller (PMC, 00:1f.2) has the ports' base in its configuration space,
//!   at offset 20h. The chipset's fabric has a copy, in its segment PSF3, and sends the PMC the
//!   accesses that match it. hv hides the PMC from the root, as it hides AMD's IOMMUs.
//! - DMI, the chipset's link to the processor, can send the PMC a second range of ports, ACPIBA.
//!   Published firmware code leaves it off on these chipsets, and hv refuses to start where it's on.
//! - P2SB (00:1f.1), the bridge to the registers of the fabric and of DMI, reaches them in two ways.
//!   Its configuration registers at D0h to DFh send a message to any port of the chipset's sideband,
//!   so hv hides P2SB, too. And its memory range has the registers of port `n` in the 64 KiB at
//!   `n << 16`: hv keeps from the root the ports of the fabric's segments, DMI's, and the two that
//!   broadcast ([`Found::windows`]).
//!
//! So hv needs no lock of firmware's, nor that firmware hides or masks anything. As a rule, it hides
//! both functions, and Intel's reference code has P2SB mask the fabric's ports, too. But that a
//! function's registers read as ones doesn't show that writes are dropped: P2SB's own HIDE lets them
//! through. [`Firmware`] says what hv found, for its log.
//!
//! P2SB's memory range has 16 MiB, or 256 MiB on the desktop chipsets. There, bits 27:24 of an
//! address are bits 19:16 of the register's offset: past the first 16 MiB come the same ports'
//! registers from 64 KiB on, so hv keeps all of that from the root. The other ports in the first
//! 16 MiB stay the root's, whose drivers use some of them, such as the GPIO controllers'.
//!
//! hv takes two things on trust, which no datasheet says:
//! - The PMC takes commands from software, at a mailbox in its memory registers, and one of them is
//!   a write to an address (743845, §4.4). The root keeps the mailbox, which Linux needs for USB-C.
//!   hv takes it that the PMC's firmware doesn't move the ports for the root.
//! - VT-d keeps the root's devices out of these windows only if a request gets to it before anything
//!   in the chipset decodes its address, as VT-d's specification demands (§3.17). For the devices
//!   inside the chipset, that's up to how firmware set up the fabric.
//!
//! The sources are Intel's datasheets, by their document numbers: 631119 and 631120 for the 500
//! series, 691222 and 710279 for the 600 series on the processor's package, 648364 and 742460 for
//! the 600 series, and 743835 and 743845 for the 700 series. Of the ports, they give DMI's alone.
//! The fabric's come from Intel's code for the 300 and the 500 series (`CoffeelakeSiliconPkg` and
//! `TigerlakeSiliconPkg` in edk2-platforms, at commit c1c326f43d31), and from coreboot's for the 500
//! to 700 series (`soc/intel/tigerlake` and `soc/intel/alderlake`, at commit 7181b895c), which also
//! has the two that broadcast.
//!
//! Three things look like more than they are. coreboot calls bit 17 of the PMC's GEN_PMCON_B a lock
//! of the ports' base, but the datasheets have it lock a setting of the voltage regulators. The
//! processor's REGBAR is a window like P2SB's, but its ports are the processor's own (631122,
//! §3.6.1). And VMD's CFGBAR shows the configuration spaces of the devices behind it alone.

use alloc::vec::Vec;
use core::fmt;

use vstd::prelude::*;

use super::table::INTEL;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Chipsets that hv knows, by the PCI device IDs of their bridge at 00:1f.0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Chipset {
    /// The first of the device IDs, and the last.
    pub first: u16,
    pub last: u16,
    /// Whether they're the desktop's, on which P2SB's memory range may have 256 MiB.
    pub desktop: bool,
}

/// The chipsets that hv knows, from the "Device and Revision ID" tables of their datasheets' volume
/// 1.
pub const CHIPSETS: [Chipset; 4] = [
// 500 series, on the processor's package (631119, Table 6).

    Chipset { first: 0xa080, last: 0xa09f, desktop: false },
    // 600 series, on the processor's package (691222, Table 5).
    Chipset { first: 0x5180, last: 0x519f, desktop: false },
    // 600 series (648364, Table 6).
    Chipset { first: 0x7a80, last: 0x7a9f, desktop: true },
    // 700 series (743835, Table 7).
    Chipset { first: 0x7a00, last: 0x7a1f, desktop: true },
];

/// The bridge whose device ID tells the chipset, 00:1f.0, by its DeviceID: bus in bits 15:8, device
/// in 7:3, and function in 2:0.
pub const BRIDGE: u16 = 0xf8;

/// P2SB, 00:1f.1.
pub const P2SB: u16 = 0xf9;

/// The power-management controller, 00:1f.2.
pub const PMC: u16 = 0xfa;

/// The functions that hv hides from the root.
pub const HIDDEN: [u16; 2] = [P2SB, PMC];

/// The offset of a function's vendor and device IDs.
pub const ID: u16 = 0x00;

/// What a function's registers read as where it's hidden, or where there's none.
pub const NOTHING: u32 = 0xffff_ffff;

/// The doubleword of a function's command register, and its Memory Space Enable: while that's clear,
/// the function doesn't answer in its memory range.
pub const COMMAND: u16 = 0x04;

pub const MEMORY_SPACE: u32 = 1 << 1;

/// P2SB's base register, SBREG_BAR, and its upper half, SBREG_BARH.
pub const BASE_LOW: u16 = 0x10;

pub const BASE_HIGH: u16 = 0x14;

/// P2SBC, P2SB's control register. Its MASKLOCK (bit 17) locks the masks of the sideband's ports,
/// and its SBILOCK (bit 31) the registers that send messages. Software can write each of these two
/// only once.
pub const CONTROL: u16 = 0xe0;

pub const MASK_LOCK: u32 = 1 << 17;

pub const MESSAGE_LOCK: u32 = 1 << 31;

/// P2SBC's second byte, whose bit 0 is HIDE, P2SBC's bit 8: with it set, P2SB's configuration
/// registers read as ones, and writes still reach them. The byte's other bits are reserved. hv
/// writes this byte alone, since a wider write would reach MASKLOCK or SBILOCK, and lock it open.
pub const HIDE_BYTE: u16 = 0xe1;

pub const HIDE: u8 = 1 << 0;

/// P2SB's masks of ports A0h to BFh (EPMASK5) and E0h to FFh (EPMASK7), a bit for each: with it set,
/// P2SB sends nothing to the port. And in them, the bits of PSF1 to PSF4 and of the two ports that
/// broadcast.
pub const MASK_FABRIC: u16 = 0x234;

pub const MASK_BROADCASTS: u16 = 0x23c;

pub const FABRIC_BITS: u32 = 0x3c00_0000;

pub const BROADCAST_BITS: u32 = 0xc000_0000;

/// The bytes of P2SB's memory range that belong to one port.
pub const PORT_BYTES: u64 = 0x1_0000;

/// The ports of the fabric's segments: PSF1 to PSF4's, from the first to the last; PSF8's, PSF7's,
/// and PSF6's; and that of the CSME's own segment. No one chipset is known to have them all.
pub const FABRIC_FIRST: u64 = 0xba;

pub const FABRIC_LAST: u64 = 0xbd;

pub const FURTHER_FIRST: u64 = 0x7d;

pub const FURTHER_LAST: u64 = 0x7f;

pub const CSME: u64 = 0x8f;

/// DMI's port.
pub const DMI: u64 = 0x88;

/// The first of the two ports that broadcast. The other one is FFh, the last port.
pub const BROADCASTS: u64 = 0xfe;

/// The ports that hv keeps from the root, in runs that a window can hold: each run's first port, and
/// its window's order.
const KEPT: [(u64, u8); 7] = [
    (FURTHER_FIRST, 4),
    (FURTHER_FIRST + 1, 5),
    (DMI, 4),
    (CSME, 4),
    (FABRIC_FIRST, 5),
    (FABRIC_FIRST + 2, 5),
    (BROADCASTS, 5),
];

/// ACPIBA, in P2SB's memory range: at 27B4h of DMI's port. While its enable bit, bit 0, is clear,
/// DMI sends the PMC no range of ports.
pub const ACPIBA: u64 = 0x88_27b4;

pub const ACPIBA_ENABLE: u32 = 1 << 0;

/// The bytes of P2SB's memory range: 16 MiB, 256 ports' registers, and 256 MiB where the desktop
/// chipsets have more.
pub const NARROW: u64 = 0x100_0000;

pub const WIDE: u64 = 0x1000_0000;

/// hv's accesses to these registers at boot, on the bootstrap processor, before the others start.
/// hv's glue makes them on hardware (`hv/src/chipset.rs`), and the host tests on a model of P2SB.
/// The configuration ports reach the first 256 bytes of a function's configuration space.
pub trait Access {
    /// The end of the memory that `read_memory` reaches: the entry identity map's.
    spec fn end(&self) -> u64;

    /// What hv has read so far.
    spec fn readings(&self) -> Seq<spec::Reading>;

    /// The bytes that hv has written so far, each at P2SB's HIDE_BYTE.
    spec fn writes(&self) -> Seq<u8>;

    /// The doubleword at `offset` of `function`'s configuration space, through the configuration
    /// ports.
    fn read_ports(&mut self, function: u16, offset: u16) -> (value: u32)
        requires
            offset < 0x100,
            offset % 4 == 0,
        ensures
            final(self).end() == old(self).end(),
            final(self).readings() == old(self).readings().push(
                spec::Reading::Ports { function, offset, value },
            ),
            final(self).writes() == old(self).writes(),
    ;

    /// Writes the byte `value`, and nothing else, at `offset` of `function`'s configuration space,
    /// through the configuration ports.
    fn write_ports(&mut self, function: u16, offset: u16, value: u8)
        requires
            function == P2SB,
            offset == HIDE_BYTE,
            value == 0 || value == HIDE,
        ensures
            final(self).end() == old(self).end(),
            final(self).readings() == old(self).readings(),
            final(self).writes() == old(self).writes().push(value),
    ;

    /// The doubleword at physical address `address`, uncached.
    fn read_memory(&mut self, address: u64) -> (value: u32)
        requires
            address % 4 == 0,
            address + 4 <= old(self).end(),
        ensures
            final(self).end() == old(self).end(),
            final(self).readings() == old(self).readings().push(
                spec::Reading::Memory { address, value },
            ),
            final(self).writes() == old(self).writes(),
    ;
}

/// What firmware had done about these ways, which hv logs, and doesn't rely on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Firmware {
    /// Whether it had hidden P2SB, and the PMC: whether their IDs read as ones.
    pub hid_p2sb: bool,
    pub hid_pmc: bool,
    /// Whether P2SB masks PSF1 to PSF4's ports and the two that broadcast, and whether the masks are
    /// locked.
    pub masked: bool,
    pub masks_locked: bool,
    /// Whether P2SB's registers that send messages are locked.
    pub messages_locked: bool,
}

/// The chipset's registers, as hv found them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Found {
    /// The device ID of its bridge.
    pub bridge: u16,
    /// P2SB's memory range: its first byte, and its size.
    pub base: u64,
    pub size: u64,
    pub firmware: Firmware,
}

/// Why hv refuses to start on a chipset: the root could move the PM1 ports there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// hv doesn't know the chipset whose bridge has these PCI vendor and device IDs.
    Unknown { vendor: u16, device: u16 },
    /// The firmware's MCFG gives P2SB no page that hv can read.
    NoPage,
    /// P2SB can't be read, even after hv took it out of hiding: its IDs' doubleword reads `ports`
    /// through the configuration ports, and `page` at its ECAM page.
    Unreadable { ports: u32, page: u32 },
    /// P2SB doesn't answer in its memory range: its command register's doubleword is `command`.
    Off { command: u32 },
    /// P2SB's base register, `low` and `high`, gives no memory range that hv can read.
    Range { low: u32, high: u32 },
    /// ACPIBA reads `acpiba`, with its enable bit set: DMI sends the PMC a range of ports, which may
    /// be others than the FADT's, or DMI's registers can't be read.
    SecondRange { acpiba: u32 },
}

/// The chipset whose bridge has the IDs in doubleword `id`. hv refuses one that it doesn't know.
pub fn known(id: u32) -> (r: Result<Chipset, Refusal>)
    ensures
        match r {
            Ok(chipset) => spec::is(id, chipset),
            Err(_) => forall|chipset: Chipset| !#[trigger] spec::is(id, chipset),
        },
{
    let device = (id >> 16) as u16;
    let unknown = Refusal::Unknown { vendor: id as u16, device };
    if id as u16 != INTEL {
        return Err(unknown);
    }
    let mut i: usize = 0;
    while i < CHIPSETS.len()
        invariant
            i <= CHIPSETS.len(),
            id as u16 == INTEL,
            device == (id >> 16) as u16,
            forall|j: int|
                #![trigger CHIPSETS@[j]]
                0 <= j < i ==> !(CHIPSETS@[j].first <= device <= CHIPSETS@[j].last),
        decreases CHIPSETS.len() - i,
    {
        let chipset = CHIPSETS[i];
        if chipset.first <= device && device <= chipset.last {
            assert(CHIPSETS@[i as int] == chipset);
            return Ok(chipset);
        }
        i += 1;
    }
    proof {
        assert forall|chipset: Chipset| !#[trigger] spec::is(id, chipset) by {
            if spec::is(id, chipset) {
                let j = choose|j: int| 0 <= j < CHIPSETS@.len() && CHIPSETS@[j] == chipset;
                assert(CHIPSETS@[j].first <= device <= CHIPSETS@[j].last);
            }
        }
    }
    Err(unknown)
}

/// P2SB's memory range on `chipset`, its first byte and its size, from its base register's halves,
/// `low` and `high`: none unless they're a 64-bit memory range's, below `end`. On the desktop
/// chipsets, the range has 256 MiB where bits 27:24 of its base are 0, as those of such a range
/// always are.
fn range(chipset: &Chipset, low: u32, high: u32, end: u64) -> (r: Option<(u64, u64)>)
    ensures
        r == spec::range(*chipset, low, high, end),
{
    let base = ((high as u64) << 32u64) | ((low & 0xff00_0000) as u64);
    let size = if chipset.desktop && low & 0x0f00_0000 == 0 {
        WIDE
    } else {
        NARROW
    };
    if low & 0x00ff_ffff != 4 || base == 0 || size > end || base > end - size {
        return None;
    }
    Some((base, size))
}

/// Finds P2SB's memory range, and checks that DMI has no range of its own for the PM1 ports, on the
/// chipset that `access` reaches, with P2SB's ECAM page, `page`, if there's one. If P2SB is hidden,
/// hv takes it out of hiding for its reads, and hides it again right after them. hv reads P2SB's
/// masks at its page, since the configuration ports don't reach them, once P2SB's IDs read the same
/// both ways, which shows that the page is P2SB's. `end` is the end of the memory that `access`
/// reaches. It finds the range only where what it read allows it ([`spec::allowed`]).
pub fn find<A: Access>(access: &mut A, page: Option<u64>, end: u64) -> (r: Result<Found, Refusal>)
    requires
        end == old(access).end(),
        page matches Some(page) ==> page % 0x1000 == 0 && page + 0x1000 <= end,
    ensures
        final(access).end() == old(access).end(),
        spec::hidden_again(old(access).writes(), final(access).writes()),
        r matches Ok(found) ==> {
            &&& found.wf()
            &&& page matches Some(page) && exists|v: spec::Values| #[trigger]
                spec::allowed(v, final(access).readings(), page, end, found)
        },
{
    let ghost n = access.readings().len() as int;
    let id = access.read_ports(BRIDGE, ID);
    let bridge = (id >> 16) as u16;
    let chipset = known(id)?;
    let page = match page {
        Some(page) => page,
        None => return Err(Refusal::NoPage),
    };
    let hid_pmc = access.read_ports(PMC, ID) == NOTHING;
    let hid_p2sb = access.read_ports(P2SB, ID) == NOTHING;
    if hid_p2sb {
        access.write_ports(P2SB, HIDE_BYTE, 0);
    }
    let ports = access.read_ports(P2SB, ID);
    let command = access.read_ports(P2SB, COMMAND);
    let low = access.read_ports(P2SB, BASE_LOW);
    let high = access.read_ports(P2SB, BASE_HIGH);
    let control = access.read_ports(P2SB, CONTROL);
    let shown = access.read_memory(page + ID as u64);
    let readable = ports as u16 == INTEL && shown == ports;
    let mut fabric = 0;
    let mut broadcasts = 0;
    if readable {
        fabric = access.read_memory(page + MASK_FABRIC as u64);
        broadcasts = access.read_memory(page + MASK_BROADCASTS as u64);
    }
    if hid_p2sb {
        access.write_ports(P2SB, HIDE_BYTE, HIDE);
    }
    if !readable {
        return Err(Refusal::Unreadable { ports, page: shown });
    }
    if command & MEMORY_SPACE == 0 {
        return Err(Refusal::Off { command });
    }
    let (base, size) = match range(&chipset, low, high, end) {
        Some(range) => range,
        None => return Err(Refusal::Range { low, high }),
    };
    proof {
        proofs::lemma_range(chipset, low, high, end);
    }
    let acpiba = access.read_memory(base + ACPIBA);
    if acpiba & ACPIBA_ENABLE != 0 {
        return Err(Refusal::SecondRange { acpiba });
    }
    let firmware = Firmware {
        hid_p2sb,
        hid_pmc,
        masked: fabric & FABRIC_BITS == FABRIC_BITS && broadcasts & BROADCAST_BITS
            == BROADCAST_BITS,
        masks_locked: control & MASK_LOCK != 0,
        messages_locked: control & MESSAGE_LOCK != 0,
    };
    let found = Found { bridge, base, size, firmware };
    proof {
        let r = access.readings();
        assert(r[n] is Ports && r[n + 3] is Ports && r[n + 4] is Ports);
        assert(r[n + 5] is Ports && r[n + 6] is Ports);
        assert(r[n + 8] is Memory && r[n + 11] is Memory);
        let v = spec::Values { chipset, bridge: id, ids: ports, command, low, high, acpiba };
        assert(spec::allowed(v, r, page, end, found));
    }
    Ok(found)
}

/// A window of P2SB's memory range: 2^`order` pages of 4 KiB from `base` on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Window {
    pub base: u64,
    pub order: u8,
}

impl Found {
    /// The windows of P2SB's memory range that hv keeps from the root, by their addresses: the ports
    /// of the fabric's segments and of DMI, the two that broadcast, and all that lies past the first
    /// 16 MiB. The other ports stay the root's.
    pub fn windows(&self) -> (windows: Vec<Window>)
        requires
            self.wf(),
        ensures
            forall|i: int|
                #![trigger windows@[i]]
                0 <= i < windows@.len() ==> {
                    &&& self.base <= windows@[i].base
                    &&& windows@[i].end() <= self.base + self.size
                    &&& windows@[i].order < 16
                },
            forall|a: int|
                spec::held(windows@, a) <==> #[trigger] spec::kept(
                    self.base as int,
                    self.size as int,
                    a,
                ),
    {
        let base = self.base;
        proof {
            proofs::lemma_sizes();
        }
        let mut windows: Vec<Window> = Vec::new();
        let mut i: usize = 0;
        while i < KEPT.len()
            invariant
                self.wf(),
                base == self.base,
                i <= KEPT.len(),
                windows@.len() == i,
                forall|j: int| #![trigger KEPT@[j]] 0 <= j < KEPT@.len() ==> KEPT@[j].0 <= 0xff,
                forall|j: int|
                    #![trigger windows@[j]]
                    0 <= j < i ==> {
                        &&& windows@[j].base == base + KEPT@[j].0 * PORT_BYTES
                        &&& windows@[j].order == KEPT@[j].1
                    },
            decreases KEPT.len() - i,
        {
            let (port, order) = KEPT[i];
            assert(KEPT@[i as int].0 == port);
            windows.push(Window { base: base + port * PORT_BYTES, order });
            i += 1;
        }
        if self.size == WIDE {
            windows.push(Window { base: base + NARROW, order: 12 });
            windows.push(Window { base: base + 2 * NARROW, order: 13 });
            windows.push(Window { base: base + 4 * NARROW, order: 14 });
            windows.push(Window { base: base + 8 * NARROW, order: 15 });
        }
        proof {
            proofs::lemma_windows(base as int, self.size as int, windows@);
        }
        windows
    }
}

/// Says why hv refuses to start, for its log. Verus has no model of `core::fmt`, so it skips this
/// (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Refusal::Unknown {
                vendor,
                device,
            } => write!(
                f,
                "hv doesn't know the chipset whose bridge is {vendor:04x}:{device:04x}, so it can't \
                 keep the root from moving the PM1 ports"
            ),
            Refusal::NoPage => f.write_str(
                "the firmware's MCFG gives no page of configuration space for P2SB (00:1f.1)",
            ),
            Refusal::Unreadable {
                ports,
                page,
            } => write!(
                f,
                "P2SB (00:1f.1) can't be read: its IDs read {ports:#010x} through the ports, and \
                 {page:#010x} at its ECAM page"
            ),
            Refusal::Off {
                command,
            } => write!(
                f,
                "P2SB (00:1f.1) is off: its command register reads {command:#010x}, with Memory \
                 Space Enable clear"
            ),
            Refusal::Range {
                low,
                high,
            } => write!(
                f,
                "P2SB's base register, {high:#010x} and {low:#010x}, gives no memory range that hv \
                 can read"
            ),
            Refusal::SecondRange {
                acpiba,
            } => write!(
                f,
                "DMI gives the PM1 ports a second range: ACPIBA reads {acpiba:#010x}, with its \
                 enable bit set"
            ),
        }
    }
}

} // verus!
