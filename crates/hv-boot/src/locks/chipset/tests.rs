// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use alloc::collections::BTreeMap;
use alloc::string::ToString;
use alloc::vec::Vec;

use super::*;

/// The end of the tests' identity map.
const END: u64 = 0x1_0000_0000;

/// P2SB's ECAM page, where configuration space starts at C0000000h, as on most of these chipsets'
/// machines.
const PAGE: u64 = 0xc00f_9000;

/// What hv does to the chipset's registers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Step {
    /// A read of a doubleword through the configuration ports: the function, and the offset.
    Ports(u16, u16),
    /// A write of a byte through them.
    Byte(u16, u16, u8),
    /// A read of a doubleword in memory.
    Memory(u64),
}

/// A chipset: the doublewords of its functions' configuration spaces, by function and offset, DMI's
/// ACPIBA, and what hv did to them. P2SB's registers are those that the datasheet of the
/// 500 series lists (631120, §3.1), with their values after a reset, but for what firmware sets up.
struct Model {
    config: BTreeMap<(u16, u16), u32>,
    acpiba: u32,
    steps: Vec<Step>,
}

impl Model {
    /// The chipset whose bridge is `bridge`, with P2SB's memory range at `base`, as Intel's
    /// reference firmware and coreboot leave it: both functions hidden, the fabric's ports and the
    /// broadcasts masked, the masks locked, and DMI's own range for the PM1 ports off.
    fn new(bridge: u16, base: u64) -> Self {
        let id = |device: u16| u32::from(device) << 16 | u32::from(INTEL);
        // The PMC is hidden in the fabric, so nothing answers there.
        let config = [
            ((BRIDGE, ID), id(bridge)),
            ((P2SB, ID), id(0xa0a0)),
            ((P2SB, COMMAND), 0x0000_0006),
            ((P2SB, 0x08), 0x0580_0020),
            ((P2SB, BASE_LOW), base as u32 | 0x4),
            ((P2SB, BASE_HIGH), (base >> 32) as u32),
            ((P2SB, CONTROL), MASK_LOCK | u32::from(HIDE) << 8),
            ((P2SB, MASK_FABRIC), FABRIC_BITS),
            ((P2SB, MASK_BROADCASTS), BROADCAST_BITS),
        ];
        Self {
            config: config.into(),
            acpiba: 0,
            steps: Vec::new(),
        }
    }

    /// Takes a function out of hiding: P2SB, or the PMC.
    fn show(&mut self, function: u16) {
        if function == P2SB {
            *self.at(P2SB, CONTROL) &= !(u32::from(HIDE) << 8);
        } else {
            self.config.insert((PMC, ID), 0xa0a1_8086);
        }
    }

    fn at(&mut self, function: u16, offset: u16) -> &mut u32 {
        self.config.get_mut(&(function, offset)).unwrap()
    }

    /// The doubleword at `offset` of `function`'s configuration space, as a read of it gives it.
    fn read(&self, function: u16, offset: u16) -> u32 {
        let hidden = self.config[&(P2SB, CONTROL)] & u32::from(HIDE) << 8 != 0;
        if function == P2SB && hidden {
            return NOTHING;
        }
        let value = self.config.get(&(function, offset));
        value.copied().unwrap_or(NOTHING)
    }

    fn base(&self) -> u64 {
        let half = |offset| u64::from(self.config[&(P2SB, offset)]);
        half(BASE_HIGH) << 32 | half(BASE_LOW) & 0xff00_0000
    }

    fn find(&mut self) -> Result<Found, Refusal> {
        find(self, Some(PAGE), END)
    }
}

impl Access for Model {
    fn read_ports(&mut self, function: u16, offset: u16) -> u32 {
        self.steps.push(Step::Ports(function, offset));
        self.read(function, offset)
    }

    fn write_ports(&mut self, function: u16, offset: u16, value: u8) {
        self.steps.push(Step::Byte(function, offset, value));
        let (word, shift) = (offset & !3, u32::from(offset & 3) * 8);
        let old = *self.at(function, word);
        *self.at(function, word) = old & !(0xff << shift) | u32::from(value) << shift;
    }

    fn read_memory(&mut self, address: u64) -> u32 {
        self.steps.push(Step::Memory(address));
        if address == self.base() + 0x88_27b4 {
            self.acpiba
        } else if address & !0xfff == PAGE {
            self.read(P2SB, (address & 0xfff) as u16)
        } else {
            0
        }
    }
}

/// hv takes a hidden P2SB out of hiding for its reads alone: a byte's write before them, and one
/// right after them, and nothing else. So P2SBC's locks, which software can write only once, are as
/// firmware left them, and so is HIDE. Where P2SB isn't hidden, hv writes nothing.
#[test]
fn unhides_p2sb_for_its_reads_with_a_byte() {
    use Step::{Byte, Memory, Ports};
    let reads = [
        Ports(P2SB, 0x00),
        Ports(P2SB, 0x04),
        Ports(P2SB, 0x10),
        Ports(P2SB, 0x14),
        Ports(P2SB, 0xe0),
        Memory(PAGE),
        Memory(PAGE + 0x234),
        Memory(PAGE + 0x23c),
    ];
    let first = [Ports(BRIDGE, 0), Ports(PMC, 0), Ports(P2SB, 0)];
    let acpiba = Memory(0xfd88_27b4);

    let mut hidden = Model::new(0xa082, 0xfd00_0000);
    *hidden.at(P2SB, CONTROL) = u32::from(HIDE) << 8;
    let before = hidden.config.clone();
    hidden.find().unwrap();
    let mut steps = first.to_vec();
    steps.push(Byte(P2SB, 0xe1, 0));
    steps.extend(reads);
    steps.extend([Byte(P2SB, 0xe1, 1), acpiba]);
    assert_eq!(hidden.steps, steps);
    assert_eq!(hidden.config, before);

    let mut open = Model::new(0xa082, 0xfd00_0000);
    open.show(P2SB);
    open.find().unwrap();
    let mut steps = first.to_vec();
    steps.extend(reads);
    steps.push(acpiba);
    assert_eq!(open.steps, steps);
}

/// hv finds the range, and says what firmware had done, whether it did everything or nothing.
#[test]
fn finds_the_range_and_says_what_firmware_did() {
    let all = Firmware {
        hid_p2sb: true,
        hid_pmc: true,
        masked: true,
        masks_locked: true,
        messages_locked: false,
    };
    let laptop = |firmware| Found {
        bridge: 0xa082,
        base: 0xfd00_0000,
        size: NARROW,
        firmware,
    };
    let mut model = Model::new(0xa082, 0xfd00_0000);
    assert_eq!(model.find(), Ok(laptop(all)));

    model.show(P2SB);
    model.show(PMC);
    *model.at(P2SB, CONTROL) = MESSAGE_LOCK;
    // One of the fabric's four ports isn't masked.
    *model.at(P2SB, MASK_FABRIC) = 0x2c00_0000;
    let little = Firmware {
        hid_p2sb: false,
        hid_pmc: false,
        masked: false,
        masks_locked: false,
        messages_locked: true,
    };
    assert_eq!(model.find(), Ok(laptop(little)));
}

/// The range has 16 MiB on the chipsets on the processor's package. On the desktop's, it has 256
/// MiB, but for a base that such a range can't have.
#[test]
fn takes_the_ranges_size_from_the_chipset_and_the_base() {
    let size = |bridge, base| Model::new(bridge, base).find().map(|found| found.size);
    assert_eq!(size(0x5182, 0xe000_0000), Ok(NARROW));
    for bridge in [0x7a84, 0x7a04] {
        assert_eq!(size(bridge, 0xe000_0000), Ok(WIDE));
        assert_eq!(size(bridge, 0xfd00_0000), Ok(NARROW));
    }
}

/// hv refuses each chipset on which it can't keep the root from the ports' base, and P2SB is hidden
/// again wherever it was. The first and the last device ID of each range are known, and the ones
/// beside them aren't.
#[test]
fn refuses_what_it_cant_keep_from_the_root() {
    let refused = |change: &dyn Fn(&mut Model), refusal, why: &str| {
        let mut model = Model::new(0xa082, 0xfd00_0000);
        change(&mut model);
        let before = model.config.clone();
        assert_eq!(model.find(), Err(refusal));
        assert_eq!(model.config, before);
        assert_eq!(refusal.to_string(), why);
    };
    refused(
        // ICH9's, QEMU's q35.
        &|m| *m.at(BRIDGE, ID) = 0x2918_8086,
        Refusal::Unknown {
            vendor: INTEL,
            device: 0x2918,
        },
        "hv doesn't know the chipset whose bridge is 8086:2918, so it can't keep the root from \
         moving the PM1 ports",
    );
    refused(
        // Nothing answers at P2SB's function, hidden or not.
        &|m| *m.at(P2SB, ID) = NOTHING,
        Refusal::Unreadable {
            ports: NOTHING,
            page: NOTHING,
        },
        "P2SB (00:1f.1) can't be read: its IDs read 0xffffffff through the ports, and 0xffffffff at \
         its ECAM page",
    );
    refused(
        // P2SB leaves its range to whatever else answers there.
        &|m| *m.at(P2SB, COMMAND) = 0x4,
        Refusal::Off { command: 0x4 },
        "P2SB (00:1f.1) is off: its command register reads 0x00000004, with Memory Space Enable \
         clear",
    );
    refused(
        &|m| *m.at(P2SB, BASE_LOW) = 0x4,
        Refusal::Range { low: 0x4, high: 0 },
        "P2SB's base register, 0x00000000 and 0x00000004, gives no memory range that hv can read",
    );
    refused(
        // Past the identity map's end.
        &|m| *m.at(P2SB, BASE_HIGH) = 0x1,
        Refusal::Range {
            low: 0xfd00_0004,
            high: 0x1,
        },
        "P2SB's base register, 0x00000001 and 0xfd000004, gives no memory range that hv can read",
    );
    refused(
        // As coreboot sets it on Skylake, for 256 ports from 1800h.
        &|m| m.acpiba = 0x00fc_1801,
        Refusal::SecondRange {
            acpiba: 0x00fc_1801,
        },
        "DMI gives the PM1 ports a second range: ACPIBA reads 0x00fc1801, with its enable bit set",
    );
    refused(
        // Nothing answers at DMI's port.
        &|m| m.acpiba = NOTHING,
        Refusal::SecondRange { acpiba: NOTHING },
        "DMI gives the PM1 ports a second range: ACPIBA reads 0xffffffff, with its enable bit set",
    );

    let no_page = find(&mut Model::new(0xa082, 0xfd00_0000), None, END);
    assert_eq!(no_page, Err(Refusal::NoPage));
    for known in CHIPSETS {
        let unknown = |device| {
            Err(Refusal::Unknown {
                vendor: INTEL,
                device,
            })
        };
        for device in [known.first, known.last] {
            assert!(Model::new(device, 0xfd00_0000).find().is_ok(), "{device:x}");
        }
        for device in [known.first - 1, known.last + 1] {
            let found = Model::new(device, 0xfd00_0000).find();
            assert_eq!(found, unknown(device));
        }
    }
}

/// An ECAM page that shows another function than the ports isn't P2SB's, so hv reads nothing there
/// but the IDs.
#[test]
fn refuses_a_page_that_isnt_p2sbs() {
    let mut model = Model::new(0xa082, 0xfd00_0000);
    let elsewhere = find(&mut model, Some(PAGE + 0x10_0000), END);
    let memory = |step: &&Step| matches!(step, Step::Memory(_));
    let read: Vec<_> = model.steps.iter().filter(memory).collect();
    assert_eq!(read, [&Step::Memory(PAGE + 0x10_0000)]);
    let refusal = Refusal::Unreadable {
        ports: 0xa0a0_8086,
        page: 0,
    };
    assert_eq!(elsewhere, Err(refusal));
}

/// The root keeps every port's registers but the fabric's, DMI's, and the two that broadcast: those
/// of the GPIO controllers among them, and of the ports that the AML of real machines with these
/// chipsets names (linuxhw/ACPI). Past the first 16 MiB, it keeps nothing.
#[test]
fn keeps_the_fabric_and_leaves_the_other_ports_to_the_root() {
    for (bridge, base, windows) in [(0xa082, 0xfd00_0000, 7), (0x7a04, 0xe000_0000, 11)] {
        let found = Model::new(bridge, base).find().unwrap();
        let kept: Vec<_> = (found.windows().iter())
            .map(|w| w.base..w.base + (0x1000 << w.order))
            .collect();
        assert_eq!(kept.len(), windows);
        assert!(kept.is_sorted_by_key(|w| w.start));
        let holds = |a: u64| kept.iter().any(|w| w.contains(&a));
        for port in 0..=0xff_u64 {
            let hvs = matches!(port, 0x7d..=0x7f | 0x88 | 0x8f | 0xba..=0xbd | 0xfe | 0xff);
            for offset in [0, 0x5000, 0xffff] {
                let at = base + (port << 16) + offset;
                assert_eq!(holds(at), hvs, "port {port:x}");
            }
        }
        let gpio = 0x69..=0x6e;
        let named = [0x50, 0x7b, 0x89, 0xa1, 0xad, 0xce, 0xef];
        assert!(gpio.chain(named).all(|port| !holds(base + (port << 16))));
        let past = base + NARROW;
        assert_eq!(holds(past), found.size == WIDE);
        assert_eq!(holds(base + WIDE - 1), found.size == WIDE);
        assert!(!holds(base - 1) && !holds(base + found.size));
    }
}
