// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The device on Linux 6.18's reads and writes through its ECAM range and its register window.

use alloc::vec::Vec;

use super::*;
use crate::hvctl::message::{Delivery, Ipi};
use crate::root::cpus::RootCpus;

/// The ECAM range, 1-MiB-aligned, and the register window, 8-KiB-aligned.
const ECAM: u64 = 0xe010_0000;
const WINDOW: u64 = 0x7ffe_c000;

/// Accesses that the ranges don't take: 8 bytes or misaligned in the ECAM range, and 1 or 2 bytes
/// or misaligned in the window.
const REFUSED: [(u64, u8); 8] = [
    (ECAM, 8),
    (ECAM, 3),
    (ECAM + 1, 2),
    (ECAM + 2, 4),
    (WINDOW, 1),
    (WINDOW, 2),
    (WINDOW + 2, 4),
    (WINDOW + 4, 8),
];

/// Linux scans bus 0 of the segment: function 0 has hv-ctl's IDs and class, with Command clear,
/// and every other function reads all ones, at each width.
#[test]
fn has_function_0_alone() {
    let d = Device::new(ECAM, WINDOW, 3);
    let read = |addr, size| d.read(addr, size).unwrap();
    assert_eq!(
        [read(ECAM, 4), read(ECAM + 8, 4), read(ECAM + 4, 2)],
        [0x6876_1414, 0x0880_0001, 0]
    );
    for function in [ECAM + 0x1000, ECAM + 0x8000, ECAM + 0xf_f000] {
        assert_eq!(
            [
                read(function, 4),
                read(function + 4, 2),
                read(function + 0xd, 1)
            ],
            [0xffff_ffff, 0xffff, 0xff]
        );
    }
}

/// At reset, BAR0 holds the window, but Memory Space Enable is clear, so the window reads all
/// ones, as an address that nothing decodes.
#[test]
fn decodes_no_window_at_reset() {
    let d = Device::new(ECAM, WINDOW, 3);
    let read = |addr, size| d.read(addr, size).unwrap();
    assert_eq!(
        [read(ECAM + 0x10, 4), read(ECAM + 0x14, 4)],
        [WINDOW | 4, 0]
    );
    assert_eq!(
        [read(WINDOW + 12, 4), read(WINDOW + 0x1000, 8)],
        [0xffff_ffff, u64::MAX]
    );
}

/// The device takes exactly its ECAM range and its register window.
#[test]
fn contains_its_two_ranges() {
    let d = Device::new(ECAM, WINDOW, 3);
    for addr in [ECAM, ECAM + 0xf_ffff, WINDOW, WINDOW + 0x1fff] {
        assert!(d.contains(addr), "{addr:#x}");
    }
    for addr in [
        ECAM - 1,
        ECAM + 0x10_0000,
        WINDOW - 1,
        WINDOW + 0x2000,
        0,
        u64::MAX,
    ] {
        assert!(!d.contains(addr), "{addr:#x}");
    }
}

/// hv refuses a read that the range doesn't take.
#[test]
fn refuses_what_the_ranges_dont_take() {
    let d = Device::new(ECAM, WINDOW, 3);
    for (addr, size) in REFUSED {
        assert_eq!(d.read(addr, size), Err(Refused), "{addr:#x}, {size}");
    }
}

/// Once Memory Space Enable is set, the window reads BAR0's registers, at both widths. With either
/// half of BAR0 holding another address, it reads all ones again.
#[test]
fn decodes_the_window_where_bar0_puts_it() {
    let mut d = Device::new(ECAM, WINDOW, 3);
    // pci_enable_device_mem.
    d.config.write(0x04, 2, 0x2);
    assert_eq!(d.read(WINDOW + 12, 4), Ok(1));
    assert_eq!(d.read(WINDOW + 8, 8), Ok(1 << 32));
    assert_eq!(d.read(WINDOW + 0x1000, 8), Ok(0));
    d.config.write(0x10, 4, 0x8000_0000);
    assert_eq!(d.read(WINDOW + 12, 4), Ok(0xffff_ffff));
    d.config.write(0x10, 4, WINDOW as u32);
    d.config.write(0x14, 4, 1);
    assert_eq!(d.read(WINDOW + 8, 8), Ok(u64::MAX));
    d.config.write(0x14, 4, 0);
    assert_eq!(d.read(WINDOW + 12, 4), Ok(1));
}

/// The root's vCPUs, with x2APIC IDs 0, 2, and 6.
const CPUS: [Option<u32>; 3] = [Some(0), Some(2), Some(6)];

/// hv's deliveries, in order.
#[derive(Default)]
struct Log(Vec<Option<Ipi>>);

impl Delivery for Log {
    fn deliver(&mut self, ipi: Option<Ipi>) {
        self.0.push(ipi);
    }
}

/// The device, with three entries, as the root's accesses reach it.
struct Machine {
    device: Device,
    cpus: RootCpus<'static>,
    log: Log,
}

impl Machine {
    fn new() -> Machine {
        Machine {
            device: Device::new(ECAM, WINDOW, 3),
            cpus: RootCpus::new(&CPUS).unwrap(),
            log: Log::default(),
        }
    }

    fn read(&self, addr: u64, size: u8) -> u64 {
        self.device.read(addr, size).unwrap()
    }

    fn write(&mut self, addr: u64, size: u8, value: u64) {
        let written = self
            .device
            .write(addr, size, value, &self.cpus, &mut self.log);
        assert_eq!(written, Ok(()));
    }

    /// The PBA's first doubleword.
    fn pending(&self) -> u64 {
        self.read(WINDOW + 0x1000, 4)
    }
}

/// Every function but 0 ignores writes, as one that doesn't exist does.
#[test]
fn ignores_writes_to_other_functions() {
    let mut m = Machine::new();
    for function in [ECAM + 0x1000, ECAM + 0x8000, ECAM + 0xf_f000] {
        m.write(function + 4, 2, 0x6);
        assert_eq!(m.read(function + 4, 2), 0xffff);
    }
    assert_eq!(m.read(ECAM + 4, 2), 0);
}

/// `pci_std_update_resource` moves BAR0: Memory Space Enable cleared, BAR0's low doubleword
/// written and read back, then the high one. The window then reads all ones and ignores writes, and
/// decodes again once BAR0 is back.
#[test]
fn moves_the_window_with_bar0() {
    let mut m = Machine::new();
    // pci_enable_device_mem sets Memory Space Enable, and entry 0 reads masked.
    m.write(ECAM + 4, 2, 0x2);
    assert_eq!(m.read(WINDOW + 12, 4), 1);
    // Linux writes BAR0's type bits with its address.
    m.write(ECAM + 4, 2, 0);
    m.write(ECAM + 0x10, 4, 0x8000_0004);
    assert_eq!(m.read(ECAM + 0x10, 4), 0x8000_0004);
    m.write(ECAM + 0x14, 4, 0);
    assert_eq!(m.read(ECAM + 0x14, 4), 0);
    m.write(ECAM + 4, 2, 0x2);
    m.write(WINDOW + 12, 4, 0);
    assert_eq!(m.read(WINDOW + 8, 8), u64::MAX);
    // Back at the window, which kept entry 0 masked.
    m.write(ECAM + 4, 2, 0);
    m.write(ECAM + 0x10, 4, WINDOW | 4);
    assert_eq!(m.read(ECAM + 0x10, 4), WINDOW | 4);
    m.write(ECAM + 0x14, 4, 0);
    assert_eq!(m.read(ECAM + 0x14, 4), 0);
    m.write(ECAM + 4, 2, 0x2);
    assert_eq!(m.read(WINDOW + 8, 8), 1 << 32);
}

/// hv refuses a write that the range doesn't take, and the refusal changes nothing.
#[test]
fn refuses_writes_that_the_ranges_dont_take() {
    let mut m = Machine::new();
    m.write(ECAM + 4, 2, 0x2);
    for (addr, size) in REFUSED {
        let written = m.device.write(addr, size, u64::MAX, &m.cpus, &mut m.log);
        assert_eq!(written, Err(Refused), "{addr:#x}, {size}");
    }
    assert!(m.log.0.is_empty());
    assert_eq!([m.read(ECAM, 4), m.read(ECAM + 4, 2)], [0x6876_1414, 0x2]);
    assert_eq!(m.read(WINDOW + 8, 8), 1 << 32);
}

/// A configuration write that opens the function's last gate sends what waits: here entry 1,
/// raised before `pci_set_master` set Bus Master Enable.
#[test]
fn sends_what_waits_when_a_configuration_write_opens_the_last_gate() {
    let mut m = Machine::new();
    m.write(ECAM + 4, 2, 0x2);
    m.write(ECAM + 0x42, 2, 0x8000);
    m.write(WINDOW + 16, 4, 0xfee0_2000);
    m.write(WINDOW + 24, 4, 0x21);
    m.write(WINDOW + 28, 4, 0);
    m.device.raise(1, &m.cpus, &mut m.log);
    assert_eq!((m.log.0.len(), m.pending()), (0, 0b10));
    m.write(ECAM + 4, 2, 0x6);
    let sent = Ipi {
        destination: 2,
        vector: 0x21,
    };
    assert_eq!((&m.log.0[..], m.pending()), (&[Some(sent)][..], 0));
    // pcibios_set_master's write of the latency timer, which is read-only, opens nothing more.
    m.write(ECAM + 0xd, 1, 0x40);
    assert_eq!(m.read(ECAM + 0xd, 1), 0);
    assert_eq!((&m.log.0[..], m.pending()), (&[Some(sent)][..], 0));
}

/// A write to the table that unmasks a pending entry, with the function's gates open, sends it
/// once, through the window, and clears its bit.
#[test]
fn sends_what_waits_when_a_table_write_unmasks_it() {
    let mut m = Machine::new();
    m.write(ECAM + 4, 2, 0x6);
    m.write(ECAM + 0x42, 2, 0x8000);
    m.write(WINDOW, 4, 0xfee0_6000);
    m.write(WINDOW + 8, 4, 0x30);
    m.device.raise(0, &m.cpus, &mut m.log);
    assert_eq!((m.log.0.len(), m.pending()), (0, 0b1));
    m.write(WINDOW + 12, 4, 0);
    let sent = Ipi {
        destination: 6,
        vector: 0x30,
    };
    assert_eq!((&m.log.0[..], m.pending()), (&[Some(sent)][..], 0));
    m.write(WINDOW + 12, 4, 0);
    assert_eq!((&m.log.0[..], m.pending()), (&[Some(sent)][..], 0));
}
