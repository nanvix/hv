// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Linux 6.18's accesses to hv-ctl's MSI-X table, in its order: from `msix_capability_init` to
//! `request_irq`, then an affinity move. Then `raise`: the function's gates, the pending bits, and
//! what hv delivers.

use alloc::vec;
use alloc::vec::Vec;

use super::*;
use crate::hvctl::config::Config;
use message::Ipi;

/// The MSI-X table's size.
const N: u16 = 4;

/// `msix_setup_interrupts` reads each entry's Vector Control, then writes each vector's message
/// while its entry is still masked, reading the data back as a flush. `msix_mask_all` masks every
/// entry, and `request_irq` unmasks each, with no flush. An affinity move then rewrites entry 1
/// while it's unmasked: it masks the entry with no flush, writes the address and the data, restores
/// Vector Control, and reads the data back as a flush.
#[test]
fn takes_the_messages_as_linux_writes_them() {
    let mut m = Msix::new(N);
    for k in 0..N {
        assert_eq!(m.read(16 * k + 12, 4), 1);
    }
    for k in 0..N {
        let e = 16 * k;
        m.write(e, 4, 0xfee0_0000 | u64::from(k) << 12);
        m.write(e + 4, 4, 0);
        m.write(e + 8, 4, 0x20 + u64::from(k));
        assert_eq!(m.read(e + 8, 4), 0x20 + u64::from(k));
    }
    for k in 0..N {
        m.write(16 * k + 12, 4, 1);
    }
    for k in 0..N {
        m.write(16 * k + 12, 4, 0);
    }
    // Entry 1's address, then its data and Vector Control, as quadwords.
    assert_eq!([m.read(16, 8), m.read(24, 8)], [0xfee0_1000, 0x21]);
    m.write(28, 4, 1);
    m.write(16, 4, 0xfee0_3000);
    m.write(20, 4, 0);
    m.write(24, 4, 0x41);
    m.write(28, 4, 0);
    assert_eq!(m.read(24, 4), 0x41);
    assert_eq!([m.read(16, 8), m.read(24, 8)], [0xfee0_3000, 0x41]);
}

/// Past the table, the rest of its page reads 0 and ignores writes, and so does the PBA, whose bits
/// are clear while no message is pending. So do Vector Control's reserved bits, 31:1.
#[test]
fn ignores_writes_past_the_table_and_to_reserved_bits() {
    let mut m = Msix::new(N);
    m.write(16 * N, 4, 0xffff_ffff);
    m.write(0xff8, 8, u64::MAX);
    m.write(0x1000, 8, u64::MAX);
    assert_eq!(
        [m.read(16 * N, 4), m.read(0xff8, 8), m.read(0x1000, 8)],
        [0, 0, 0]
    );
    assert_eq!(m.read(0x1ff8, 8), 0);
    // A quadword write takes an entry's data and its Vector Control together.
    m.write(8, 8, 0x1_0000_0030);
    assert_eq!([m.read(8, 4), m.read(12, 4)], [0x30, 1]);
    m.write(12, 4, 0xffff_fffe);
    assert_eq!(m.read(12, 4), 0);
    m.write(8, 8, u64::MAX);
    assert_eq!(m.read(8, 8), 0x1_ffff_ffff);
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

/// The function's gates open once MSI-X Enable and Bus Master Enable are set and the Function Mask
/// is clear, and close again with any of them, here Bus Master Enable.
#[test]
fn opens_the_functions_gates_as_linux_enables_it() {
    let mut c = Config::new(0x7ffe_c000, 3);
    let mut open = vec![c.open()];
    for (offset, value) in [(0x04, 0x6), (0x42, 0xc000), (0x42, 0x8000), (0x04, 0x2)] {
        c.write(offset, 2, value);
        open.push(c.open());
    }
    assert_eq!(open, [false, false, false, true, false]);
}

/// A raise while a gate is closed, the function's or the entry's own mask, sets the entry's
/// pending bit. A raise while every gate is open delivers the entry's message, read then, and
/// clears its bit.
#[test]
fn delivers_a_raise_only_while_nothing_masks_it() {
    let cpus = RootCpus::new(&CPUS).unwrap();
    let (mut m, mut log) = (Msix::new(3), Log::default());
    m.write(16, 4, 0xfee0_2000);
    m.write(24, 4, 0x21);
    m.raise(1, false, &cpus, &mut log);
    m.raise(1, true, &cpus, &mut log);
    assert_eq!((log.0.len(), m.read(0x1000, 4)), (0, 0b10));
    m.write(28, 4, 0);
    m.raise(1, true, &cpus, &mut log);
    let sent = Ipi {
        destination: 2,
        vector: 0x21,
    };
    assert_eq!((&log.0[..], m.read(0x1000, 4)), (&[Some(sent)][..], 0));
}

/// Entry k's pending bit is bit k % 32 of the PBA's doubleword k / 32.
#[test]
fn keeps_each_pending_bit_in_its_place() {
    let cpus = RootCpus::new(&CPUS).unwrap();
    let (mut m, mut log) = (Msix::new(255), Log::default());
    for k in [0, 31, 32, 254] {
        m.raise(k, false, &cpus, &mut log);
    }
    assert_eq!(
        [m.read(0x1000, 8), m.read(0x1018, 8)],
        [0x1_8000_0001, 0x4000_0000 << 32]
    );
}

/// hv ignores an entry past N, and drops a message that the rule refuses: it's delivered as
/// `None`, which hv's stats count, and leaves no bit pending.
#[test]
fn ignores_entries_past_n_and_drops_refused_messages() {
    let cpus = RootCpus::new(&CPUS).unwrap();
    let (mut m, mut log) = (Msix::new(3), Log::default());
    m.raise(3, false, &cpus, &mut log);
    m.raise(255, true, &cpus, &mut log);
    assert_eq!((log.0.len(), m.read(0x1000, 8)), (0, 0));
    // Entry 0, unmasked, with reset's address and data.
    m.write(12, 4, 0);
    m.raise(0, true, &cpus, &mut log);
    assert_eq!((&log.0[..], m.read(0x1000, 4)), (&[None][..], 0));
}
