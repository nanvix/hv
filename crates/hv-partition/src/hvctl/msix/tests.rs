// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Linux 6.18's accesses to hv-ctl's MSI-X table, in its order, from `msix_capability_init` to
//! `request_irq`.

use super::*;

/// The MSI-X table's size.
const N: u16 = 4;

/// `msix_setup_interrupts` reads each entry's Vector Control, then writes each vector's message
/// while its entry is still masked, reading the data back as a flush. `msix_mask_all` masks every
/// entry. `request_irq` unmasks each, with a flush read of the table's first doubleword.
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
        assert_eq!(m.read(0, 4), 0xfee0_0000);
    }
    // Entry 1's address, then its data and Vector Control, as quadwords.
    assert_eq!([m.read(16, 8), m.read(24, 8)], [0xfee0_1000, 0x21]);
}

/// Past the table, the rest of its page reads 0 and ignores writes, and so does the PBA, whose bits
/// are clear while no message is pending.
#[test]
fn ignores_writes_past_the_table() {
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
}
