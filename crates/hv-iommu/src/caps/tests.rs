// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::regs::Regs;
use crate::regs::sim::{QEMU_CAP, QEMU_ECAP, QEMU_HAW, QEMU_HAW_FIELD, QEMU_VER, Sim};

#[test]
fn decodes_qemu_registers() {
    let sim = Sim::default();
    let regs = Regs::new(&sim, QEMU_HAW);
    let caps = Caps::new(QEMU_HAW_FIELD, regs.ver(), regs.cap(), regs.ecap());
    let expected = Caps {
        haw: 48,
        nd: 6,
        rwbf: false,
        cm: false,
        plmr: false,
        phmr: false,
        sagaw: 0x6,
        mgaw: 48,
        fro: 0x220,
        page_2m: true,
        page_1g: true,
        psi: true,
        nfr: 1,
        mamv: 18,
        drd: true,
        dwd: true,
        major_version: 1,
        coherent: false,
        qi: true,
        device_tlb: false,
        pass_through: true,
        snoop_control: false,
    };
    assert_eq!(caps, expected);
    assert_eq!(caps.check(), Ok(()));
}

#[test]
fn accepts_units_that_always_drain() {
    let cap = QEMU_CAP & !(3 << 54);
    assert_eq!(
        Caps::new(QEMU_HAW_FIELD, 0x20, cap, QEMU_ECAP).check(),
        Ok(())
    );
}

#[test]
fn accepts_guest_addresses_of_30_bits() {
    let cap = QEMU_CAP & !(0x3f << 16) | 29 << 16;
    let caps = Caps::new(QEMU_HAW_FIELD, QEMU_VER, cap, QEMU_ECAP);
    assert_eq!(caps.mgaw, 30);
    assert_eq!(caps.check(), Ok(()));
}

#[test]
fn refuses_units_that_hv_cannot_use() {
    let cases = [
        (QEMU_CAP | 1 << 4, QEMU_ECAP, Unsupported::WriteBufferFlush),
        (QEMU_CAP | 1 << 7, QEMU_ECAP, Unsupported::CachingMode),
        (QEMU_CAP & !(1 << 54), QEMU_ECAP, Unsupported::NoDraining),
        (QEMU_CAP & !(1 << 55), QEMU_ECAP, Unsupported::NoDraining),
        (
            QEMU_CAP,
            QEMU_ECAP & !(1 << 1),
            Unsupported::NoQueuedInvalidation,
        ),
        (
            QEMU_CAP & !(1 << 10),
            QEMU_ECAP,
            Unsupported::NoFourLevelTables,
        ),
        (
            QEMU_CAP & !(0x3f << 16) | 28 << 16,
            QEMU_ECAP,
            Unsupported::NarrowGuestAddresses,
        ),
    ];
    for (cap, ecap, reason) in cases {
        let caps = Caps::new(QEMU_HAW_FIELD, QEMU_VER, cap, ecap);
        assert_eq!(caps.check(), Err(reason), "CAP {cap:#x}, ECAP {ecap:#x}");
    }
}
