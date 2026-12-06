// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

/// The IVHD's base of the IOMMU in these tests, 512-KByte-aligned above 4 GiB.
const IVHD_BASE: u64 = 0x1_fe80_0000;

/// A block with the IOMMU's capability header, EFRSup if `efr_sup`, and the base `base`, with
/// Enable if `enable`.
fn block(efr_sup: bool, base: u64, enable: bool) -> Block {
    Block {
        header: CAP_TYPE | CAP_ID | if efr_sup { EFR_SUP } else { 0 },
        base_low: (base as u32 & BASE_LOW) | if enable { ENABLE } else { 0 },
        base_high: (base >> 32) as u32,
    }
}

#[test]
fn reads_the_block_only_at_a_doubleword_that_the_ports_reach() {
    for offset in [FIRST_OFFSET, 0x64, LAST_OFFSET] {
        assert_eq!(check_offset(2, offset), Ok(()));
    }
    // In the header, unaligned, or with Base Address High at 100h or past it.
    for offset in [0, 0x3c, 0x42, LAST_OFFSET + 4, 0xfffc] {
        assert_eq!(
            check_offset(2, offset),
            Err(Refusal::Offset {
                device_id: 2,
                offset
            })
        );
    }
}

#[test]
fn reads_efrsup_and_the_lock_and_refuses_another_locked_base() {
    assert_eq!(
        check(2, block(true, 0, false), IVHD_BASE),
        Ok(Found {
            efr_sup: true,
            locked: false,
        })
    );
    assert_eq!(
        check(2, block(false, IVHD_BASE, true), IVHD_BASE),
        Ok(Found {
            efr_sup: false,
            locked: true,
        })
    );
    assert_eq!(
        check(2, block(true, 0xfd00_0000, true), IVHD_BASE),
        Err(Refusal::Locked {
            device_id: 2,
            base: 0xfd00_0000,
        })
    );
    // Another capability at the IVHD's offset: CapID 05h, MSI's.
    let msi = Block {
        header: 0x05,
        ..block(true, 0, false)
    };
    assert_eq!(
        check(2, msi, IVHD_BASE),
        Err(Refusal::Capability {
            device_id: 2,
            header: 0x05,
        })
    );
}

#[test]
fn finds_the_ecam_page_of_a_covered_bus_on_the_identity_map() {
    let allocations = [
        McfgAllocation {
            base_address: 0xd000_0000,
            segment: 1,
            start_bus: 0,
            end_bus: 0xff,
        },
        McfgAllocation {
            base_address: 0xe000_0000,
            segment: 0,
            start_bus: 0,
            end_bus: 0x3f,
        },
    ];
    // DeviceID 0x0002 is bus 0, device 0, function 2.
    assert_eq!(ecam_page(&allocations, 2, 1 << 32), Ok(0xe000_2000));
    assert_eq!(
        ecam_page(&allocations, 0x4000, 1 << 32),
        Err(Refusal::Bus { device_id: 0x4000 })
    );
    assert_eq!(
        ecam_page(&allocations, 2, 0xe000_2800),
        Err(Refusal::Page {
            device_id: 2,
            page: 0xe000_2000,
        })
    );
}

#[test]
fn refuses_an_ecam_page_that_shows_another_function() {
    let ports = block(true, IVHD_BASE, true);
    assert_eq!(
        same(2, IVHD_BASE, 0x1481_1022, ports, 0x1481_1022, ports),
        Ok(())
    );
    // The reserved bits may read anything: Base Address Low's 13:1 and the header's 31:29.
    let noisy = Block {
        header: ports.header | (1 << 30),
        base_low: ports.base_low | 0x2,
        ..ports
    };
    assert_eq!(
        same(2, IVHD_BASE, 0x1481_1022, ports, 0x1481_1022, noisy),
        Ok(())
    );
    let other = block(true, 0xfd00_0000, true);
    for (id, ecam) in [(0x1481_1022, other), (0xffff_ffff, ports)] {
        assert_eq!(
            same(2, IVHD_BASE, 0x1481_1022, ports, id, ecam),
            Err(Refusal::Ecam { device_id: 2 })
        );
    }
    // Before the block holds the IVHD's base, two IOMMUs of the same kind may read alike, so a
    // match proves nothing.
    let unlocked = block(true, 0, false);
    assert_eq!(
        same(2, IVHD_BASE, 0x1481_1022, unlocked, 0x1481_1022, unlocked),
        Err(Refusal::Ecam { device_id: 2 })
    );
    // An unlocked platform's block may hold the IVHD's base with Enable clear, as QEMU's does.
    let qemu = block(true, IVHD_BASE, false);
    assert_eq!(
        same(2, IVHD_BASE, 0x1481_1022, qemu, 0x1481_1022, qemu),
        Ok(())
    );
}

#[test]
fn enables_the_ivhds_base_high_half_first_and_checks_it() {
    let (high, low) = enabling(IVHD_BASE);
    assert_eq!((high, low), (1, 0xfe80_0001));
    let read_back = Block {
        header: CAP_TYPE | CAP_ID,
        base_low: low,
        base_high: high,
    };
    for unlocked in [false, true] {
        assert_eq!(check_enabled(2, read_back, IVHD_BASE, unlocked), Ok(true));
    }
    // Enable didn't stick: only an unlocked platform takes the block, which stays unlocked.
    let open = Block {
        base_low: low & !ENABLE,
        ..read_back
    };
    assert_eq!(
        check_enabled(2, open, IVHD_BASE, false),
        Err(Refusal::Enable {
            device_id: 2,
            base_low: 0xfe80_0000,
            base_high: 1,
        })
    );
    assert_eq!(check_enabled(2, open, IVHD_BASE, true), Ok(false));
    // Another base is refused on both platforms, with Enable set or not.
    for (block, unlocked) in [
        (
            Block {
                base_high: 0,
                ..read_back
            },
            false,
        ),
        (
            Block {
                base_high: 0,
                ..open
            },
            true,
        ),
    ] {
        assert_eq!(
            check_enabled(2, block, IVHD_BASE, unlocked),
            Err(Refusal::Enable {
                device_id: 2,
                base_low: block.base_low,
                base_high: 0,
            })
        );
    }
}

#[test]
fn says_why_it_refuses() {
    let lines = [
        (
            Refusal::Offset {
                device_id: 2,
                offset: 0xf8,
            },
            "the IOMMU at DeviceID 0x0002 has its capability block at 0xf8, not a doubleword from \
             40h to F4h",
        ),
        (
            Refusal::Capability {
                device_id: 2,
                header: 5,
            },
            "the IOMMU at DeviceID 0x0002 has no IOMMU capability block at its IVHD's offset \
             (header 0x00000005)",
        ),
        (
            Refusal::Locked {
                device_id: 2,
                base: 0xfd00_0000,
            },
            "firmware locked the IOMMU at DeviceID 0x0002 with its registers at 0xfd000000, not \
             at its IVHD's base",
        ),
        (
            Refusal::Bus { device_id: 0x4000 },
            "no MCFG entry covers the bus of the IOMMU at DeviceID 0x4000",
        ),
        (
            Refusal::Page {
                device_id: 2,
                page: 0xe000_2000,
            },
            "the ECAM page of the IOMMU at DeviceID 0x0002, at 0xe0002000, isn't aligned or lies \
             past the entry identity map",
        ),
        (
            Refusal::Ecam { device_id: 2 },
            "the ECAM page of the IOMMU at DeviceID 0x0002 doesn't show the function that the \
             configuration ports reach",
        ),
        (
            Refusal::Enable {
                device_id: 2,
                base_low: 0xfe80_0000,
                base_high: 1,
            },
            "the IOMMU at DeviceID 0x0002 reads back 0x00000001:0xfe800000 after hv wrote its \
             base with Enable",
        ),
    ];
    for (refusal, line) in lines {
        assert_eq!(refusal.to_string(), line);
    }
}
