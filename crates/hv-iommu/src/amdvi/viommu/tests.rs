// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_mm::table::iommu::register_bytes;

use super::*;
use crate::amdvi::sim::Sim;

/// The header of a vendor-specific block of the IOMMU's: CapID 09h, CapLen 18h, CapType 01h.
const IOMMU_VSC: u32 = 0x0118_0009;

/// Capabilities like those of QEMU's AMD IOMMU: an IOMMU capability block (CapID 0Fh), MSI, and
/// HyperTransport, linked here in offset order, which isn't QEMU's list order.
const QEMU: [(u16, u32); 3] = [(0x40, 0x0003_000f), (0x58, 0x05), (0x64, 0x08)];

/// A function whose Status has a list of `caps`, each an offset and a header, whose pointer to the
/// next one this sets.
fn function(caps: &[(u16, u32)]) -> Sim {
    let sim = Sim::default();
    let first = caps.first().map_or(0, |&(at, _)| u32::from(at));
    let mut config = sim.config.borrow_mut();
    config.insert(COMMAND_STATUS, CAP_LIST | 0x6);
    config.insert(CAP_POINTER, first);
    for (i, &(at, header)) in caps.iter().enumerate() {
        let next = caps.get(i + 1).map_or(0, |&(next, _)| u32::from(next));
        config.insert(at, header | next << 8);
    }
    drop(config);
    sim
}

/// Capabilities like QEMU's, then the IOMMU's vendor-specific blocks at `blocks`.
fn with_blocks(blocks: &[u16]) -> Sim {
    let mut caps = QEMU.to_vec();
    caps.extend(blocks.iter().map(|&at| (at, IOMMU_VSC)));
    function(&caps)
}

/// Writes the base registers of the block at `at`: the Virtual Function MMIO region's halves, then
/// the Virtual Function Control MMIO region's.
fn bases(sim: &Sim, at: u16, vf: [u32; 2], cntl: [u32; 2]) {
    let mut config = sim.config.borrow_mut();
    config.insert(at + VF_LOW, vf[0]);
    config.insert(at + VF_HIGH, vf[1]);
    config.insert(at + CNTL_LOW, cntl[0]);
    config.insert(at + CNTL_HIGH, cntl[1]);
}

/// A block whose regions firmware enabled, the Virtual Function MMIO region above 4 GiB.
const BOTH: Block = Block {
    offset: 0x70,
    vf: 0x1_3000_0000,
    vf_enabled: true,
    cntl: 0xfd40_0000,
    cntl_enabled: true,
};

#[test]
fn decodes_the_iommus_blocks_beside_other_capabilities() {
    let sim = with_blocks(&[0x70, 0x90]);
    // The low halves' reserved bits may read anything.
    bases(&sim, 0x70, [0x3000_0ff1, 1], [0xfd40_1231, 0]);
    bases(&sim, 0x90, [0x4000_0000, 2], [0xfe00_0001, 0]);
    let second = Block {
        offset: 0x90,
        vf: 0x2_4000_0000,
        vf_enabled: false,
        cntl: 0xfe00_0000,
        cntl_enabled: true,
    };
    assert_eq!(find(&sim, 0x10), Ok(vec![BOTH, second]));
}

#[test]
fn finds_no_block_on_qemus_function_or_without_a_list() {
    assert_eq!(find(&function(&QEMU), 0x10), Ok(vec![]));
    // Another vendor-specific block, of CapType 02h.
    let sim = function(&[QEMU[0], (0x70, 0x0218_0009)]);
    bases(&sim, 0x70, [0x3000_0001, 1], [0, 0]);
    assert_eq!(find(&sim, 0x10), Ok(vec![]));
    // Without Status's Capabilities List, the pointer means nothing.
    let sim = with_blocks(&[0x70]);
    sim.config.borrow_mut().insert(COMMAND_STATUS, 0x6);
    assert_eq!(find(&sim, 0x10), Ok(vec![]));
}

#[test]
fn masks_a_pointers_reserved_bits() {
    let sim = function(&[QEMU[0], (0x70, IOMMU_VSC)]);
    sim.config.borrow_mut().insert(0x40, QEMU[0].1 | 0x73 << 8);
    bases(&sim, 0x70, [0x3000_0001, 1], [0xfd40_0001, 0]);
    assert_eq!(find(&sim, 0x10), Ok(vec![BOTH]));
}

#[test]
fn refuses_a_list_that_loops_or_points_into_the_header() {
    for next in [0x40, 0x30] {
        let sim = function(&QEMU);
        sim.config.borrow_mut().insert(0x64, QEMU[2].1 | next << 8);
        assert_eq!(find(&sim, 0x10), Err(Refusal::List { device_id: 0x10 }));
    }
}

#[test]
fn refuses_a_block_whose_registers_the_ports_dont_reach() {
    let sim = with_blocks(&[0xec]);
    assert_eq!(
        find(&sim, 0x10),
        Err(Refusal::Block {
            device_id: 0x10,
            offset: 0xec,
        })
    );
}

#[test]
fn keeps_each_enabled_region_whole() {
    let kept = units(0x10, &[BOTH]).unwrap();
    assert_eq!(
        kept,
        [
            Unit {
                base: 0x1_3000_0000,
                size: VF_UNIT,
            },
            Unit {
                base: 0x1_3800_0000,
                size: VF_UNIT,
            },
            Unit {
                base: 0xfd40_0000,
                size: CNTL_UNIT,
            },
        ]
    );
    let bytes: Vec<u64> = kept.iter().map(|unit| register_bytes(unit.size)).collect();
    assert_eq!(bytes, [0x800_0000, 0x800_0000, 0x40_0000]);
    // A disabled region doesn't decode, whatever its base: hv keeps nothing for it.
    let control = Block {
        vf: 0,
        vf_enabled: false,
        ..BOTH
    };
    let off = Block {
        cntl_enabled: false,
        ..control
    };
    assert_eq!(units(0x10, &[off, control]), Ok(vec![kept[2]]));
}

#[test]
fn refuses_an_enabled_region_at_base_0() {
    let cases = [
        (Block { vf: 0, ..BOTH }, false),
        (Block { cntl: 0, ..BOTH }, true),
    ];
    for (block, control) in cases {
        assert_eq!(
            units(0x10, &[BOTH, block]),
            Err(Refusal::Base {
                device_id: 0x10,
                control,
            })
        );
    }
}

#[test]
fn says_why_it_refuses() {
    let lines = [
        (
            Refusal::List { device_id: 0x10 },
            "the capability list of the IOMMU at DeviceID 0x0010 points into the configuration \
             header or doesn't end within 48 capabilities",
        ),
        (
            Refusal::Block {
                device_id: 0x10,
                offset: 0xec,
            },
            "the IOMMU at DeviceID 0x0010 has a vIOMMU block at 0xec, where the configuration \
             ports don't reach its base registers",
        ),
        (
            Refusal::Base {
                device_id: 0x10,
                control: true,
            },
            "firmware enabled the vIOMMU's Virtual Function Control MMIO region of the IOMMU at \
             DeviceID 0x0010 at base 0",
        ),
    ];
    for (refusal, line) in lines {
        assert_eq!(refusal.to_string(), line);
    }
}
