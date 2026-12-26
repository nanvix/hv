// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use alloc::format;

use super::smi::{BIOS_RLS, EOS, GBL_SMI_EN, SmiEn, is_locked, port};
use super::table::{INTEL, LOCKS, Q35, has_smi_switch, known};
use super::units::Unit;
use super::writers::WRITERS;
use super::{
    Name, Refusal, Refused, check_closed, check_known, check_smrr, check_writers, closed,
    config_address, first_open, may_have, smrr_covers, smrr_range, tseg,
};

/// TSEG at 0x7b00_0000, 8 MiB below BGSM: what firmware's SMRR must cover.
const TSEG: (u64, u64) = (0x7b00_0000, 0x7b80_0000);

/// An SMRR that covers [`TSEG`] exactly: write-back, valid, and 8 MiB.
const SMRR: (u64, u64) = (0x7b00_0006, 0xff80_0800);

/// What a platform whose firmware closed every lock reads, in [`LOCKS`]'s order: MSR_BIOS_DONE
/// with IA_UNTRUSTED on every thread, SMRR valid over 8 MiB, then each lock bit set.
const LOCKED: [Option<u64>; 12] = [
    Some(0x3),
    Some(0xff80_0800),
    Some(0x01c1),
    Some(0x4),
    Some(0x0040_0001),
    Some(0x31),
    Some(0x0000_0001),
    Some(0x8000_0001),
    Some(0x7c00_0001),
    Some(0x7b80_0001),
    Some(0x7b00_0001),
    Some(0x7c00_0001),
];

/// [`LOCKED`], with the value at `index` replaced by `value`.
fn locked_but(index: usize, value: Option<u64>) -> [Option<u64>; 12] {
    let mut values = LOCKED;
    values[index] = value;
    values
}

/// The index of `name`'s lock in [`LOCKS`].
fn index(name: Name) -> usize {
    LOCKS.iter().position(|lock| lock.name == name).unwrap()
}

#[test]
fn addresses_a_functions_doublewords() {
    assert_eq!(config_address(0, 0), 0x8000_0000);
    assert_eq!(config_address(0, 0xbc), 0x8000_00bc);
    assert_eq!(config_address(0, 0x8a), 0x8000_0088);
    assert_eq!(config_address(0x28, 0xf4), 0x8000_28f4);
}

#[test]
fn closes_a_lock_only_with_all_its_bits() {
    let (bios_done, tolud) = (&LOCKS[index(Name::BiosDone)], &LOCKS[index(Name::Tolud)]);
    assert!(closed(bios_done, Some(0x3)));
    // IA_UNTRUSTED on this thread, but not on every thread of the package.
    assert!(!closed(bios_done, Some(0x1)));
    assert!(closed(tolud, Some(0x7c00_0001)));
    assert!(!closed(tolud, Some(0x7c00_0000)));
}

#[test]
fn closes_a_lock_with_any_bits_only_with_one_of_them() {
    // SMRR's mask must be valid and cover some range.
    let smrr = &LOCKS[index(Name::SmrrPhysMask)];
    assert!(closed(smrr, Some(0xff80_0800)));
    assert!(!closed(smrr, Some(0xff80_0000)));
    assert!(!closed(smrr, Some(0x0000_0800)));
}

#[test]
fn a_register_that_reads_0_or_not_at_all_leaves_its_lock_open() {
    for lock in &LOCKS {
        assert!(!closed(lock, Some(0)), "{:?}", lock.name);
        assert!(!closed(lock, None), "{:?}", lock.name);
    }
}

#[test]
fn finds_the_first_open_lock() {
    assert_eq!(first_open(&LOCKS, &LOCKED), None);
    assert_eq!(first_open(&LOCKS, &[Some(0); 12]), Some(0));
    for (name, value) in [
        // MSR_BIOS_DONE on a processor that doesn't have it.
        (Name::BiosDone, None),
        (Name::BiosDone, Some(0x1)),
        (Name::SmrrPhysMask, Some(0xff80_0000)),
        // PAVP off, which the datasheets say needs no lock, but hv requires it all the same.
        (Name::Pavpc, Some(0x0)),
        (Name::Pam0, Some(0x30)),
        (Name::Tolud, Some(0x7c00_0000)),
    ] {
        let at = index(name);
        assert_eq!(
            first_open(&LOCKS, &locked_but(at, value)),
            Some(at),
            "{name:?}"
        );
    }
    assert_eq!(first_open(&[], &[]), None);
}

#[test]
fn knows_the_host_bridges_of_the_datasheets_families() {
    for device in [0x9a14, 0x4610, 0x4660, 0x4641, 0xa700, 0xa740] {
        assert!(known(INTEL, device), "{device:#x}");
    }
    // QEMU's q35; a 12th generation U line, whose volume 2 hv's table doesn't follow; and a listed
    // device ID of another vendor.
    assert!(!known(INTEL, 0x29c0));
    assert!(!known(INTEL, 0x4601));
    assert!(!known(0x1022, 0x4610));
}

#[test]
fn decodes_smrrs_range_only_from_a_valid_contiguous_mask_and_an_aligned_base() {
    assert_eq!(smrr_range(SMRR.0, SMRR.1), Some((0x7b00_0000, 0x80_0000)));
    // The valid bit clear; a mask with a hole; a base that isn't aligned to the size.
    assert_eq!(smrr_range(SMRR.0, 0xff80_0000), None);
    assert_eq!(smrr_range(SMRR.0, 0xff7f_f800), None);
    assert_eq!(smrr_range(0x7b10_0006, SMRR.1), None);
    // A mask of 0 selects all of the 4 GiB below 4 GiB.
    assert_eq!(smrr_range(0, 0x800), Some((0, 0x1_0000_0000)));
}

#[test]
fn smrr_must_cover_all_of_tseg() {
    assert!(smrr_covers(SMRR.0, SMRR.1, TSEG.0, TSEG.1));
    // A 16 MiB SMRR from TSEG's base covers it too.
    assert!(smrr_covers(0x7b00_0006, 0xff00_0800, TSEG.0, TSEG.1));
    // A valid 4 KiB SMRR, one elsewhere, an SMRR that isn't valid, and an empty TSEG don't.
    assert!(!smrr_covers(SMRR.0, 0xffff_f800, TSEG.0, TSEG.1));
    assert!(!smrr_covers(0x7c00_0006, SMRR.1, TSEG.0, TSEG.1));
    assert!(!smrr_covers(SMRR.0, 0xff80_0000, TSEG.0, TSEG.1));
    assert!(!smrr_covers(SMRR.0, SMRR.1, TSEG.1, TSEG.1));
}

#[test]
fn refuses_with_the_unknown_host_bridge_or_the_first_open_lock() {
    assert_eq!(check_known(INTEL, 0x4610), Ok(()));
    let unknown = Refusal::Unknown {
        vendor: INTEL,
        device: 0x29c0,
    };
    assert_eq!(check_known(INTEL, 0x29c0), Err(unknown));
    assert_eq!(check_closed(INTEL, 0x4610, &LOCKED), Ok(()));
    let at = index(Name::Pavpc);
    let open = Refusal::Open {
        vendor: INTEL,
        device: 0x4610,
        lock: LOCKS[at],
        value: Some(0),
    };
    assert_eq!(
        check_closed(INTEL, 0x4610, &locked_but(at, Some(0))),
        Err(open)
    );
}

#[test]
fn refuses_an_smrr_that_doesnt_cover_tseg() {
    // TSEGMB's and BGSM's doublewords, with their lock bits set.
    let (tsegmb, bgsm) = (0x7b00_0001, 0x7b80_0001);
    assert_eq!(tseg(tsegmb, bgsm), TSEG);
    assert_eq!(
        check_smrr(Some(SMRR.0), Some(SMRR.1), tsegmb, bgsm),
        Ok(SMRR)
    );
    let (start, end) = TSEG;
    for (base, mask) in [
        (Some(SMRR.0), Some(0xffff_f800)),
        (Some(SMRR.0), None),
        (None, None),
    ] {
        let refusal = Refusal::Smrr {
            base,
            mask,
            start,
            end,
        };
        assert_eq!(check_smrr(base, mask, tsegmb, bgsm), Err(refusal));
    }
}

/// SMI_EN on a chipset whose SMI_LOCK is `lock`, and how often hv wrote it.
struct Switch {
    value: u32,
    lock: bool,
    writes: usize,
}

impl SmiEn for Switch {
    fn read(&mut self) -> u32 {
        self.value
    }

    fn write(&mut self, value: u32) {
        assert_eq!(value & (EOS | BIOS_RLS), 0);
        let kept = if self.lock { EOS | GBL_SMI_EN } else { EOS };
        self.value = value & !kept | self.value & kept;
        self.writes += 1;
    }
}

#[test]
fn a_switch_is_locked_if_it_doesnt_move_and_stays_as_it_was() {
    // Some events' enables and EOS, with SMIs on and off.
    for value in [0x0000_202b, 0x0000_202a] {
        for lock in [true, false] {
            let mut smi_en = Switch {
                value,
                lock,
                writes: 0,
            };
            assert_eq!(is_locked(&mut smi_en), Some(lock));
            assert_eq!(smi_en.value, value);
            // Only a switch that moved has to go back.
            assert_eq!(smi_en.writes, if lock { 1 } else { 2 });
        }
    }
}

/// A port where nothing answers.
struct Nothing;

impl SmiEn for Nothing {
    fn read(&mut self) -> u32 {
        !0
    }

    fn write(&mut self, _: u32) {
        panic!("a write where nothing answers");
    }
}

#[test]
fn a_port_where_nothing_answers_has_no_switch() {
    assert_eq!(is_locked(&mut Nothing), None);
}

#[test]
fn finds_the_switch_from_pm1as_control_register() {
    // QEMU's q35, and the last port from which the register fits.
    assert_eq!(port(0x604), Some(0x630));
    assert_eq!(port(0xffd0), Some(0xfffc));
    assert_eq!(port(0xffd1), None);
    assert_eq!(port(0xffff), None);
}

#[test]
fn knows_the_switch_of_its_host_bridges_and_of_qemus() {
    assert!(has_smi_switch(INTEL, 0x4610));
    assert!(has_smi_switch(INTEL, Q35));
    assert!(!has_smi_switch(INTEL, 0x4601));
    assert!(!has_smi_switch(0x1022, 0x4610));
    assert!(!has_smi_switch(0x1022, Q35));
}

#[test]
fn a_processor_may_have_only_the_writers_that_cpuid_allows() {
    // Leaf 7's EBX bit 25, leaf 6's EAX bit 19, leaf 1's EDX bit 21, and leaf 7's EDX bit 30.
    let bits = [
        [0, 0x0200_0000, 0, 0],
        [0x0008_0000, 0, 0, 0],
        [0, 0, 0, 0x0020_0000],
        [0, 0, 0, 0x4000_0000],
    ];
    for (writer, leaf) in WRITERS.iter().zip(bits) {
        assert!(may_have(writer, writer.leaf, &leaf), "{writer:?}");
        // Every other bit of the leaf, and a processor whose leaves end before it.
        let others = leaf.map(|register: u32| !register);
        assert!(!may_have(writer, writer.leaf, &others), "{writer:?}");
        assert!(!may_have(writer, writer.leaf - 1, &leaf), "{writer:?}");
    }
}

#[test]
fn refuses_a_cpu_on_which_firmware_left_a_writer_on() {
    // Without the features, and with them off but every bit set that doesn't turn one on.
    assert_eq!(check_writers(0, &[None; 4]), Ok(()));
    let off = [Some(!1), Some(!1), Some(0), Some(!0x8000_0000)];
    assert_eq!(check_writers(0, &off), Ok(()));
    // TraceEn, the feedback interface's enable bit, PEBS on the first general-purpose and the first
    // fixed counter, and RAR's enable bit.
    for (at, bit) in [(0, 1), (1, 1), (2, 1), (2, 1 << 32), (3, 1 << 31)] {
        let mut values = [Some(0); 4];
        values[at] = Some(bit);
        let refusal = Refusal::Writes {
            index: 3,
            writer: WRITERS[at],
            value: Some(bit),
        };
        assert_eq!(check_writers(3, &values), Err(refusal));
    }
}

#[test]
fn says_each_refusal_as_hvs_log_does() {
    let pavpc = LOCKS[index(Name::Pavpc)];
    let bios_done = LOCKS[index(Name::BiosDone)];
    let cases = [
        (
            Refusal::Unknown {
                vendor: INTEL,
                device: 0x29c0,
            },
            "hv doesn't know the lock bits of host bridge 8086:29c0",
        ),
        (
            Refusal::Open {
                vendor: INTEL,
                device: 0x4610,
                lock: pavpc,
                value: Some(0),
            },
            "firmware left PAVPC.PAVPLCK open on host bridge 8086:4610: configuration offset 0x58 \
             reads 0x0",
        ),
        (
            Refusal::Open {
                vendor: INTEL,
                device: 0x4610,
                lock: bios_done,
                value: None,
            },
            "firmware left MSR_BIOS_DONE's IA_UNTRUSTED on every thread open on host bridge \
             8086:4610: MSR 0x151 faults on RDMSR",
        ),
        (
            Refusal::Smrr {
                base: Some(SMRR.0),
                mask: None,
                start: TSEG.0,
                end: TSEG.1,
            },
            "SMRR doesn't cover TSEG, 0x7b000000 to 0x7b800000: IA32_SMRR_PHYSBASE reads \
             0x7b000006, IA32_SMRR_PHYSMASK faults on RDMSR",
        ),
        (
            Refusal::CpuSmrr { index: 3 },
            "CPU 3's SMRR differs from the bootstrap processor's",
        ),
        (
            Refusal::Writes {
                index: 3,
                writer: WRITERS[0],
                value: Some(0x2001),
            },
            "firmware left Processor Trace on, with which CPU 3 writes memory by itself: \
             IA32_RTIT_CTL (MSR 0x570) reads 0x2001",
        ),
        (
            Refusal::Writes {
                index: 0,
                writer: WRITERS[1],
                value: Some(0x3),
            },
            "firmware left the hardware feedback interface on, with which CPU 0 writes memory by \
             itself: IA32_HW_FEEDBACK_CONFIG (MSR 0x17d1) reads 0x3",
        ),
        (
            Refusal::Writes {
                index: 1,
                writer: WRITERS[2],
                value: Some(0x1),
            },
            "firmware left PEBS on, with which CPU 1 writes memory by itself: IA32_PEBS_ENABLE \
             (MSR 0x3f1) reads 0x1",
        ),
        (
            Refusal::Writes {
                index: 2,
                writer: WRITERS[3],
                value: Some(0x8000_0000),
            },
            "firmware left Remote Action Requests on, with which CPU 2 writes memory by itself: \
             MSR_RAR_CONTROL (MSR 0xed) reads 0x80000000",
        ),
        (
            Refusal::Mchbar {
                mchbar: 0xfedc_0000,
            },
            "hv can't tell where the host bridge's VT-d units are: MCHBAR reads 0xfedc0000",
        ),
        (
            Refusal::UnitOff {
                unit: Unit::Default,
                bar: 0,
            },
            "nothing translates the DMA of the devices without a VT-d unit of their own: VTDPVC0BAR \
             reads 0x0, so its VT-d unit is off",
        ),
        (
            Refusal::UnitLeftOut {
                unit: Unit::Graphics,
                at: 0xfed9_0000,
            },
            "nothing translates the DMA of the graphics (00:02.0): the DMAR leaves out GFXVTBAR's \
             VT-d unit, at 0xfed90000",
        ),
        (
            Refusal::UnitsShareBase {
                unit: Unit::Thunderbolt(3),
                at: 0xfed9_1000,
            },
            "the VT-d unit of the Thunderbolt port TBT_PCIe3 is at 0xfed91000, and so is another one",
        ),
        (
            Refusal::SecondSegment {
                pciexbar: 0xc000_0007,
            },
            "hv can't tell where the Thunderbolt ports are: PCIEXBAR reads 0xc0000007, with room for \
             a second PCI segment",
        ),
        (
            Refusal::UnknownPort {
                function: 1,
                vendor: 0x8086,
                device: 0x9a2d,
            },
            "hv doesn't know the VT-d unit of the Thunderbolt port at 00:07.1, 8086:9a2d",
        ),
        (
            Refusal::SmiSwitch { port: Some(0x1830) },
            "firmware left the switch for SMIs open: GBL_SMI_EN, at port 0x1830",
        ),
        (
            Refusal::SmiSwitch { port: None },
            "the FADT's PM1a control register doesn't lead to the switch for SMIs",
        ),
    ];
    for (refusal, line) in cases {
        assert_eq!(format!("{refusal}"), line);
        assert_eq!(
            format!("{}", Refused(refusal)),
            format!("hv refuses to start: {line}")
        );
    }
}
