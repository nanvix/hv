// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;
use std::path::Path;

use super::{BRIDGE, STOPPED, checks};
use crate::Ctx;
use crate::acpi::tests::{
    NVS_REGION, TABLES_REGION, firmware, fixtures, machine, poke, rsdp_to, sdt,
};
use crate::predict::{MAX_PROCESSORS, Prediction, Verdict};
use crate::sys;
use crate::testing::{FakeCpu, ctx, file, qemu_cpus, scratch};

/// A region of 1 MiB and a page past q35's, for large tables.
const LARGE: (u64, u64, &str) = (0x8000_0000, 0x8010_1000, "ACPI Tables");

/// QEMU's q35 under `dir`, with 4 CPUs, x2APIC IDs 0 to 3, as hv finds it.
fn q35(dir: &Path) {
    machine(dir, "q35");
    firmware(dir, "q35", &[TABLES_REGION, NVS_REGION]);
}

/// A context for `dir` whose CPU 0 gives CPUID's `leaves`, by leaf, and zeros for the others.
fn with_cpuid(dir: &Path, leaves: &[(u32, [u32; 4])]) -> Ctx {
    let leaves = leaves
        .iter()
        .map(|&(leaf, registers)| ((0, leaf, 0), registers));
    let cpu = FakeCpu {
        leaves: leaves.collect(),
        ..FakeCpu::default()
    };
    Ctx {
        cpu: Box::new(cpu),
        ..ctx(dir)
    }
}

/// The fixture `table` of q35, changed by `change`, with its checksum.
fn changed(table: &str, change: impl FnOnce(&mut Vec<u8>)) -> Vec<u8> {
    let mut bytes = fs::read(fixtures("q35").join(format!("{table}.dat"))).unwrap();
    change(&mut bytes);
    bytes[9] = 0;
    bytes[9] = (bytes.iter().fold(0u8, |sum, b| sum.wrapping_add(*b))).wrapping_neg();
    bytes
}

/// A MADT at `at`, in place of q35's, that lists the enabled processors with x2APIC IDs 1 to `last`,
/// after the bootstrap processor, 0.
fn madt_at(dir: &Path, at: u64, last: u32) {
    let mut body = [0xfee0_0000u32.to_le_bytes(), 0u32.to_le_bytes()].concat();
    for id in 1..=last {
        let entry = [
            [9, 16, 0, 0],
            id.to_le_bytes(),
            1u32.to_le_bytes(),
            id.to_le_bytes(),
        ];
        body.extend(entry.concat());
    }
    poke(dir, at, &sdt(b"APIC", &body));
    let xsdt = changed("XSDT", |x| x[44..52].copy_from_slice(&at.to_le_bytes()));
    poke(dir, 0x7fb7_d0e8, &xsdt);
}

/// A table that hv's boot lookup refuses gives hv's line, and the area predicts no check after it.
#[test]
fn refuses_the_tables_as_hv_does() {
    let dir = scratch("predict-acpi-tables");
    q35(&dir);
    let mut madt = fs::read(fixtures("q35").join("APIC.dat")).unwrap();
    madt[9] ^= 1;
    poke(&dir, 0x7fb7_8000, &madt);
    let line = "hv refuses to start: the firmware's ACPI tables: Checksum";
    let mut expected = std::vec![Prediction::refuse("acpi-tables", line.to_owned())];
    expected.extend(
        super::IDS[1..]
            .iter()
            .map(|&id| Prediction::unknown(id, STOPPED)),
    );
    assert_eq!(checks(&ctx(&dir)).unwrap(), expected);
    fs::remove_dir_all(dir).unwrap();
}

/// With two threads per core, hv's survey and the root's view pass on q35: CPUID gives the TSC's
/// frequency, and the CPUs that run root vCPUs are 0 and 2.
#[test]
fn predicts_the_survey_and_the_root_view() {
    let dir = scratch("predict-acpi-survey");
    q35(&dir);
    let smt = [
        (0, [0x16, 0, 0, 0]),
        (0xb, [1, 2, 1 << 8, 0]),
        (0x15, [2, 130, 38_400_000, 0]),
    ];
    let predictions = checks(&with_cpuid(&dir, &smt)).unwrap();
    let details: Vec<_> = (predictions.iter())
        .map(|p| (p.verdict, p.detail.as_deref().unwrap_or_default()))
        .collect();
    let survey = [
        (Verdict::Pass, "a core's threads take 1 ID bits"),
        (Verdict::Pass, "hv runs on 4 CPUs, roots on 2 with SMT off"),
        (
            Verdict::Pass,
            "CPUID gives the TSC's frequency, 2496000000 Hz",
        ),
    ];
    assert_eq!(details[1..4], survey);
    let view = "hv builds it for 2 root vCPUs with SMT off";
    assert_eq!(details[6], (Verdict::Pass, view));
    fs::remove_dir_all(dir).unwrap();
}

/// Where CPUID gives the SMT level but contradicts itself on it, the survey predicts hv's line for
/// that, and a root vCPU on the bootstrap processor only.
#[test]
fn tells_a_contradictory_smt_level_from_a_missing_one() {
    let dir = scratch("predict-acpi-contradiction");
    q35(&dir);
    // Two threads per core by leaf 0BH, and one by leaf 1FH.
    let leaves = [
        (0, [0x1f, 0, 0, 0]),
        (0xb, [1, 2, 1 << 8, 0]),
        (0x1f, [0, 1, 1 << 8, 0]),
    ];
    let predictions = checks(&with_cpuid(&dir, &leaves)).unwrap();
    let line =
        "CPUID contradicts itself on the SMT level: only the bootstrap processor runs a root vCPU";
    let survey = [
        Prediction::refuse("survey-smt", line.to_owned()),
        Prediction::pass("survey-cpus", "hv runs on 4 CPUs, roots on 1 with SMT off"),
    ];
    assert_eq!(predictions[1..3], survey);
    fs::remove_dir_all(dir).unwrap();
}

/// On QEMU's CPU as the probe recorded it there, which has two threads per core and gives no TSC
/// frequency in CPUID, and q35's tables, the survey predicts what it predicted on QEMU.
#[test]
fn predicts_the_survey_on_qemus_cpu_as_on_qemu() {
    let dir = scratch("predict-acpi-qemu");
    q35(&dir);
    let ctx = Ctx {
        cpu: Box::new(qemu_cpus(1)),
        ..ctx(&dir)
    };
    let predictions = checks(&ctx).unwrap();
    let survey: Vec<_> = (predictions[1..4].iter())
        .map(|p| (p.verdict, p.detail.as_deref().unwrap_or_default()))
        .collect();
    let measured = "hv measures the TSC against the PM timer at port 0x608";
    let expected = [
        (Verdict::Pass, "a core's threads take 1 ID bits"),
        (Verdict::Pass, "hv runs on 4 CPUs, roots on 2 with SMT off"),
        (Verdict::Unknown, measured),
    ];
    assert_eq!(survey, expected);
    fs::remove_dir_all(dir).unwrap();
}

/// A root vCPU's x2APIC ID that device interrupts can't reach leaves hv running no root.
#[test]
fn refuses_a_root_vcpu_that_interrupts_cant_reach() {
    let dir = scratch("predict-acpi-apic-id");
    q35(&dir);
    let far = [(0, [0xb, 0, 0, 0]), (0xb, [1, 2, 1 << 8, 0x105])];
    let predictions = checks(&with_cpuid(&dir, &far)).unwrap();
    let line = "the root kernel can't boot: the root's ACPI view: ApicId; hv runs no root";
    assert_eq!(
        predictions[6],
        Prediction::refuse("acpi-root-view", line.to_owned())
    );
    fs::remove_dir_all(dir).unwrap();
}

/// Without CPUID's frequency, a PM timer, or an HPET whose registers hv can use, hv can't calibrate
/// the TSC, and stops.
#[test]
fn refuses_to_calibrate_the_tsc_without_a_timer() {
    // An HPET under another signature, or one whose registers are I/O ports.
    let hpets: [fn(&mut Vec<u8>); 2] = [|h| h[3] = b'X', |h| h[40] = 1];
    for hpet in hpets {
        let dir = scratch("predict-acpi-tsc");
        q35(&dir);
        // A hardware-reduced FADT, whose PM timer OSPM ignores.
        poke(&dir, 0x7fb7_9000, &changed("FACP", |f| f[114] |= 0x10));
        poke(&dir, 0x7fb7_7000, &changed("HPET", hpet));
        let predictions = checks(&ctx(&dir)).unwrap();
        let refusal = Prediction::refuse("survey-tsc", "no way to calibrate the TSC".to_owned());
        let stopped = ["locks-chipset", "acpi-sleep", "acpi-root-view"]
            .map(|id| Prediction::unknown(id, STOPPED));
        assert_eq!(
            (&predictions[3], &predictions[4..]),
            (&refusal, &stopped[..])
        );
        fs::remove_dir_all(dir).unwrap();
    }
}

/// A MADT that lists more processors than hv runs on stops hv, which counts the others.
#[test]
fn refuses_more_processors_than_hv_runs_on() {
    let dir = scratch("predict-acpi-cpus");
    q35(&dir);
    madt_at(&dir, 0x7fb7_a800, 70);
    let predictions = checks(&ctx(&dir)).unwrap();
    let line = "hv refuses to start: the firmware lists 7 more processors than the 64 that hv runs \
                on: switch SMT off in the firmware, or some cores";
    let refusal = Prediction::refuse("survey-cpus", line.to_owned());
    let stopped = [
        "survey-tsc",
        "locks-chipset",
        "acpi-sleep",
        "acpi-root-view",
    ];
    let stopped = stopped.map(|id| Prediction::unknown(id, STOPPED));
    assert_eq!(
        (&predictions[2], &predictions[3..]),
        (&refusal, &stopped[..])
    );
    fs::remove_dir_all(dir).unwrap();
}

/// A MADT that lists more enabled processors than the probe lists leaves what hv's list of CPUs
/// decides unknown, rather than keeping the probe busy.
#[test]
fn leaves_a_long_list_of_processors_unknown() {
    let dir = scratch("predict-acpi-many-cpus");
    machine(&dir, "q35");
    firmware(&dir, "q35", &[TABLES_REGION, NVS_REGION, LARGE]);
    madt_at(&dir, LARGE.0, MAX_PROCESSORS as u32 + 1);
    let predictions = checks(&ctx(&dir)).unwrap();
    let why = "the MADT lists 16385 enabled processors, more than the probe lists";
    let unknown = (
        &Prediction::unknown("survey-cpus", why),
        &Prediction::unknown("acpi-root-view", why),
    );
    assert_eq!((&predictions[2], &predictions[6]), unknown);
    fs::remove_dir_all(dir).unwrap();
}

/// Without CPUID's frequency, hv measures the TSC against the PM timer, or else the HPET, which only
/// hv's boot shows count.
#[test]
fn leaves_a_measured_tsc_unknown() {
    let dir = scratch("predict-acpi-pm-timer");
    q35(&dir);
    let measured = "hv measures the TSC against the PM timer at port 0x608";
    assert_eq!(
        checks(&ctx(&dir)).unwrap()[3],
        Prediction::unknown("survey-tsc", measured)
    );
    // A hardware-reduced FADT, whose PM timer OSPM ignores, leaves q35's HPET.
    poke(&dir, 0x7fb7_9000, &changed("FACP", |f| f[114] |= 0x10));
    let measured = "hv measures the TSC against the HPET at 0xfed00000, if the entry identity map \
                    holds its registers";
    assert_eq!(
        checks(&ctx(&dir)).unwrap()[3],
        Prediction::unknown("survey-tsc", measured)
    );
    fs::remove_dir_all(dir).unwrap();
}

/// Where leaf 15H leaves the crystal's frequency out, hv measures the TSC, and leaf 16H's base
/// frequency is its last resort, so it calibrates the TSC in any case.
#[test]
fn predicts_a_measurement_that_the_base_frequency_backs() {
    let dir = scratch("predict-acpi-base-frequency");
    q35(&dir);
    let leaves = [
        (0, [0x16, 0, 0, 0]),
        (0x15, [2, 216, 0, 0]),
        (0x16, [2600, 0, 0, 0]),
    ];
    let predicted = || checks(&with_cpuid(&dir, &leaves)).unwrap().swap_remove(3);
    let measured = "hv measures the TSC against the PM timer at port 0x608, or else takes CPUID's \
                    base frequency, 2600000000 Hz";
    assert_eq!(predicted(), Prediction::pass("survey-tsc", measured));
    // Neither a PM timer nor an HPET.
    poke(&dir, 0x7fb7_9000, &changed("FACP", |f| f[114] |= 0x10));
    poke(&dir, 0x7fb7_7000, &changed("HPET", |h| h[40] = 1));
    let base = "hv takes CPUID's base frequency for the TSC's, 2600000000 Hz";
    assert_eq!(predicted(), Prediction::pass("survey-tsc", base));
    fs::remove_dir_all(dir).unwrap();
}

/// With a DMAR alone, the probe says of a chipset that hv knows which of the functions that hv hides
/// Linux sees, and leaves the rest to hv's boot. One that hv doesn't know, as q35's own, gives hv's
/// line, and the area predicts no check after it. Without the bridge's IDs, the probe can't tell.
#[test]
fn tells_a_chipset_that_hv_doesnt_know() {
    let dir = scratch("predict-acpi-chipset");
    let tables = (0x7fb7_3000, TABLES_REGION.1, TABLES_REGION.2);
    machine(&dir, "q35-iommu");
    firmware(&dir, "q35-iommu", &[tables, NVS_REGION]);
    let root = dir.join("root");
    let predicted = || checks(&ctx(&dir)).unwrap().split_off(4);
    let none = format!("Linux gives no IDs at {BRIDGE}");
    assert_eq!(
        predicted()[0],
        Prediction::unknown("locks-chipset", none.clone())
    );
    file(&root, BRIDGE, [0x86, 0x80, 0x18]);
    assert_eq!(predicted()[0], Prediction::unknown("locks-chipset", none));
    file(&root, BRIDGE, 0xa080_8086u32.to_le_bytes());
    let pmc = "/sys/bus/pci/devices/0000:00:1f.2/config";
    file(&root, pmc, 0xa0a1_8086u32.to_le_bytes());
    let known = "hv knows chipset a080, but only its boot reads the rest; to Linux, 00:1f.1 (P2SB) \
                 is hidden, and 00:1f.2 (PMC) shows";
    assert_eq!(predicted()[0], Prediction::unknown("locks-chipset", known));
    file(&root, BRIDGE, 0x2918_8086u32.to_le_bytes());
    let line = "hv refuses to start: hv doesn't know the chipset whose bridge is 8086:2918, so it \
                can't keep the root from moving the PM1 ports";
    let refused = [
        Prediction::refuse("locks-chipset", line.to_owned()),
        Prediction::unknown("acpi-sleep", STOPPED),
        Prediction::unknown("acpi-root-view", STOPPED),
    ];
    assert_eq!(predicted(), refused);
    fs::remove_dir_all(dir).unwrap();
}

/// hv checks no chipset with AMD-Vi, and gets to no such check without an IOMMU's table: the area
/// refuses no chipset there, even one that hv doesn't know.
#[test]
fn leaves_the_chipset_alone_without_vtd() {
    let dir = scratch("predict-acpi-no-vtd");
    q35(&dir);
    file(&dir.join("root"), BRIDGE, 0x2918_8086u32.to_le_bytes());
    let predicted = || checks(&ctx(&dir)).unwrap().swap_remove(4);
    assert_eq!(predicted(), Prediction::unknown("locks-chipset", STOPPED));
    // An IVRS in place of the last table that q35's XSDT lists.
    let ivrs = fs::read(fixtures("q35-amd-iommu").join("IVRS.dat")).unwrap();
    poke(&dir, 0x7fb7_a800, &ivrs);
    let xsdt = changed("XSDT", |x| {
        let last = x.len() - 8;
        x[last..].copy_from_slice(&0x7fb7_a800u64.to_le_bytes());
    });
    poke(&dir, 0x7fb7_d0e8, &xsdt);
    let amd = "hv checks no chipset with AMD-Vi";
    assert_eq!(predicted(), Prediction::pass("locks-chipset", amd));
    fs::remove_dir_all(dir).unwrap();
}

/// Without the ACPI regions, or the RSDP's address, the probe can't tell, and says why.
#[test]
fn says_why_it_cant_tell() {
    let missing = [
        (
            "/dev/mem",
            "the probe read no ACPI regions: failed to open /dev/mem",
        ),
        (
            "/sys/firmware/efi/systab",
            "UEFI's configuration table has no ACPI 2.0 RSDP",
        ),
    ];
    for (path, why) in missing {
        let dir = scratch("predict-acpi-unknown");
        q35(&dir);
        fs::remove_file(sys::path(&dir.join("root"), path)).unwrap();
        for prediction in checks(&ctx(&dir)).unwrap() {
            assert_eq!(prediction.verdict, Verdict::Unknown);
            assert!(prediction.detail.unwrap().starts_with(why), "{path}");
        }
        fs::remove_dir_all(dir).unwrap();
    }
}

/// A root table that lists more bytes of tables than the probe lets hv's lookup check, counting the
/// DSDT that each FADT names through both of its fields, leaves the checks unknown, rather than
/// keeping the probe busy.
#[test]
fn leaves_an_endless_lookup_unknown() {
    // A header that claims 1 MiB, which an XSDT lists 65 times, or which the FADT that an XSDT lists
    // 33 times names as its DSDT.
    for (signature, listed, times) in [(b"SSDT", LARGE.0, 65), (b"DSDT", 0x7fb7_9000, 33)] {
        let dir = scratch("predict-acpi-budget");
        machine(&dir, "q35");
        firmware(&dir, "q35", &[TABLES_REGION, NVS_REGION, LARGE]);
        poke(
            &dir,
            LARGE.0,
            &[&signature[..], &(1u32 << 20).to_le_bytes()].concat(),
        );
        let fadt = changed("FACP", |f| {
            f[40..44].copy_from_slice(&(LARGE.0 as u32).to_le_bytes());
            f[140..148].copy_from_slice(&LARGE.0.to_le_bytes());
        });
        poke(&dir, 0x7fb7_9000, &fadt);
        let entries: Vec<u8> = (0..times).flat_map(|_| listed.to_le_bytes()).collect();
        poke(&dir, 0x7fb7_a800, &sdt(b"XSDT", &entries));
        poke(&dir, 0x7fb7_e014, &rsdp_to(0x7fb7_a800));
        for prediction in checks(&ctx(&dir)).unwrap() {
            assert_eq!(prediction.verdict, Verdict::Unknown);
            let detail = prediction.detail.unwrap();
            assert!(detail.ends_with("more than the probe checks"), "{detail}");
        }
        fs::remove_dir_all(dir).unwrap();
    }
}
