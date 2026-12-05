// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;
use std::path::Path;

use super::{STOPPED, checks};
use crate::Ctx;
use crate::acpi::tests::{
    NVS_REGION, TABLES_REGION, firmware, fixtures, machine, poke, rsdp_to, sdt,
};
use crate::predict::{Prediction, Verdict};
use crate::sys;
use crate::testing::{FakeCpu, ctx, scratch};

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
        (Verdict::Pass, "hv runs on 4 CPUs, roots on 2"),
        (
            Verdict::Pass,
            "CPUID gives the TSC's frequency, 2496000000 Hz",
        ),
    ];
    assert_eq!(details[1..4], survey);
    assert_eq!(details[5], (Verdict::Pass, "hv builds it for 2 root vCPUs"));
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
        predictions[5],
        Prediction::refuse("acpi-root-view", line.to_owned())
    );
    fs::remove_dir_all(dir).unwrap();
}

/// Without CPUID's frequency, a PM timer, or an HPET, hv can't calibrate the TSC, and stops.
#[test]
fn refuses_to_calibrate_the_tsc_without_a_timer() {
    let dir = scratch("predict-acpi-tsc");
    q35(&dir);
    // A hardware-reduced FADT, whose PM timer OSPM ignores, and an HPET under another signature.
    poke(&dir, 0x7fb7_9000, &changed("FACP", |f| f[114] |= 0x10));
    poke(&dir, 0x7fb7_7000, &changed("HPET", |h| h[3] = b'X'));
    let predictions = checks(&ctx(&dir)).unwrap();
    let refusal = Prediction::refuse("survey-tsc", "no way to calibrate the TSC".to_owned());
    let stopped = [
        Prediction::unknown("acpi-sleep", STOPPED),
        Prediction::unknown("acpi-root-view", STOPPED),
    ];
    assert_eq!(
        (&predictions[3], &predictions[4..]),
        (&refusal, &stopped[..])
    );
    fs::remove_dir_all(dir).unwrap();
}

/// A MADT that lists more processors than hv runs on gives hv's count of the others.
#[test]
fn counts_the_processors_past_hvs_list() {
    let dir = scratch("predict-acpi-cpus");
    q35(&dir);
    // x2APIC entries for IDs 1 to 70, after the bootstrap processor, 0.
    let mut body = [0xfee0_0000u32.to_le_bytes(), 0u32.to_le_bytes()].concat();
    for id in 1..=70u32 {
        let entry = [
            [9, 16, 0, 0],
            id.to_le_bytes(),
            1u32.to_le_bytes(),
            id.to_le_bytes(),
        ];
        body.extend(entry.concat());
    }
    poke(&dir, 0x7fb7_a800, &sdt(b"APIC", &body));
    let xsdt = changed("XSDT", |x| {
        x[44..52].copy_from_slice(&0x7fb7_a800u64.to_le_bytes())
    });
    poke(&dir, 0x7fb7_d0e8, &xsdt);
    let predictions = checks(&ctx(&dir)).unwrap();
    let line = "7 more processors than the 64 that hv runs on";
    assert_eq!(
        predictions[2],
        Prediction::refuse("survey-cpus", line.to_owned())
    );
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

/// A root table that lists more bytes of tables than the probe lets hv's lookup check leaves the
/// checks unknown, rather than keeping the probe busy.
#[test]
fn leaves_an_endless_lookup_unknown() {
    let dir = scratch("predict-acpi-budget");
    machine(&dir, "q35");
    let large = (0x8000_0000, 0x8010_1000, "ACPI Tables");
    firmware(&dir, "q35", &[TABLES_REGION, NVS_REGION, large]);
    // A header that claims 1 MiB, which an XSDT lists 65 times.
    poke(
        &dir,
        0x8000_0000,
        &[&b"SSDT"[..], &(1u32 << 20).to_le_bytes()].concat(),
    );
    let entries: Vec<u8> = (0..65).flat_map(|_| 0x8000_0000u64.to_le_bytes()).collect();
    poke(&dir, 0x7fb7_a800, &sdt(b"XSDT", &entries));
    poke(&dir, 0x7fb7_e014, &rsdp_to(0x7fb7_a800));
    for prediction in checks(&ctx(&dir)).unwrap() {
        assert_eq!(prediction.verdict, Verdict::Unknown);
        let detail = prediction.detail.unwrap();
        assert!(detail.ends_with("more than the probe checks"), "{detail}");
    }
    fs::remove_dir_all(dir).unwrap();
}
