// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;
use std::path::Path;

use serde_json::{Value, json};

use super::{RANGE, collect, dump, family_model, read};
use crate::Ctx;
use crate::testing::{FakeCpu, ctx, file, json, qemu_cpus, qemu_dump, qemu_leaves, scratch};

/// Two CPUs of a hybrid part with no hypervisor: a P-core with x2APIC ID 0 and an E-core with 8.
/// Both enumerate IA32_ARCH_CAPABILITIES, which only the P-core's RDMSR reads.
fn hybrid() -> FakeCpu {
    let mut cpu = FakeCpu::default();
    cpu.msrs.insert((0, 0x10a), 0x0c00_0000_2c6b);
    for (n, core_type, x2apic_id) in [(0, 0x40, 0), (1, 0x20, 8)] {
        let leaves = [
            // The last basic leaf is 1FH, and the vendor "GenuineIntel".
            ((0x0, 0), [0x1f, 0x756e_6547, 0x6c65_746e, 0x4965_6e69]),
            // Family 6, model 9AH, stepping 3.
            ((0x1, 0), [0x0009_06a3, 0, 1 << 28, 0]),
            // Two caches; then subleaf 2, of cache type 0, ends them.
            ((0x4, 0), [0x121, 0, 0, 0]),
            ((0x4, 1), [0x122, 0, 0, 0]),
            ((0x4, 3), [0x143, 0, 0, 0]),
            // Leaf 7's last subleaf is 2: hybrid, IBRS_IBPB, and ARCH_CAPABILITIES.
            ((0x7, 0), [2, 0, 0, (1 << 15) | (1 << 26) | (1 << 29)]),
            ((0x7, 2), [0, 0, 0, 0x1f]),
            ((0x7, 3), [0, 0, 0, 0xff]),
            // The SMT and core levels; then subleaf 2, of level type 0, ends them.
            ((0xb, 0), [1, 1, 0x100, x2apic_id]),
            ((0xb, 1), [4, 8, 0x201, x2apic_id]),
            ((0xb, 2), [0, 0, 0x2, x2apic_id]),
            // The XSAVE components 0, 1, and 9.
            ((0xd, 0), [0x2e7, 0xa88, 0xa88, 0]),
            ((0xd, 1), [0xf, 0, 0x1900, 0]),
            ((0xd, 9), [8, 0xa80, 0, 0]),
            ((0x1a, 0), [core_type << 24, 0, 0, 0]),
            // The TMUL leaf's subleaf 1, with AMX-FP8.
            ((0x1e, 1), [0x10, 0, 0, 0]),
            ((0x8000_0000, 0), [0x8000_0008, 0, 0, 0]),
            ((0x8000_0008, 0), [0x3027, 0x1234, 0, 0]),
        ];
        for ((leaf, subleaf), registers) in leaves {
            cpu.leaves.insert((n, leaf, subleaf), registers);
        }
    }
    cpu
}

/// A context on `cpu`, whose CPUs 0 and 1 are online.
fn machine(dir: &Path, cpu: FakeCpu) -> Ctx {
    file(dir, "/root/sys/devices/system/cpu/online", "0-1\n");
    file(
        dir,
        "/root/sys/devices/system/cpu/cpu0/microcode/version",
        "0x430\n",
    );
    Ctx {
        cpu: Box::new(cpu),
        ..ctx(dir)
    }
}

#[test]
fn reads_each_leafs_subleaves_as_the_leaf_says() {
    let leaves = read(&hybrid(), 1).unwrap();
    for read in [
        (4, 1),
        (7, 1),
        (7, 2),
        (0xb, 1),
        (0xd, 9),
        (0x1e, 1),
        (0x1f, 0),
    ] {
        assert!(leaves.contains_key(&read), "{read:x?}");
    }
    for skipped in [(4, 2), (4, 3), (7, 3), (0xb, 2), (0xd, 2), (0x4000_0000, 0)] {
        assert!(!leaves.contains_key(&skipped), "{skipped:x?}");
    }
    assert!(leaves.contains_key(&(0x8000_0008, 0)) && !leaves.contains_key(&(0x8000_0009, 0)));
}

#[test]
fn reads_a_hypervisors_leaves_only_under_one() {
    let mut cpu = hybrid();
    cpu.leaves.insert((0, 0x1, 0), [0x0009_06a3, 0, 1 << 31, 0]);
    cpu.leaves
        .insert((0, 0x4000_0000, 0), [0x4000_0001, 0, 0, 0]);
    cpu.leaves
        .insert((1, 0x4000_0000, 0), [0x4000_0001, 0, 0, 0]);
    let hypervisor = |n| {
        read(&cpu, n)
            .unwrap()
            .into_keys()
            .filter(|(leaf, _)| leaf >> 28 == 4)
    };
    let leaves: Vec<_> = hypervisor(0).collect();
    assert_eq!(leaves, [(0x4000_0000, 0), (0x4000_0001, 0)]);
    assert_eq!(hypervisor(1).count(), 0);
}

#[test]
fn reads_only_the_first_leaf_of_a_range_whose_last_is_outside_it() {
    let mut cpu = hybrid();
    cpu.leaves.insert((0, 0x8000_0000, 0), [0x1f, 0, 0, 0]);
    let leaves = read(&cpu, 0).unwrap();
    let extended: Vec<_> = leaves
        .into_keys()
        .filter(|(leaf, _)| leaf >> 31 == 1)
        .collect();
    assert_eq!(extended, [(0x8000_0000, 0)]);
}

#[test]
fn reads_the_first_leaves_of_a_range_longer_than_the_probe_reads() {
    let mut cpu = hybrid();
    cpu.leaves.insert((0, 0x8000_0000, 0), [u32::MAX, 0, 0, 0]);
    let leaves = read(&cpu, 0).unwrap();
    let extended: Vec<_> = leaves.into_keys().map(|(leaf, _)| leaf).collect();
    assert_eq!(extended.last(), Some(&(0x8000_0000 + RANGE - 1)));
    assert!(extended.contains(&0x8000_0008));
}

/// The walk reads QEMU's CPU leaf for leaf as the probe read it on QEMU, and dumps it alike
/// (fixtures/qemu-tcg-max).
#[test]
fn reads_qemus_cpu_as_on_qemu() {
    let leaves = read(&qemu_cpus(1), 0).unwrap();
    assert_eq!(leaves, qemu_leaves());
    assert_eq!(dump(&leaves), qemu_dump());
}

#[test]
fn records_each_cpus_leaves() {
    let dir = scratch("cpu-records");
    collect(&machine(&dir, hybrid())).unwrap();
    for n in 0..2 {
        let dump = fs::read_to_string(dir.join(format!("out/cpuid/cpu{n}.txt"))).unwrap();
        let line =
            "   0x00000004 0x01: eax=0x00000122 ebx=0x00000000 ecx=0x00000000 edx=0x00000000";
        assert!(dump.lines().any(|l| l == line), "{dump}");
        assert_eq!(dump.lines().count(), read(&hybrid(), n).unwrap().len());
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn records_each_cpus_identity_and_mitigation_inputs() {
    let dir = scratch("cpu-identity");
    let mut cpu = hybrid();
    // Leaf 8000_0021H is AMD's; CPU 1 doesn't have it.
    cpu.leaves
        .insert((0, 0x8000_0000, 0), [0x8000_0021, 0, 0, 0]);
    cpu.leaves.insert((0, 0x8000_0021, 0), [0x24, 0, 0x6, 0]);
    collect(&machine(&dir, cpu)).unwrap();
    let cpus = json(&dir, "cpu.json");
    let p_core = json!({
        "cpu": 0, "vendor": "GenuineIntel", "signature": "0x906a3", "family": 6, "model": 0x9a,
        "stepping": 3, "microcode": "0x430", "x2apic_id": 0, "core_type": "0x40",
        "leaf1_ecx": "0x10000000", "leaf7_edx": "0x24008000", "leaf7_2_edx": "0x1f", "leaf8000_0008_ebx": "0x1234",
        "leaf8000_0021_eax": "0x24", "leaf8000_0021_ecx": "0x6",
        "arch_capabilities": "0xc0000002c6b",
    });
    assert_eq!(cpus["cpus"][0], p_core);
    let e_core = &cpus["cpus"][1];
    assert_eq!(e_core["core_type"], "0x20");
    assert_eq!(e_core["x2apic_id"], 8);
    assert_eq!(e_core["microcode"], Value::Null);
    assert_eq!(e_core["leaf8000_0021_eax"], "0x0");
    assert_eq!(e_core["arch_capabilities"], Value::Null);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn combines_the_signatures_fields() {
    assert_eq!(family_model(0x0009_06a3), (6, 0x9a));
    assert_eq!(family_model(0x00a2_0f10), (0x19, 0x21));
    assert_eq!(family_model(0x0001_0543), (5, 4));
}

#[test]
fn leaves_out_a_cpu_whose_cpuid_fails() {
    let dir = scratch("cpu-broken");
    let mut cpu = hybrid();
    cpu.broken.push(1);
    let error = format!("{:#}", collect(&machine(&dir, cpu)).unwrap_err());
    assert!(
        error.starts_with("failed to read CPUID (") && error.ends_with(") on CPU 1"),
        "{error}"
    );
    assert!(dir.join("out/cpuid/cpu0.txt").exists() && !dir.join("out/cpuid/cpu1.txt").exists());
    assert_eq!(
        json(&dir, "cpu.json")["cpus"].as_array().map(Vec::len),
        Some(1)
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn keeps_a_cpus_record_whose_microcode_version_cant_be_read() {
    let dir = scratch("cpu-microcode");
    let ctx = machine(&dir, hybrid());
    // A directory where the version's file should be fails to read.
    fs::create_dir_all(dir.join("root/sys/devices/system/cpu/cpu1/microcode/version")).unwrap();
    let error = format!("{:#}", collect(&ctx).unwrap_err());
    assert!(
        error.starts_with("failed to read the microcode's version (")
            && error.ends_with(") on CPU 1"),
        "{error}"
    );
    let cpus = json(&dir, "cpu.json")["cpus"].clone();
    assert_eq!(
        (cpus[1]["cpu"].clone(), cpus[1]["microcode"].clone()),
        (json!(1), Value::Null)
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn drops_the_dumps_of_an_earlier_run() {
    let dir = scratch("cpu-earlier");
    file(&dir, "/out/cpuid/cpu7.txt", "a CPU that is now offline\n");
    collect(&machine(&dir, hybrid())).unwrap();
    let mut dumps: Vec<_> = fs::read_dir(dir.join("out/cpuid"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name())
        .collect();
    dumps.sort();
    assert_eq!(dumps, ["cpu0.txt", "cpu1.txt"]);
    fs::remove_dir_all(dir).unwrap();
}
