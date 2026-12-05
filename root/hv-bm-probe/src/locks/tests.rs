// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;

use serde_json::{Value, json};

use super::{HOST_BRIDGE, collect};
use crate::Ctx;
use crate::testing::{FakeCpu, ctx, file, json, scratch};

/// A host bridge's configuration space with these IDs, TSEGMB and BGSM set, and GGC locked.
fn config(ids: u32) -> Vec<u8> {
    let mut config = vec![0; 256];
    let doublewords = [
        (0x00, ids),
        (0x50, 0x01c1),
        (0xb4, 0x7b80_0001),
        (0xb8, 0x7b00_0001),
    ];
    for (offset, value) in doublewords {
        config[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }
    config
}

/// QEMU's q35 host bridge, which hv's lock table doesn't know.
const Q35: u32 = 0x29c0_8086;

/// CPU 0 with IA_UNTRUSTED and SMRR, whose base and mask both CPUs have; CPU 1 without
/// MSR_BIOS_DONE.
fn cpus() -> FakeCpu {
    let mut cpu = FakeCpu::default();
    for n in 0..2 {
        cpu.msrs.insert((n, 0xfe), 0xd0a);
        cpu.msrs.insert((n, 0x1f2), 0x7b00_0006);
        cpu.msrs.insert((n, 0x1f3), 0xff80_0800);
    }
    cpu.msrs.insert((0, 0x151), 0x3);
    cpu
}

fn run(dir: &std::path::Path, config: &[u8], cpu: FakeCpu) -> anyhow::Result<()> {
    file(dir, "/root/sys/devices/system/cpu/online", "0-1\n");
    file(dir, &format!("/root{HOST_BRIDGE}"), config);
    collect(&Ctx {
        cpu: Box::new(cpu),
        ..ctx(dir)
    })
}

#[test]
fn records_each_cpus_locks_and_the_host_bridges() {
    let dir = scratch("locks");
    run(&dir, &config(Q35), cpus()).unwrap();
    let locks = json(&dir, "locks.json");
    let cpu0 =
        json!({"0x151": "0x3", "0xfe": "0xd0a", "0x1f2": "0x7b000006", "0x1f3": "0xff800800"});
    assert_eq!(locks["cpus"][0], json!({"cpu": 0, "msrs": cpu0}));
    assert_eq!(locks["cpus"][1]["msrs"]["0x151"], Value::Null);
    let host_bridge = json(&dir, "hostbridge.json");
    let ids = (
        &host_bridge["vendor"],
        &host_bridge["device"],
        &host_bridge["known"],
    );
    assert_eq!(ids, (&json!("8086"), &json!("29c0"), &json!(false)));
    let doublewords = host_bridge["config"].as_object().unwrap();
    // The IDs, TSEGMB and BGSM, and the doublewords of the table's 10 locks in configuration
    // space, two of which are TSEGMB and BGSM.
    assert_eq!(doublewords.len(), 11);
    assert_eq!(doublewords["0x50"], "0x1c1");
    assert_eq!(doublewords["0xb4"], "0x7b800001");
    assert_eq!(doublewords["0x58"], "0x0");
    let bytes = fs::read(dir.join("out/pci-00-00-0.bin")).unwrap();
    assert_eq!(bytes, config(Q35));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn says_whether_hvs_lock_table_knows_the_host_bridge() {
    let dir = scratch("locks-known");
    // An 11th generation Intel Core UP3 part's.
    run(&dir, &config(0x9a14_8086), cpus()).unwrap();
    assert_eq!(json(&dir, "hostbridge.json")["known"], json!(true));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn fails_on_a_configuration_space_too_short_for_the_locks() {
    let dir = scratch("locks-short");
    // An earlier run's records of the host bridge.
    run(&dir, &config(Q35), cpus()).unwrap();
    let error = format!("{:#}", run(&dir, &config(Q35)[..64], cpus()).unwrap_err());
    assert!(
        error.ends_with("has 64 bytes, which end before 0xb8"),
        "{error}"
    );
    // The CPUs' record comes first, and no earlier record of the host bridge passes for this run's.
    assert_eq!(json(&dir, "locks.json")["cpus"][0]["cpu"], json!(0));
    assert!(!dir.join("out/hostbridge.json").exists());
    let bytes = fs::read(dir.join("out/pci-00-00-0.bin")).unwrap();
    assert_eq!(bytes, &config(Q35)[..64]);
    fs::remove_file(dir.join(format!("root{HOST_BRIDGE}"))).unwrap();
    let ctx = Ctx {
        cpu: Box::new(cpus()),
        ..ctx(&dir)
    };
    collect(&ctx).unwrap_err();
    assert!(!dir.join("out/pci-00-00-0.bin").exists());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn says_what_it_couldnt_read_of_the_cpus_and_the_host_bridge() {
    let dir = scratch("locks-both");
    let mut cpu = cpus();
    cpu.broken.push(1);
    let error = format!("{:#}", run(&dir, &config(Q35)[..64], cpu).unwrap_err());
    let (cpus, host_bridge) = error.split_once("; ").unwrap();
    assert!(
        cpus.starts_with("failed to read MSR 0x151 (") && cpus.ends_with(") on CPU 1"),
        "{error}"
    );
    assert!(host_bridge.ends_with("which end before 0xb8"), "{error}");
    fs::remove_dir_all(dir).unwrap();
}
