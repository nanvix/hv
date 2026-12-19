// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;

use serde_json::{Value, json};

use super::collect;
use crate::Ctx;
use crate::testing::{FakeCpu, ctx, file, json, scratch};

/// CPU 0 has VMX on, locked by firmware, and two of the capability MSRs; CPU 1 has no VMX MSRs, as
/// on a processor without VMX.
fn cpus() -> FakeCpu {
    let mut cpu = FakeCpu::default();
    cpu.msrs.insert((0, 0x3a), 0x5);
    cpu.msrs.insert((0, 0x480), 0x00da_0400_0000_0004);
    cpu.msrs.insert((0, 0x48c), 0x0f01_06f3_4141);
    cpu
}

#[test]
fn records_each_cpus_vmx_msrs() {
    let dir = scratch("vmx");
    file(&dir, "/root/sys/devices/system/cpu/online", "0-1\n");
    collect(&Ctx {
        cpu: Box::new(cpus()),
        ..ctx(&dir)
    })
    .unwrap();
    let record = json(&dir, "vmx.json");
    let msrs = |n: usize| record["cpus"][n]["msrs"].as_object().unwrap().clone();
    let (cpu0, cpu1) = (msrs(0), msrs(1));
    assert_eq!(cpu0.len(), 21);
    assert_eq!(cpu0["0x3a"], "0x5");
    assert_eq!(cpu0["0x480"], "0xda040000000004");
    assert_eq!(cpu0["0x48c"], "0xf0106f34141");
    assert_eq!(cpu0["0x493"], Value::Null);
    assert!(cpu1.values().all(Value::is_null) && cpu1.len() == 21);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn keeps_a_cpus_record_whose_msrs_cant_be_read() {
    let dir = scratch("vmx-broken");
    file(&dir, "/root/sys/devices/system/cpu/online", "0-1\n");
    let mut cpu = cpus();
    cpu.broken.push(1);
    let error = format!(
        "{:#}",
        collect(&Ctx {
            cpu: Box::new(cpu),
            ..ctx(&dir)
        })
        .unwrap_err()
    );
    assert!(
        error.starts_with("failed to read MSR 0x3a (") && error.ends_with(") on CPU 1"),
        "{error}"
    );
    let record = json(&dir, "vmx.json");
    assert_eq!(record["cpus"][1], json!({"cpu": 1, "msrs": {}}));
    assert_eq!(record["cpus"][0]["msrs"]["0x3a"], "0x5");
    fs::remove_dir_all(dir).unwrap();
}
