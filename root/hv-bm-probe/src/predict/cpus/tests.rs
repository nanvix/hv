// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;
use std::path::Path;

use hv_vp::mitigation::{IBRS_IBPB, SSBD, STIBP};

use super::{checks, without_children};
use crate::predict::{Prediction, STOPPED, Verdict};
use crate::testing::{FakeCpu, ctx, file, scratch};
use crate::{Ctx, acpi};

/// CPUs 0 to 2, whose leaves go up to 0BH: CPU `n`'s x2APIC ID is `2n`, and each has
/// IA32_SPEC_CTRL with IBRS, STIBP, and SSBD, but CPU 2, which lacks STIBP. CPUID.01H:ECX's x2APIC
/// bit is `x2apic`.
fn cpus(x2apic: bool) -> FakeCpu {
    let mut cpu = FakeCpu::default();
    for n in 0..3 {
        cpu.leaves.insert((n, 0, 0), [0xb, 0, 0, 0]);
        cpu.leaves
            .insert((n, 1, 0), [0, 0, u32::from(x2apic) << 21, 0]);
        let stibp = if n == 2 { 0 } else { STIBP };
        cpu.leaves
            .insert((n, 7, 0), [0, 0, 0, IBRS_IBPB | stibp | SSBD]);
        // One level of SMT threads, two of them.
        cpu.leaves.insert((n, 0xb, 0), [1, 2, 0x100, 2 * n]);
    }
    cpu
}

fn machine(dir: &Path, online: &str, cpu: FakeCpu) -> Ctx {
    file(dir, "/root/sys/devices/system/cpu/online", online);
    Ctx {
        cpu: Box::new(cpu),
        ..ctx(dir)
    }
}

/// A host bridge that hv's lock table knows, 8086:9a14.
const KNOWN: u32 = 0x9a14_8086;

/// QEMU's q35 host bridge, which hv's lock table doesn't know.
const Q35: u32 = 0x29c0_8086;

/// q35's 4 CPUs, x2APIC IDs 0 to 3 with two threads per core, so that hv lists them as 0, 2, 1,
/// and 3: the bootstrap processor, the other root vCPU's CPU, then their siblings. Each has an
/// SMRR that covers `smrr_machine`'s TSEG.
fn smrr_cpus() -> FakeCpu {
    let mut cpu = FakeCpu::default();
    for n in 0..4 {
        cpu.leaves.insert((n, 0, 0), [0xb, 0, 0, 0]);
        cpu.leaves.insert((n, 1, 0), [0, 0, 1 << 21, 0]);
        cpu.leaves.insert((n, 0xb, 0), [1, 2, 0x100, n]);
        cpu.msrs.insert((n, 0x1f2), 0x7b00_0006);
        cpu.msrs.insert((n, 0x1f3), 0xff80_0800);
    }
    cpu
}

/// q35's ACPI tables, with the host bridge `ids`, whose TSEG is 0x7b00_0000 to 0x7b80_0000.
fn smrr_machine(dir: &Path, online: &str, cpu: FakeCpu, ids: u32) -> Ctx {
    acpi::tests::machine(dir, "q35");
    let mut config = vec![0; 256];
    for (offset, value) in [(0x00, ids), (0xb4, 0x7b80_0001), (0xb8, 0x7b00_0001)] {
        config[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }
    file(dir, "/root/sys/bus/pci/devices/0000:00:00.0/config", config);
    machine(dir, online, cpu)
}

/// hv compares each CPU that it starts with the bootstrap processor, in its own order, and refuses
/// to start over the first whose SMRR differs, by hv's index.
#[test]
fn predicts_whether_each_cpu_has_the_bootstrap_processors_smrr() {
    let dir = scratch("predict-smrr");
    let smrr =
        |online: &str, cpu: FakeCpu| checks(&smrr_machine(&dir, online, cpu, KNOWN)).unwrap();
    let same = "the 3 other CPUs that hv starts have the bootstrap processor's SMRR";
    let pass = Prediction::pass("locks-smrr-cpus", same);
    assert_eq!(smrr("0-3\n", smrr_cpus())[1], pass);
    // Linux's CPUs 1 and 3 differ, and hv starts x2APIC ID 1 as its CPU 2.
    let mut differ = smrr_cpus();
    for n in [1, 3] {
        differ.msrs.insert((n, 0x1f3), 0xff00_0800);
    }
    let line = "hv refuses to start: CPU 2's SMRR differs from the bootstrap processor's";
    let refuse = Prediction::refuse("locks-smrr-cpus", line.to_owned());
    assert_eq!(smrr("0-3\n", differ)[1], refuse);
    let offline = "Linux doesn't run hv's CPU 3 (x2APIC ID 3), whose SMRR the probe can't read";
    let unknown = Prediction::unknown("locks-smrr-cpus", offline);
    assert_eq!(smrr("0-2\n", smrr_cpus())[1], unknown);
    fs::remove_dir_all(dir).unwrap();
}

/// hv records no SMRR to compare on a host bridge that its lock table doesn't know, or if the
/// bootstrap processor's SMRR doesn't cover TSEG: it stops at an earlier lock check instead.
#[test]
fn stops_before_comparing_an_smrr_that_hv_doesnt_record() {
    let dir = scratch("predict-smrr-none");
    let differ = || {
        let mut cpu = smrr_cpus();
        cpu.msrs.insert((1, 0x1f3), 0xff00_0800);
        cpu
    };
    let unknown = format!("{STOPPED}: its lock table doesn't know the host bridge");
    let ctx = smrr_machine(&dir, "0-3\n", differ(), Q35);
    assert_eq!(
        checks(&ctx).unwrap()[1],
        Prediction::unknown("locks-smrr-cpus", unknown)
    );
    // The bootstrap processor's IA32_SMRR_PHYSMASK without its valid bit.
    let mut invalid = differ();
    invalid.msrs.insert((0, 0x1f3), 0xff80_0000);
    let uncovered = format!("{STOPPED}: the bootstrap processor's SMRR doesn't cover TSEG");
    let ctx = smrr_machine(&dir, "0-3\n", invalid, KNOWN);
    assert_eq!(
        checks(&ctx).unwrap()[1],
        Prediction::unknown("locks-smrr-cpus", uncovered)
    );
    fs::remove_dir_all(dir).unwrap();
}

/// hv stops on a bootstrap processor without an x2APIC, with hv-boot's line, before it compares
/// the CPUs' SMRR.
#[test]
fn predicts_whether_the_bootstrap_processor_has_an_x2apic() {
    let dir = scratch("predict-x2apic");
    let predictions = checks(&machine(&dir, "0\n", cpus(true))).unwrap();
    let x2apic = &predictions[0];
    assert_eq!((x2apic.id, x2apic.verdict), ("x2apic", Verdict::Pass));
    // A machine without a host bridge to read.
    let unread = "the probe can't tell: there's no /sys/bus/pci/devices/0000:00:00.0/config";
    assert_eq!(
        predictions[1],
        Prediction::unknown("locks-smrr-cpus", unread)
    );
    let predictions = checks(&machine(&dir, "0\n", cpus(false))).unwrap();
    let x2apic = &predictions[0];
    let refused = (x2apic.verdict, x2apic.message.as_deref());
    assert_eq!(
        refused,
        (Verdict::Refuse, Some("the processor has no x2APIC"))
    );
    assert_eq!(
        predictions[1],
        Prediction::unknown("locks-smrr-cpus", STOPPED)
    );
    fs::remove_dir_all(dir).unwrap();
}

/// hv runs no children on a CPU whose controls of IA32_SPEC_CTRL aren't the bootstrap
/// processor's, which predict.json names by its x2APIC ID, as hv does.
#[test]
fn names_the_cpus_whose_spec_ctrl_controls_differ() {
    let dir = scratch("predict-children");
    let ctx = machine(&dir, "0-1\n", cpus(true));
    assert!(without_children(&ctx).unwrap().is_empty());
    let ctx = machine(&dir, "0-2\n", cpus(true));
    assert_eq!(without_children(&ctx).unwrap(), [4]);
    // Without leaf 0BH, CPU 2's x2APIC ID is its initial APIC ID, CPUID.01H:EBX[31:24].
    let mut legacy = cpus(true);
    legacy.leaves.insert((2, 0, 0), [7, 0, 0, 0]);
    legacy.leaves.insert((2, 1, 0), [0, 5 << 24, 1 << 21, 0]);
    let ctx = machine(&dir, "0-2\n", legacy);
    assert_eq!(without_children(&ctx).unwrap(), [5]);
    let mut broken = cpus(true);
    broken.broken.push(1);
    let error = format!(
        "{:#}",
        without_children(&machine(&dir, "0-2\n", broken)).unwrap_err()
    );
    assert!(error.starts_with("failed to read CPU 1's CPUID"), "{error}");
    fs::remove_dir_all(dir).unwrap();
}
