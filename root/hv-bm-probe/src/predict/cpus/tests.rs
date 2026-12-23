// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;
use std::path::Path;

use hv_boot::locks::table::LOCKS;
use hv_boot::locks::{self, Lock, Register};
use hv_vp::mitigation::{
    AMD_AUTO_IBRS, AMD_IBPB, AMD_IBRS, AMD_LFENCE_SERIALIZING, ARCH_CAPABILITIES, IBRS_ALL,
    IBRS_IBPB, L1D_FLUSH, MD_CLEAR, MDS_NO, MMIO_NO, RDCL_NO, SSBD, STIBP, TAA_NO,
};

use super::{checks, without_children};
use crate::acpi::tests::{NVS_REGION, TABLES_REGION};
use crate::predict::{Prediction, STOPPED, Verdict};
use crate::testing::{FakeCpu, ctx, file, qemu_cpus, scratch};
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
/// SMRR that covers `smrr_machine`'s TSEG, and the bootstrap processor's lock MSRs are closed.
fn smrr_cpus() -> FakeCpu {
    let mut cpu = FakeCpu::default();
    for n in 0..4 {
        cpu.leaves.insert((n, 0, 0), [0xb, 0, 0, 0]);
        cpu.leaves.insert((n, 1, 0), [0, 0, 1 << 21, 0]);
        cpu.leaves.insert((n, 0xb, 0), [1, 2, 0x100, n]);
        cpu.msrs.insert((n, 0x1f2), 0x7b00_0006);
        cpu.msrs.insert((n, 0x1f3), 0xff80_0800);
    }
    for lock in &LOCKS {
        if let Register::Msr(index) = lock.register {
            let value = cpu.msrs.entry((0, index)).or_default();
            *value = close(lock, *value);
        }
    }
    cpu
}

/// `value` with `lock` closed, as hv-boot's `closed` reads it: as it is if it's closed already.
fn close(lock: &Lock, value: u64) -> u64 {
    if locks::closed(lock, Some(value)) {
        value
    } else {
        value | lock.all | (lock.any & lock.any.wrapping_neg())
    }
}

/// q35's ACPI tables in their regions, as hv's boot lookup finds them, and the host bridge `ids`,
/// whose locks are closed and whose TSEG is 0x7b00_0000 to 0x7b80_0000.
fn smrr_machine(dir: &Path, online: &str, cpu: FakeCpu, ids: u32) -> Ctx {
    acpi::tests::firmware(dir, "q35", &[TABLES_REGION, NVS_REGION]);
    let mut config = [0u32; 64];
    (config[0], config[0xb4 / 4], config[0xb8 / 4]) = (ids, 0x7b80_0000, 0x7b00_0000);
    for lock in &LOCKS {
        if let Register::Config(offset) = lock.register {
            let at = usize::from(offset) / 4;
            config[at] = close(lock, u64::from(config[at])) as u32;
        }
    }
    let config: Vec<u8> = config.iter().flat_map(|d| d.to_le_bytes()).collect();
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
    // Linux's copy of the MADT, which an initrd can override, doesn't count: hv's lookup finds the
    // firmware's.
    file(&dir, "/root/sys/firmware/acpi/tables/APIC", b"APIC");
    assert_eq!(smrr("0-3\n", smrr_cpus())[1], pass);
    // Linux's CPU 1 differs, which hv starts as its CPU 2, after x2APIC ID 2.
    let differ = |cpus: &[u32]| {
        let mut cpu = smrr_cpus();
        for &n in cpus {
            cpu.msrs.insert((n, 0x1f3), 0xff00_0800);
        }
        smrr("0-3\n", cpu).remove(1)
    };
    let line = "hv refuses to start: CPU 2's SMRR differs from the bootstrap processor's";
    let refuse = Prediction::refuse("locks-smrr-cpus", line.to_owned());
    assert_eq!(differ(&[1]), refuse);
    // Linux's CPU 3, hv's CPU 3, differs too, which hv names only if its CPU 2 stalls.
    let both = differ(&[1, 3]);
    let others = "other APs differ too, by hv's index: 3; hv names the first to reach its check, \
                  CPU 2 unless an AP stalls on its way online";
    let refused = (
        both.verdict,
        both.message.as_deref(),
        both.detail.as_deref(),
    );
    assert_eq!(refused, (Verdict::Refuse, Some(line), Some(others)));
    // Linux doesn't run hv's CPU 3, which may differ too.
    let mut cpu = smrr_cpus();
    cpu.msrs.insert((1, 0x1f3), 0xff00_0800);
    let mut predictions = smrr("0-2\n", cpu);
    // hv stops there, before it looks for the CPUs' fixes.
    let behind = Prediction::unknown("mitigations", STOPPED);
    assert_eq!(predictions[2], behind);
    let unread = predictions.remove(1);
    let detail = "the probe can't read the SMRR of the APs that Linux doesn't run, by hv's index: \
                  3; hv names the first to reach its check, CPU 2 unless an AP stalls on its way \
                  online";
    let refused = (unread.message.as_deref(), unread.detail.as_deref());
    assert_eq!(refused, (Some(line), Some(detail)));
    let offline = "Linux doesn't run hv's CPU 3 (x2APIC ID 3), whose SMRR the probe can't read";
    let unknown = Prediction::unknown("locks-smrr-cpus", offline);
    assert_eq!(smrr("0-2\n", smrr_cpus())[1], unknown);
    fs::remove_dir_all(dir).unwrap();
}

/// hv records no SMRR to compare where an earlier lock check fails on the bootstrap processor: it
/// stops there, with the line that the prediction gives as why.
#[test]
fn stops_before_comparing_an_smrr_that_hv_doesnt_record() {
    let dir = scratch("predict-smrr-none");
    let differ = || {
        let mut cpu = smrr_cpus();
        cpu.msrs.insert((1, 0x1f3), 0xff00_0800);
        cpu
    };
    let detail = |cpu, ids| {
        let prediction = checks(&smrr_machine(&dir, "0-3\n", cpu, ids))
            .unwrap()
            .remove(1);
        assert_eq!(prediction.verdict, Verdict::Unknown);
        prediction.detail.unwrap()
    };
    let refused = format!("{STOPPED}: hv refuses to start:");
    let unknown = "hv doesn't know the lock bits of host bridge 8086:29c0";
    assert_eq!(detail(differ(), Q35), format!("{refused} {unknown}"));
    // MSR_BIOS_DONE faults on the bootstrap processor.
    let mut open = differ();
    open.msrs.remove(&(0, 0x151));
    let open = detail(open, KNOWN);
    let left = format!("{refused} firmware left MSR_BIOS_DONE's");
    assert!(open.starts_with(&left), "{open}");
    // The bootstrap processor's SMRR lies below TSEG.
    let mut below = differ();
    below.msrs.insert((0, 0x1f2), 0x7a00_0006);
    let uncovered = "SMRR doesn't cover TSEG, 0x7b000000 to 0x7b800000: IA32_SMRR_PHYSBASE reads \
                     0x7a000006, IA32_SMRR_PHYSMASK reads 0xff800800";
    assert_eq!(detail(below, KNOWN), format!("{refused} {uncovered}"));
    fs::remove_dir_all(dir).unwrap();
}

/// hv refuses to start where a CPU is known to lack a fix against speculation that it needs, and
/// logs a line for each such CPU, in its own order.
#[test]
fn predicts_whether_each_cpu_has_the_fixes_that_it_needs() {
    let dir = scratch("predict-fixes");
    // Intel CPUs with current microcode, but Linux's CPUs in `old`, which L1TF affects, and whose
    // microcode has no L1D flush.
    let intel = |old: &[u32]| {
        let mut cpu = smrr_cpus();
        for n in 0..4 {
            let (flush, spared) = if old.contains(&n) {
                (0, 0)
            } else {
                (L1D_FLUSH, RDCL_NO)
            };
            let fixes = MD_CLEAR | IBRS_IBPB | flush | ARCH_CAPABILITIES;
            cpu.leaves.insert((n, 7, 0), [0, 0, 0, fixes]);
            let unaffected = spared | IBRS_ALL | MDS_NO | TAA_NO | MMIO_NO;
            cpu.msrs.insert((n, 0x10a), unaffected);
        }
        cpu
    };
    let found = |online: &str, cpu: FakeCpu| {
        let predictions = checks(&smrr_machine(&dir, online, cpu, KNOWN));
        predictions.unwrap().remove(2)
    };
    let found_none = "no CPU is known to lack a fix that it needs, with the microcode that Linux \
                      runs on";
    let pass = Prediction::pass("mitigations", found_none);
    assert_eq!(found("0-3\n", intel(&[])), pass);
    // Linux's CPU 1 is hv's CPU 2.
    let line = "hv refuses to start: CPU 2 lacks L1D_FLUSH, against L1TF; hv loads no microcode, so \
                only newer firmware, a newer CPU, or the hypervisor below hv, if any, may provide them";
    let refuse = Prediction::refuse("mitigations", line.to_owned());
    assert_eq!(found("0-3\n", intel(&[1])), refuse);
    let both = found("0-3\n", intel(&[1, 3]));
    let detail = "hv logs such a line for each of 2 CPUs, this one first";
    assert_eq!(
        (both.message.as_deref(), both.detail.as_deref()),
        (Some(line), Some(detail))
    );
    // hv sets IBRS only if every CPU can hold it, so where one can't, each of them lacks it.
    let mut mixed = intel(&[]);
    mixed
        .msrs
        .insert((1, 0x10a), RDCL_NO | MDS_NO | TAA_NO | MMIO_NO);
    let mixed = found("0-3\n", mixed);
    let line = "hv refuses to start: CPU 0 lacks IBRS or Automatic IBRS, against branch target \
                injection; hv loads";
    let detail = "hv logs such a line for each of 4 CPUs, this one first";
    let message = mixed.message.unwrap();
    assert!(message.starts_with(line), "{message}");
    assert_eq!(mixed.detail.as_deref(), Some(detail));
    let offline = "Linux doesn't run hv's CPU 3 (x2APIC ID 3), whose CPUID the probe can't read";
    let unknown = Prediction::unknown("mitigations", offline);
    assert_eq!(found("0-2\n", intel(&[1])), unknown);
    // hv reads the MSR where CPUID lists it, without a fallback.
    let mut faulting = intel(&[]);
    faulting.msrs.remove(&(1, 0x10a));
    let faults = "RDMSR faults on IA32_ARCH_CAPABILITIES, which CPUID lists, on hv's CPU 2, and \
                  would stop hv there";
    let unknown = Prediction::unknown("mitigations", faults);
    assert_eq!(found("0-3\n", faulting), unknown);
    fs::remove_dir_all(dir).unwrap();
}

/// On AMD's CPUs, some fixes show only in what hv's own writes find, which the probe doesn't make:
/// here, whether a Zen 3's IBPB drops the branch types' predictions, by whether it takes SBPB;
/// whether DE_CFG's LFENCE_SERIALIZE sticks on one that doesn't list a serializing LFENCE; and
/// whether EFER's AIBRSE does on one that lists Automatic IBRS.
#[test]
fn leaves_to_hv_the_fixes_that_only_its_writes_find() {
    let dir = scratch("predict-fixes-amd");
    let found = |ebx: u32, eax: u32| {
        let mut cpu = smrr_cpus();
        for n in 0..4 {
            // "AuthenticAMD", family 19h, model 21h.
            cpu.leaves
                .insert((n, 0, 0), [0xb, 0x6874_7541, 0x444d_4163, 0x6974_6e65]);
            cpu.leaves.insert((n, 1, 0), [0x00a2_0f10, 0, 1 << 21, 0]);
            cpu.leaves
                .insert((n, 0x8000_0000, 0), [0x8000_0021, 0, 0, 0]);
            cpu.leaves.insert((n, 0x8000_0008, 0), [0, ebx, 0, 0]);
            cpu.leaves.insert((n, 0x8000_0021, 0), [eax, 0, 0, 0]);
        }
        let predictions = checks(&smrr_machine(&dir, "0-3\n", cpu, KNOWN));
        predictions.unwrap().remove(2)
    };
    let unknown = found(AMD_IBPB | AMD_IBRS, AMD_LFENCE_SERIALIZING);
    assert_eq!((unknown.verdict, unknown.message), (Verdict::Unknown, None));
    let without = "only hv's own writes tell; where they don't take, hv logs: hv refuses to start: \
                   CPU 0 lacks an IBPB that drops the predicted branch types, against SRSO;";
    let detail = unknown.detail.unwrap();
    assert!(detail.starts_with(without), "{detail}");
    // Without IBPB, hv refuses whatever its writes find, but its line depends on them: on DE_CFG's,
    // or on EFER's, which turns automatic IBRS on.
    let least =
        "hv's own writes may tell it of more than this: hv refuses to start: CPU 0 lacks IBPB";
    for (ebx, eax) in [(AMD_IBRS, 0), (0, AMD_LFENCE_SERIALIZING | AMD_AUTO_IBRS)] {
        let refuse = found(ebx, eax);
        assert_eq!((refuse.verdict, refuse.message), (Verdict::Refuse, None));
        let detail = refuse.detail.unwrap();
        assert!(detail.starts_with(least), "{detail}");
    }
    fs::remove_dir_all(dir).unwrap();
}

/// On QEMU's CPUs as the probe recorded them there, with q35's tables and host bridge, the area
/// predicts what it predicted on QEMU: hv's x2APIC check passes, every CPU runs children, and hv's
/// lock checks stop it before it compares the CPUs' SMRR, or checks their mitigations.
#[test]
fn predicts_qemus_cpus_as_on_qemu() {
    let dir = scratch("predict-qemu");
    let ctx = smrr_machine(&dir, "0-3\n", qemu_cpus(4), Q35);
    let x2apic = Prediction::pass(
        "x2apic",
        "the bootstrap processor's CPUID.01H:ECX[21] is set",
    );
    let unknown = "hv refuses to start: hv doesn't know the lock bits of host bridge 8086:29c0";
    let stopped = |id| Prediction::unknown(id, format!("{STOPPED}: {unknown}"));
    let behind = ["locks-smrr-cpus", "mitigations"].map(stopped);
    let predictions = checks(&ctx).unwrap();
    assert_eq!((&predictions[0], &predictions[1..]), (&x2apic, &behind[..]));
    assert!(without_children(&ctx).unwrap().is_empty());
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
    // Nor firmware's tables, which list hv's CPUs.
    let fixes = &predictions[2];
    assert_eq!((fixes.id, fixes.verdict), ("mitigations", Verdict::Unknown));
    let predictions = checks(&machine(&dir, "0\n", cpus(false))).unwrap();
    let x2apic = &predictions[0];
    let refused = (x2apic.verdict, x2apic.message.as_deref());
    assert_eq!(
        refused,
        (Verdict::Refuse, Some("the processor has no x2APIC"))
    );
    let behind = ["locks-smrr-cpus", "mitigations"].map(|id| Prediction::unknown(id, STOPPED));
    assert_eq!(predictions[1..], behind);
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

/// On bare metal, hv runs no children on an AMD CPU below v0's floor, Zen 2, even with the
/// bootstrap processor's controls of IA32_SPEC_CTRL (`Enumerated::runs_children`).
#[test]
fn names_the_amd_cpus_below_the_floor() {
    let dir = scratch("predict-floor");
    let mut amd = cpus(true);
    for n in 0..3 {
        // "AuthenticAMD"; Zen 2 (family 17h, model 31h) but CPU 2, a Zen 1 (model 01h), with no
        // hypervisor bit; and CPU 0's controls throughout.
        amd.leaves
            .insert((n, 0, 0), [0xb, 0x6874_7541, 0x444d_4163, 0x6974_6e65]);
        let signature = if n == 2 { 0x0080_0f11 } else { 0x0083_0f10 };
        amd.leaves.insert((n, 1, 0), [signature, 0, 1 << 21, 0]);
        amd.leaves
            .insert((n, 7, 0), [0, 0, 0, IBRS_IBPB | STIBP | SSBD]);
    }
    let ctx = machine(&dir, "0-2\n", amd);
    assert_eq!(without_children(&ctx).unwrap(), [4]);
    fs::remove_dir_all(dir).unwrap();
}
