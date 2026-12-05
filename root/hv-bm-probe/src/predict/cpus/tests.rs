// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;

use hv_vp::mitigation::{IBRS_IBPB, SSBD, STIBP};

use super::{checks, without_children};
use crate::Ctx;
use crate::predict::Verdict;
use crate::testing::{FakeCpu, ctx, file, scratch};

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

fn machine(dir: &std::path::Path, online: &str, cpu: FakeCpu) -> Ctx {
    file(dir, "/root/sys/devices/system/cpu/online", online);
    Ctx {
        cpu: Box::new(cpu),
        ..ctx(dir)
    }
}

/// hv stops on a bootstrap processor without an x2APIC, with hv-boot's line.
#[test]
fn predicts_whether_the_bootstrap_processor_has_an_x2apic() {
    let dir = scratch("predict-x2apic");
    let ctx = machine(&dir, "0\n", cpus(true));
    let x2apic = &checks(&ctx).unwrap()[0];
    assert_eq!((x2apic.id, x2apic.verdict), ("x2apic", Verdict::Pass));
    let ctx = machine(&dir, "0\n", cpus(false));
    let x2apic = &checks(&ctx).unwrap()[0];
    let refused = (x2apic.verdict, x2apic.message.as_deref());
    assert_eq!(
        refused,
        (Verdict::Refuse, Some("the processor has no x2APIC"))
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
