// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use alloc::string::ToString;

use super::super::tests::{INTEL, LEAF7, NO_IBRS, NONE, WITH_IBRS, amd_cpu, leaf1};
use super::super::*;
use super::Refused;

/// An Intel CPU with current microcode that none of Intel's vulnerabilities but BHI affects, as far
/// as it says: it doesn't enumerate RFDS_NO.
const CURRENT: Enumerated = Enumerated {
    leaf7_edx: LEAF7,
    arch_capabilities: RDCL_NO | IBRS_ALL | MDS_NO | TAA_NO | MMIO_NO,
    ..INTEL
};

/// A Zen 3 with current microcode: it takes SBPB, and DE_CFG's LFENCE_SERIALIZE reads back set.
fn zen3() -> Enumerated {
    Enumerated {
        sbpb: true,
        lfence_set: true,
        ..amd_cpu(0x19)
    }
}

/// A Zen 5 with current microcode.
fn zen5() -> Enumerated {
    Enumerated {
        leaf1_eax: leaf1(0x1a, 0x11),
        leaf8000_0021_eax: AMD_SRSO_NO | AMD_VERW_CLEAR,
        lfence_set: true,
        ..amd_cpu(0x1a)
    }
}

/// A CPU, hv's IA32_SPEC_CTRL there, the setting of the one gap that the CPU is known to have, and
/// what sets that gap's name apart.
type Case = (Enumerated, SpecCtrl, fn(&mut Gaps), &'static str);

#[test]
fn hv_starts_where_a_cpu_doesnt_say_whether_it_has_a_fix() {
    let rfds = Gaps { rfds: true, ..NONE };
    assert_eq!(CURRENT.gaps(WITH_IBRS), rfds);
    assert!(rfds.to_string().contains("against RFDS"));
    let tsa_unknown = Gaps {
        tsa_unknown: true,
        ..NONE
    };
    assert_eq!(zen3().gaps(WITH_IBRS), tsa_unknown);
    assert!(tsa_unknown.to_string().contains("family 19h doesn't say"));
    assert!(rfds.any() && tsa_unknown.any(), "hv warns of each");
    assert_eq!(zen5().gaps(WITH_IBRS), NONE);
    for e in [CURRENT, zen3(), zen5()] {
        assert_eq!(WITH_IBRS.refusal(&[e, e], false), None);
    }
}

#[test]
fn hv_refuses_on_each_fix_that_a_cpu_is_known_to_lack() {
    let intel = |leaf7_edx: u32, arch_capabilities: u64| Enumerated {
        leaf7_edx,
        arch_capabilities,
        ..CURRENT
    };
    let caps = CURRENT.arch_capabilities;
    let old_zen3 = Enumerated {
        sbpb: false,
        ..zen3()
    };
    let eraps = Enumerated {
        leaf8000_0021_eax: zen5().leaf8000_0021_eax | AMD_ERAPS,
        ..zen5()
    };
    let old_zen5 = Enumerated {
        leaf8000_0021_eax: AMD_SRSO_NO,
        ..zen5()
    };
    let dropped = Enumerated {
        lfence_set: false,
        ..zen3()
    };
    let tiger_lake = Enumerated {
        leaf1_eax: 0x0008_06c1,
        leaf1_ecx: AVX,
        ..CURRENT
    };
    let cases: [Case; 10] = [
        (
            CURRENT,
            NO_IBRS,
            |g| g.branch_target = true,
            "against branch target injection",
        ),
        (
            intel(LEAF7 & !IBRS_IBPB, caps),
            WITH_IBRS,
            |g| g.ibpb = true,
            "against Spectre v2 across partitions",
        ),
        (
            intel(LEAF7 & !L1D_FLUSH, caps & !RDCL_NO),
            WITH_IBRS,
            |g| g.l1tf = true,
            "against L1TF",
        ),
        (
            intel(LEAF7 & !MD_CLEAR, caps & !MDS_NO),
            WITH_IBRS,
            |g| g.mds = true,
            "against MDS and TAA",
        ),
        (
            intel(LEAF7, caps & !MMIO_NO),
            WITH_IBRS,
            |g| g.mmio = true,
            "against MMIO stale data",
        ),
        (
            tiger_lake,
            WITH_IBRS,
            |g| g.gds = true,
            "the microcode against Gather Data Sampling (GDS_CTRL)",
        ),
        (
            old_zen3,
            WITH_IBRS,
            |g| g.ibpb_brtype = true,
            "against SRSO",
        ),
        (eraps, WITH_IBRS, |g| g.ibpb_ret = true, "(IBPB_RET)"),
        (
            old_zen5,
            WITH_IBRS,
            |g| g.tsa = true,
            "a VERW that clears what TSA reads",
        ),
        (
            dropped,
            WITH_IBRS,
            |g| g.lfence = true,
            "a dispatch-serializing LFENCE",
        ),
    ];
    for (e, value, set, name) in cases {
        let mut known = NONE;
        set(&mut known);
        assert_eq!(e.missing(value), Some(known));
        let named = known.to_string();
        assert!(named.contains(name), "{named}");
        assert_eq!(value.refusal(&[e], false), Some(0), "{known:?}");
        assert_eq!(value.refusal(&[e], true), None, "hv.toml's override");
    }
    assert_eq!(
        WITH_IBRS.refusal(&[zen3(), old_zen3, dropped], false),
        Some(1),
        "the first of the CPUs that lack one"
    );
}

#[test]
fn hv_starts_below_the_floor_where_no_children_run() {
    // Zen 1 has no IBRS, whatever its microcode.
    let zen1 = Enumerated {
        leaf1_eax: leaf1(0x17, 0x01),
        leaf8000_0008_ebx: AMD_IBPB,
        lfence_set: true,
        ..amd_cpu(0x17)
    };
    let value = SpecCtrl::shared(&[zen1]);
    assert!(zen1.below_floor() && zen1.gaps(value).branch_target);
    assert_eq!(value.refusal(&[zen1], false), None);
    let nested = Enumerated {
        leaf1_ecx: HYPERVISOR,
        ..zen1
    };
    assert_eq!(
        value.refusal(&[nested], false),
        Some(0),
        "under a hypervisor, any family runs children"
    );
}

#[test]
fn a_refusal_names_the_cpu_and_its_gaps() {
    let gaps = Gaps {
        ibpb_brtype: true,
        lfence: true,
        ..NONE
    };
    assert_eq!(
        Refused { cpu: 3, gaps }.to_string(),
        "hv refuses to start: CPU 3 lacks an IBPB that drops the predicted branch types, against \
         SRSO; a dispatch-serializing LFENCE, which hv's fences need (DE_CFG's LFENCE_SERIALIZE \
         didn't read back set); hv loads no microcode, so only newer firmware, a newer CPU, or the \
         hypervisor below hv, if any, may provide them"
    );
}
