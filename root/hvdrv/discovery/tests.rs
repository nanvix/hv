// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

fn registers(eax: u32, [ebx, ecx, edx]: [u32; 3]) -> CpuidResult {
    CpuidResult { eax, ebx, ecx, edx }
}

/// hv's leaves, as hv v0 answers them for the root.
fn hv(leaf: u32) -> CpuidResult {
    match leaf {
        LEAF_VENDOR => registers(LEAF_MAX, SIGNATURE),
        LEAF_PRIVILEGES => registers(Privileges::ROOT.0, [0; 3]),
        LEAF_LIMITS => registers(64, [48, 256, 0]),
        LEAF_TSC_FREQUENCY => registers(0x0bad_cafe, [1, 0, 0]),
        _ => registers(0, [0; 3]),
    }
}

fn absent(cpuid: impl Fn(u32) -> CpuidResult) -> Absent {
    match decode(cpuid) {
        Ok(hv) => panic!("found hv: {hv}"),
        Err(absent) => absent,
    }
}

#[test]
fn decodes_hvs_leaves() {
    let Ok(found) = decode(hv) else {
        panic!("hv not found")
    };
    assert_eq!((found.version, found.features.0), (0, 0));
    assert_eq!((found.max_vps, found.gpa_width), (64, 48));
    assert_eq!(found.max_partitions, 256);
    assert_eq!(found.tsc_frequency, 0x1_0bad_cafe);
}

#[test]
fn reads_the_fast_paths_only_from_an_hv_whose_leaves_reach_them() {
    let fast = FastPaths(FastPaths::HYPERCALL_PAGE.0 | FastPaths::IPI.0);
    let leaves = |max| {
        move |leaf| match leaf {
            LEAF_VENDOR => registers(max, SIGNATURE),
            LEAF_FAST_PATHS => registers(fast.0, [0; 3]),
            _ => hv(leaf),
        }
    };
    // hv v0's leaves end before the fast paths' leaf, whatever the CPU returns there.
    let Ok(v0) = decode(leaves(LEAF_MAX)) else {
        panic!("hv not found")
    };
    assert_eq!(v0.fast_paths.0, 0);
    let Ok(found) = decode(leaves(LEAF_FAST_PATHS)) else {
        panic!("hv not found")
    };
    assert_eq!(found.fast_paths.0, fast.0);
}

#[test]
fn refuses_other_signatures() {
    let hyper_v = absent(|_| registers(0x4000_000b, [0x7263_694d, 0x666f_736f, 0x7648_2074]));
    let text = r#"the hypervisor signature is "Microsoft Hv""#;
    assert_eq!(format!("{hyper_v}"), text);
    let none = absent(|_| registers(0, [0, 0, 0x0a]));
    let text = r#"the hypervisor signature is "\x00\x00\x00\x00\x00\x00\x00\x00\n\x00\x00\x00""#;
    assert_eq!(format!("{none}"), text);
}

#[test]
fn refuses_missing_leaves_and_privileges() {
    let short = absent(|leaf| match leaf {
        LEAF_VENDOR => registers(LEAF_MAX - 1, SIGNATURE),
        _ => hv(leaf),
    });
    assert!(matches!(short, Absent::Leaves(last) if last == LEAF_MAX - 1));
    let unprivileged = absent(|leaf| match leaf {
        LEAF_PRIVILEGES => registers(Privileges::ROOT.0 >> 1, [0; 3]),
        _ => hv(leaf),
    });
    let text = "the root may only make the call classes 0x1f";
    assert_eq!(format!("{unprivileged}"), text);
}
