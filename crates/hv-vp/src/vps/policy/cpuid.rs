// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The CPUID results that hv can virtualize for a child (GetSupportedCpuid) and those that it
//! accepts in a child VP's CPUID table (SetVpCpuid): hv-spec's `abi::cpu_support` and
//! `hypercall::vp::cpuid_allowed`, over what hv's CPUs give a child (`Blocks::cpuid`).

use vstd::prelude::*;

use hv_abi_verus::policy::{
    LEAF_1_FEATURES, LEAF_1_OFFERED, LEAF_7_0_FEATURES, LEAF_7_0_OFFERED, LEAF_7_1_OFFERED,
    LEAF_7_2_OFFERED, LEAF_7_N_FEATURES, LEAF_8000_0001_FEATURES, LEAF_8000_0001_OFFERED,
    LEAF_8000_0007_FEATURES, LEAF_8000_0007_OFFERED, LEAF_8000_0008_FEATURES,
    LEAF_8000_0008_OFFERED, XSAVE_COMPONENTS,
};
use hv_partition::ports::vps::CpuidEntry;
#[cfg(verus_only)]
use hv_spec::abi;
#[cfg(verus_only)]
use hv_spec::hypercall::supported_cpuid;
#[cfg(verus_only)]
use hv_spec::hypercall::vp::cpuid_allowed;
use hv_virt::block::ControlBlock;

use crate::vps::blocks::Blocks;
#[cfg(verus_only)]
use proofs::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(test)]
mod tests;

verus! {

/// CPUID.(0Dh, 1):EAX's XSAVE instructions that a child may see: XSAVEOPT, XSAVEC, XGETBV with
/// ECX = 1, and XSAVES, but not XFD, which v0 hides (hv-spec's `xsave::XFD`).
const XSAVE_INSTRUCTIONS: u32 = 0xf;

/// What hv can virtualize for CPUID leaf `leaf` and subleaf `subleaf`: EAX, EBX, ECX, and EDX
/// (GetSupportedCpuid). The hypervisor range has nothing for a child's table.
pub fn supported<B: ControlBlock, M: Blocks<B>>(leaf: u32, subleaf: u32) -> (r: [u32; 4])
    ensures
        supported_cpuid((leaf as nat, subleaf as nat)) == (
            r[0] as nat,
            r[1] as nat,
            r[2] as nat,
            r[3] as nat,
        ),
{
    proof {
        reveal(supported_cpuid);
    }
    if (0x4000_0000..=0x4fff_ffff).contains(&leaf) {
        [0, 0, 0, 0]
    } else {
        support(leaf, subleaf, M::cpuid(leaf, subleaf))
    }
}

/// Whether hv accepts CPUID entry `entry` in a child VP's CPUID table (SetVpCpuid), whatever the
/// partition's stage: every entry in the hypervisor range, whose leaves are the VMM's, and
/// elsewhere only the features and XSAVE layout that hv can virtualize, its own local APIC's
/// among them, which SetVpCpuid then refuses in a stage A partition.
pub fn allowed<B: ControlBlock, M: Blocks<B>>(entry: CpuidEntry) -> (r: bool)
    ensures
        r == cpuid_allowed(entry@.0, entry@.1),
{
    proof {
        reveal(cpuid_allowed);
        reveal(supported_cpuid);
    }
    if (0x4000_0000..=0x4fff_ffff).contains(&entry.leaf) {
        return true;
    }
    let subleaf = if entry.significant {
        entry.subleaf
    } else {
        0
    };
    let cpu = supported::<B, M>(entry.leaf, subleaf);
    admits(entry, cpu)
}

/// What hv can virtualize for CPUID leaf `leaf` and subleaf `subleaf`, outside the hypervisor
/// range, where hv's CPUs give a child `host` (hv-spec's `abi::cpu_support`).
fn support(leaf: u32, subleaf: u32, host: [u32; 4]) -> (r: [u32; 4])
    requires
        abi::host_cpuid((leaf as nat, subleaf as nat)) == (
            host[0] as nat,
            host[1] as nat,
            host[2] as nat,
            host[3] as nat,
        ),
        leaf == 0xd && 2 <= subleaf <= abi::xsave::MAX_COMPONENT ==> abi::xsave::layout(
            subleaf as nat,
        ) == (host[0] as nat, host[1] as nat, host[2] as nat, host[3] as nat),
    ensures
        abi::cpu_support((leaf as nat, subleaf as nat)) == (
            r[0] as nat,
            r[1] as nat,
            r[2] as nat,
            r[3] as nat,
        ),
{
    proof {
        reveal(abi::cpu_support);
        lemma_components(host[0]);
    }
    if leaf == 0xd {
        if subleaf == 0 {
            [host[0] & XSAVE_COMPONENTS as u32, 0, host[2], 0]
        } else if subleaf == 1 {
            [host[0] & XSAVE_INSTRUCTIONS, 0, 0, 0]
        } else if subleaf <= 9 && XSAVE_COMPONENTS & (1u64 << subleaf as u64) != 0 {
            host
        } else {
            [0, 0, 0, 0]
        }
    } else {
        let offered = offered(leaf, subleaf);
        let widths: u32 = if leaf == 0x8000_0008 {
            0xffff
        } else {
            0
        };
        [
            host[0] & (offered[0] | widths),
            host[1] & offered[1],
            host[2] & offered[2],
            host[3] & offered[3],
        ]
    }
}

/// Whether CPUID entry `entry`, outside the hypervisor range, sets only what hv can virtualize,
/// where that is `cpu` for its leaf and subleaf, and the features of hv's own local APIC, which
/// no CPU reports (hv-spec's `abi::features_supported`).
fn admits(entry: CpuidEntry, cpu: [u32; 4]) -> (r: bool)
    requires
        ({
            let subleaf = if entry.significant {
                entry.subleaf
            } else {
                0
            };
            abi::cpu_support((entry.leaf as nat, subleaf as nat)) == (
                cpu[0] as nat,
                cpu[1] as nat,
                cpu[2] as nat,
                cpu[3] as nat,
            )
        }),
    ensures
        r == abi::features_supported(entry@.0, entry@.1),
{
    proof {
        reveal(abi::features_supported);
        reveal(abi::leaf_supported);
        reveal(abi::cpu_support);
    }
    let r = entry.result;
    if entry.leaf == 0xd {
        if !entry.significant {
            false
        } else if entry.subleaf == 0 {
            r[0] as u64 & !(XSAVE_COMPONENTS & cpu[0] as u64) == 0 && r[3] == 0
        } else if entry.subleaf == 1 {
            r[0] as u64 & !(cpu[0] as u64 & !0x10) == 0 && r[2] == 0 && r[3] == 0
        } else if entry.subleaf <= 9 && XSAVE_COMPONENTS & (1u64 << entry.subleaf as u64) != 0 {
            r[0] == cpu[0] && r[1] == cpu[1] && r[2] == cpu[2] && r[3] == cpu[3]
        } else {
            r[0] == 0 && r[1] == 0 && r[2] == 0 && r[3] == 0
        }
    } else if entry.leaf == 7 && !entry.significant {
        false
    } else {
        let subleaf = if entry.significant {
            entry.subleaf
        } else {
            0
        };
        let bits = feature_bits(entry.leaf, subleaf);
        let apic = apic_features(entry.leaf);
        proof {
            lemma_widths(r[0]);
            lemma_widths(cpu[0]);
        }
        let features = r[0] & bits[0] & !(cpu[0] | apic[0]) == 0 && r[1] & bits[1] & !(cpu[1]
            | apic[1]) == 0 && r[2] & bits[2] & !(cpu[2] | apic[2]) == 0 && r[3] & bits[3] & !(
        cpu[3] | apic[3]) == 0;
        let widths = entry.leaf != 0x8000_0008 || r[0] & 0xff <= cpu[0] & 0xff && (r[0] >> 8) & 0xff
            <= (cpu[0] >> 8) & 0xff;
        features && widths
    }
}

/// The feature bits of CPUID leaf `leaf` and subleaf `subleaf` (hv-abi's `policy::feature_bits`).
fn feature_bits(leaf: u32, subleaf: u32) -> (r: [u32; 4])
    ensures
        r == abi::feature_bits(leaf as nat, subleaf as nat),
{
    if leaf == 1 {
        LEAF_1_FEATURES
    } else if leaf == 7 && subleaf == 0 {
        LEAF_7_0_FEATURES
    } else if leaf == 7 {
        LEAF_7_N_FEATURES
    } else if leaf == 0x8000_0001 {
        LEAF_8000_0001_FEATURES
    } else if leaf == 0x8000_0007 {
        LEAF_8000_0007_FEATURES
    } else if leaf == 0x8000_0008 {
        LEAF_8000_0008_FEATURES
    } else {
        [0, 0, 0, 0]
    }
}

/// The feature bits of CPUID leaf `leaf` and subleaf `subleaf` that hv offers a child (hv-spec's
/// `abi::child_features`, the allowlist): hv-abi's `LEAF_*_OFFERED`, so a change to the allowlist
/// reaches the port as it is.
fn offered(leaf: u32, subleaf: u32) -> (r: [u32; 4])
    ensures
        r == abi::child_features(leaf as nat, subleaf as nat),
{
    if leaf == 1 {
        LEAF_1_OFFERED
    } else if leaf == 7 && subleaf == 0 {
        LEAF_7_0_OFFERED
    } else if leaf == 7 && subleaf == 1 {
        LEAF_7_1_OFFERED
    } else if leaf == 7 && subleaf == 2 {
        LEAF_7_2_OFFERED
    } else if leaf == 0x8000_0001 {
        LEAF_8000_0001_OFFERED
    } else if leaf == 0x8000_0007 {
        LEAF_8000_0007_OFFERED
    } else if leaf == 0x8000_0008 {
        LEAF_8000_0008_OFFERED
    } else {
        [0, 0, 0, 0]
    }
}

/// The feature bits of CPUID leaf `leaf` of hv's own local APIC (hv-spec's `abi::apic_features`):
/// hv-abi's `LEAF_1_APIC`, for leaf 1, which a table may set on every host.
fn apic_features(leaf: u32) -> (r: [u32; 4])
    ensures
        r == abi::apic_features(leaf as nat),
{
    if leaf == 1 {
        hv_abi_verus::policy::LEAF_1_APIC
    } else {
        [0, 0, 0, 0]
    }
}

} // verus!
