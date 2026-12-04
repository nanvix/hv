// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Finding hv through its CPUID discovery leaves (docs/abi.md, "Discovery"). hv shows them only to
//! the root, whose hypervisor bit it keeps clear, so hvdrv reads the vendor leaf directly and
//! checks hv's signature. Without hv, the leaf holds another hypervisor's signature, or whatever the
//! CPU returns for a leaf that it doesn't have.

use core::fmt;

use crate::{
    cpu::{CpuidResult, cpuid},
    hv_abi::discovery::{
        FastPaths, Features, LEAF_FAST_PATHS, LEAF_FEATURES, LEAF_LIMITS, LEAF_MAX,
        LEAF_PRIVILEGES, LEAF_TSC_FREQUENCY, LEAF_VENDOR, LEAF_VERSION, Privileges, SIGNATURE,
    },
};

/// What hv's discovery leaves report.
pub(crate) struct Hv {
    /// The ABI version. Later versions only add to v0's calls (docs/abi.md, "Versioning").
    pub(crate) version: u32,
    pub(crate) features: Features,
    /// The most VPs that a partition can have.
    pub(crate) max_vps: u32,
    /// The width of a child's guest-physical addresses, in bits.
    pub(crate) gpa_width: u32,
    /// The most partitions that hv holds at once, the root's included, or 0 from an hv that
    /// doesn't report it.
    pub(crate) max_partitions: u32,
    /// The TSC's frequency, in Hz.
    pub(crate) tsc_frequency: u64,
    /// The enlightenment fast paths that hv has: none from an hv whose leaves end before theirs.
    pub(crate) fast_paths: FastPaths,
}

/// Why hvdrv found no hv that it can use.
pub(crate) enum Absent {
    /// The vendor leaf doesn't hold hv's signature, but these registers.
    Signature([u32; 3]),
    /// hv's leaves end at this one, before the last that hvdrv reads.
    Leaves(u32),
    /// The root may make only these classes of calls, not every class that hvdrv makes.
    Privileges(Privileges),
}

/// Reads hv's discovery leaves.
pub(crate) fn probe() -> Result<Hv, Absent> {
    decode(cpuid)
}

/// Decodes the discovery leaves that `cpuid` returns.
fn decode(cpuid: impl Fn(u32) -> CpuidResult) -> Result<Hv, Absent> {
    let vendor = cpuid(LEAF_VENDOR);
    let signature = [vendor.ebx, vendor.ecx, vendor.edx];
    if signature != SIGNATURE {
        return Err(Absent::Signature(signature));
    }
    if vendor.eax < LEAF_MAX {
        return Err(Absent::Leaves(vendor.eax));
    }
    let privileges = Privileges(cpuid(LEAF_PRIVILEGES).eax);
    if privileges.0 & Privileges::ROOT.0 != Privileges::ROOT.0 {
        return Err(Absent::Privileges(privileges));
    }
    let limits = cpuid(LEAF_LIMITS);
    let tsc = cpuid(LEAF_TSC_FREQUENCY);
    let fast_paths = if vendor.eax >= LEAF_FAST_PATHS {
        FastPaths(cpuid(LEAF_FAST_PATHS).eax)
    } else {
        FastPaths(0)
    };
    Ok(Hv {
        version: cpuid(LEAF_VERSION).eax,
        features: Features(cpuid(LEAF_FEATURES).eax),
        max_vps: limits.eax,
        gpa_width: limits.ebx,
        max_partitions: limits.ecx,
        tsc_frequency: u64::from(tsc.ebx) << 32 | u64::from(tsc.eax),
        fast_paths,
    })
}

impl fmt::Display for Hv {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "ABI v{}, features {:#x}, up to {} VPs a partition, {}-bit guest addresses, TSC at {} Hz",
            self.version, self.features.0, self.max_vps, self.gpa_width, self.tsc_frequency
        )
    }
}

impl fmt::Display for Absent {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Signature(registers) => {
                let mut text = [0; 12];
                for (bytes, register) in text.chunks_exact_mut(4).zip(registers) {
                    bytes.copy_from_slice(&register.to_le_bytes());
                }
                write!(f, "the hypervisor signature is \"{}\"", text.escape_ascii())
            }
            Self::Leaves(last) => write!(f, "hv's discovery leaves end at {last:#x}"),
            Self::Privileges(privileges) => {
                write!(
                    f,
                    "the root may only make the call classes {:#x}",
                    privileges.0
                )
            }
        }
    }
}

#[cfg(test)]
mod tests;
