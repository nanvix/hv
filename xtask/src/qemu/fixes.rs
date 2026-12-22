// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv.toml's `unsafe_missing_microcode` in the runs that need it: those whose host hides from hv the
//! fixes against speculation vulnerabilities that hv refuses to start without
//! (tests/scenarios/README.md). A scenario's hv.toml sets it only where the scenario itself takes
//! the fixes away.

#[cfg(test)]
mod tests;

use std::arch::x86_64::{__cpuid, CpuidResult};

use anyhow::{Context, Result, anyhow};
use hvloader_core::config;

use super::Accel;

/// CPUID.0's vendors, in EBX, EDX, and ECX, of the processors that hv takes for AMD's.
const AMD: [&[u8]; 2] = [b"AuthenticAMD", b"HygonGenuine"];

/// CPUID.(EAX=7,ECX=0):EDX's IBRS_IBPB, by which hv finds IBPB on Intel's processors.
const IBRS_IBPB: u32 = 1 << 26;

/// CPUID.80000008H:EBX's IBPB, by which hv finds it on AMD's.
const AMD_IBPB: u32 = 1 << 12;

/// Why the CPU that a run under `accel` gives hv hides the fixes, if it does.
pub fn hidden(accel: Accel) -> Option<&'static str> {
    hidden_by(accel, __cpuid)
}

/// As [`hidden`], on a host whose CPUID leaves are `cpuid`'s. KVM shows a guest what the host has,
/// and a hypervisor below the host hides the fixes together, so IBPB, which hv needs on every CPU,
/// stands for them all: on CI's hosted runners, hv lacked it wherever it lacked any.
fn hidden_by(accel: Accel, cpuid: impl Fn(u32) -> CpuidResult) -> Option<&'static str> {
    let first = cpuid(0);
    let vendor = [first.ebx, first.edx, first.ecx].map(u32::to_le_bytes);
    let amd = AMD.contains(&vendor.as_flattened());
    match accel {
        // xtask has TCG's CPU list them.
        Accel::Tcg => None,
        Accel::Whpx => amd.then_some("WHPX hides the fixes on AMD's processors"),
        Accel::Kvm => {
            let ibpb = if amd {
                cpuid(0x8000_0000).eax >= 0x8000_0008 && cpuid(0x8000_0008).ebx & AMD_IBPB != 0
            } else {
                first.eax >= 7 && cpuid(7).edx & IBRS_IBPB != 0
            };
            (!ibpb).then_some("this host's CPU lists no IBPB")
        }
    }
}

/// Sets `unsafe_missing_microcode` in each hv.toml among `files`, an ESP's, that doesn't set it.
/// Returns whether there was one.
pub fn allow(files: &mut [(String, Vec<u8>)]) -> Result<bool> {
    let mut any = false;
    for (path, data) in files {
        if !path.ends_with("/hv.toml") {
            continue;
        }
        let text = str::from_utf8(data).with_context(|| format!("{path} isn't UTF-8"))?;
        let parsed = config::parse(text).map_err(|error| anyhow!("{path}: {error}"))?;
        if parsed.hv.unsafe_missing_microcode {
            continue;
        }
        let mut lines: Vec<&str> = text.lines().collect();
        let table = (lines.iter())
            .position(|line| line.trim() == "[hv]")
            .with_context(|| format!("{path} has no line [hv]"))?;
        lines.insert(table + 1, "unsafe_missing_microcode = true");
        *data = (lines.join("\n") + "\n").into_bytes();
        any = true;
    }
    Ok(any)
}
