// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! CPUID. Under hv, the root sees the processor's CPUID minus VMX, with the hypervisor bit hidden,
//! plus hv's discovery leaves (docs/PLAN.md sections 4.3 and 4.8).

use crate::cmdline::Env;
use crate::harness::Harness;
use crate::x86;

/// CPUID.1:ECX: VMX.
const VMX: u32 = 1 << 5;
/// CPUID.1:ECX: a hypervisor runs the processor.
const HYPERVISOR: u32 = 1 << 31;
/// hv's vendor leaf, the first of its discovery leaves (hv-abi's `discovery` module).
const LEAF_VENDOR: u32 = 0x4000_0000;
/// The vendor leaf's EBX, ECX, and EDX: "Nanvix hv", padded with NULs.
const SIGNATURE: [u32; 3] = [
    u32::from_le_bytes(*b"Nanv"),
    u32::from_le_bytes(*b"ix h"),
    u32::from_le_bytes(*b"v\0\0\0"),
];

pub fn run(h: &mut Harness) {
    let features = x86::cpuid(1, 0).ecx;
    h.check_under_hv("the hypervisor bit is hidden", || {
        features & HYPERVISOR == 0
    });
    h.check_under_hv("VMX is hidden", || features & VMX == 0);
    let vendor = x86::cpuid(LEAF_VENDOR, 0);
    let signed = [vendor.ebx, vendor.ecx, vendor.edx] == SIGNATURE;
    if h.env() == Env::Hv {
        h.check("hv's discovery leaves are present", signed);
    } else {
        h.check("hv's discovery leaves are absent", !signed);
    }
}
