// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a child's VPs may hold and see: the register values that hv takes, the MSRs that hv can
//! handle for a child, and the CPUID results that hv accepts and can virtualize.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_partition::ports::vps::CpuidEntry;
#[cfg(verus_only)]
use hv_spec::abi;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::known_register;
#[cfg(verus_only)]
use hv_spec::hypercall::partition::handleable_msrs;
#[cfg(verus_only)]
use hv_spec::hypercall::supported_cpuid;
#[cfg(verus_only)]
use hv_spec::hypercall::vp::cpuid_allowed;
use hv_spec::state::CpuidKey;
use hv_virt::block::ControlBlock;

use super::blocks::Blocks;
#[cfg(verus_only)]
use super::xsave::spec::features_ok;

verus! {

/// The MSRs that hv can handle for a child (hv-abi's `handleable_msrs`), by their bit in a
/// partition's MSR policy word in the directory: the SYSENTER MSRs, IA32_DEBUGCTL (reads),
/// IA32_PAT, IA32_SPEC_CTRL, IA32_XSS, IA32_EFER, the SYSCALL MSRs, the FS and GS bases, the
/// kernel GS base, IA32_TSC_AUX, and IA32_PRED_CMD (IBPB).
pub const HANDLEABLE: [u32; 17] = [
    0x174,
    0x175,
    0x176,
    0x1d9,
    0x277,
    0x48,
    0xda0,
    0xc000_0080,
    0xc000_0081,
    0xc000_0082,
    0xc000_0083,
    0xc000_0084,
    0xc000_0100,
    0xc000_0101,
    0xc000_0102,
    0xc000_0103,
    0x49,
];

/// The policy word of a new child, which holds every MSR that hv can handle (hv-abi's default
/// policy).
pub const ALL: u64 = 0x1_ffff;

/// Whether register `n` of a VP with CPUID table `cpuid` may hold `value` (hv-abi's
/// `value_valid`): the internal activity state, the TSC deadline, and pending event 1 hold only
/// zero, and the other registers the values that `register_value_valid` allows for the table.
pub open spec fn value_valid(
    cpuid: Map<CpuidKey, (nat, nat, nat, nat)>,
    n: nat,
    value: int,
) -> bool {
    if n == abi::reg(name::INTERNAL_ACTIVITY_STATE) || n == abi::reg(name::TSC_DEADLINE) || n
        == abi::reg(name::PENDING_EVENT1) {
        value == 0
    } else {
        abi::register_value_valid(cpuid, n, value)
    }
}

/// Whether register `n` of a VP with CPUID table `cpuid`, whose XSAVE components are `features`,
/// may hold `value`. The values that DispatchVp's `exits::loadable` refuses fail here first, so a
/// dispatch never refuses what a call took.
#[verifier::external_body]
pub fn check<B: ControlBlock, M: Blocks<B>>(
    features: u64,
    n: u32,
    value: u128,
    Ghost(cpuid): Ghost<Map<CpuidKey, (nat, nat, nat, nat)>>,
) -> (ok: bool)
    requires
        features_ok(cpuid, features),
        known_register(n as nat),
    ensures
        ok == value_valid(cpuid, n as nat, value as int),
{
    let v = value as u64;
    if n == name::INTERNAL_ACTIVITY_STATE.0 || n == name::TSC_DEADLINE.0 || n
        == name::PENDING_EVENT1.0 || n == name::XSS.0 {
        value == 0
    } else if n == name::CR8.0 {
        value < 16
    } else if n == name::CR0.0 || n == name::SFMASK.0 || n == name::TSC_AUX.0 {
        value >> 32 == 0
    } else if n == name::CR4.0 {
        value >> 32 == 0 && !crate::exits::mov_to_cr4(v)
    } else if n == name::XFEM.0 {
        let host = M::cpuid(0xd, 0);
        let supported = host[0] as u64 | (host[3] as u64) << 32;
        value >> 64 == 0 && crate::exits::xsetbv(0, v, features, supported).is_some()
    } else if n == name::LSTAR.0 || n == name::CSTAR.0 || n == name::KERNEL_GS_BASE.0 {
        value >> 64 == 0 && (v >> 47 == 0 || v >> 47 == 0x1_ffff)
    } else {
        true
    }
}

/// Whether hv can handle every MSR from `first` to `last`.
#[verifier::external_body]
pub fn handles(first: u32, last: u32) -> (r: bool)
    requires
        first <= last,
    ensures
        r == forall|m: nat| first <= m <= last ==> #[trigger] handleable_msrs().contains(m),
{
    let mut found: u64 = 0;
    let mut k: usize = 0;
    while k < 17 {
        if first <= HANDLEABLE[k] && HANDLEABLE[k] <= last {
            found += 1;
        }
        k += 1;
    }
    found == last as u64 - first as u64 + 1
}

/// The policy word of the MSRs of `ranges`, each from its first MSR to its last: bit `k` for
/// `HANDLEABLE[k]` if a range holds it.
#[verifier::external_body]
pub fn bits(ranges: &[(u32, u32)]) -> u64 {
    let mut bits: u64 = 0;
    let mut k: usize = 0;
    while k < 17 {
        let mut r: usize = 0;
        while r < ranges.len() {
            if ranges[r].0 <= HANDLEABLE[k] && HANDLEABLE[k] <= ranges[r].1 {
                bits |= 1 << k as u64;
            }
            r += 1;
        }
        k += 1;
    }
    bits
}

/// Whether hv accepts CPUID entry `entry` in a child VP's CPUID table.
#[verifier::external_body]
pub fn allowed(entry: CpuidEntry) -> (r: bool)
    ensures
        r == cpuid_allowed(entry@.0, entry@.1),
{
    (0x4000_0000 <= entry.leaf && entry.leaf <= 0x4fff_ffff) || entry.result == [0u32;4]
}

/// What hv can virtualize for CPUID leaf `leaf` and subleaf `subleaf`: EAX, EBX, ECX, and EDX.
#[verifier::external_body]
pub fn supported<B: ControlBlock, M: Blocks<B>>(leaf: u32, subleaf: u32) -> (r: [u32; 4])
    ensures
        supported_cpuid((leaf as nat, subleaf as nat)) == (
            r[0] as nat,
            r[1] as nat,
            r[2] as nat,
            r[3] as nat,
        ),
{
    let _ = (leaf, subleaf);
    [0;4]
}

} // verus!
