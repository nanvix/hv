// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The policy calls' inputs (class 4).
use vstd::prelude::*;

use hv_abi_verus::policy::call_code::*;
use hv_abi_verus::policy::{
    HYPERCALL_POLICY_MAX, MSR_POLICY_MAX, SET_CPUID_MAX, SUPPORTED_CPUID_MAX, cpuid_entry,
};

use super::*;

verus! {

/// The form of policy call `code`, or `None` if no policy call has that code.
pub open spec fn form(code: nat) -> Option<Form> {
    if code == value(GET_SUPPORTED_CPUID) {
        Some(Form::Simple { output: true })
    } else if code == value(SET_VP_CPUID) || code == value(SET_MSR_POLICY) || code == value(
        SET_HYPERCALL_POLICY,
    ) {
        Some(Form::Simple { output: false })
    } else {
        None
    }
}

/// The key of the `CpuidEntry` at `off`: its leaf, and its subleaf if the entry has the
/// subleaf-significant flag.
pub open spec fn cpuid_key(p: Seq<u8>, off: int) -> CpuidKey {
    CpuidKey {
        leaf: le_u32(p, off) as nat,
        subleaf: if le_u32(p, off + 8) & cpuid_entry::SUBLEAF_SIGNIFICANT != 0 {
            Some(le_u32(p, off + 4) as nat)
        } else {
            None
        },
    }
}

/// The result of the `CpuidEntry` at `off`: EAX, EBX, ECX, and EDX.
pub open spec fn cpuid_entry_result(p: Seq<u8>, off: int) -> (nat, nat, nat, nat) {
    (
        le_u32(p, off + 12) as nat,
        le_u32(p, off + 16) as nat,
        le_u32(p, off + 20) as nat,
        le_u32(p, off + 24) as nat,
    )
}

/// The `CpuidEntry` at `off` sets no reserved field or flag, and no subleaf without the
/// subleaf-significant flag.
pub open spec fn cpuid_entry_wf(p: Seq<u8>, off: int) -> bool {
    let flags = le_u32(p, off + 8);
    &&& le_u32(p, off + 28) == 0
    &&& flags & cpuid_entry::RESERVED == 0
    &&& flags & cpuid_entry::SUBLEAF_SIGNIFICANT != 0 || le_u32(p, off + 4) == 0
}

/// The first `n` CPUID entries after a 16-byte header.
pub open spec fn cpuid_entries(p: Seq<u8>, n: nat) -> Map<CpuidKey, (nat, nat, nat, nat)>
    decreases n,
{
    if n == 0 {
        Map::empty()
    } else {
        let off = 16 + 32 * (n - 1);
        cpuid_entries(p, (n - 1) as nat).insert(cpuid_key(p, off), cpuid_entry_result(p, off))
    }
}

/// The MSRs of the first `n` MSR ranges after a 16-byte header, each from its first MSR to its
/// last.
pub open spec fn msr_ranges(p: Seq<u8>, n: nat) -> Set<nat>
    decreases n,
{
    if n == 0 {
        Set::empty()
    } else {
        let off = 16 + 8 * (n - 1);
        msr_ranges(p, (n - 1) as nat).union(
            Set::<nat>::range(le_u32(p, off) as nat, le_u32(p, off + 4) as nat + 1),
        )
    }
}

/// The first `n` TLFS call codes after a 16-byte header, two bytes each.
pub open spec fn tlfs_codes(p: Seq<u8>, n: nat) -> Set<nat>
    decreases n,
{
    if n == 0 {
        Set::empty()
    } else {
        tlfs_codes(p, (n - 1) as nat).insert(le_u16(p, 16 + 2 * (n - 1)) as nat)
    }
}

/// The policy call that the well-formed VMCALL with inputs `i` makes. Two CPUID entries with the
/// same key make the call invalid.
pub open spec fn decode(i: Inputs) -> Hypercall {
    let p = i.page;
    let code = code(i.rcx);
    if code == value(GET_SUPPORTED_CPUID) {
        let count = le_u32(p, 0) as nat;
        if le_u32(p, 4) != 0 || count > SUPPORTED_CPUID_MAX {
            invalid(i)
        } else {
            simple(
                Call::GetSupportedCpuid {
                    queries: Seq::new(
                        count,
                        |k: int| (le_u32(p, 8 + 8 * k) as nat, le_u32(p, 12 + 8 * k) as nat),
                    ),
                },
            )
        }
    } else if code == value(SET_VP_CPUID) {
        let count = le_u32(p, 12) as nat;
        if count > SET_CPUID_MAX || exists|k: int|
            0 <= k < count && !#[trigger] cpuid_entry_wf(p, 16 + 32 * k) || exists|a: int, b: int|
                0 <= a < b < count && #[trigger] cpuid_key(p, 16 + 32 * a) == #[trigger] cpuid_key(
                    p,
                    16 + 32 * b,
                ) {
            invalid(i)
        } else {
            simple(Call::SetVpCpuid { vp: header_vp(p), entries: cpuid_entries(p, count) })
        }
    } else if code == value(SET_MSR_POLICY) {
        let count = le_u32(p, 8) as nat;
        if le_u32(p, 12) != 0 || count > MSR_POLICY_MAX || exists|k: int|
            0 <= k < count && #[trigger] le_u32(p, 16 + 8 * k + 4) < le_u32(p, 16 + 8 * k) {
            invalid(i)
        } else {
            simple(
                Call::SetMsrPolicy { partition: le_u64(p, 0) as nat, msrs: msr_ranges(p, count) },
            )
        }
    } else {
        let count = le_u32(p, 8) as nat;
        if le_u32(p, 12) != 0 || count > HYPERCALL_POLICY_MAX {
            invalid(i)
        } else {
            simple(
                Call::SetHypercallPolicy {
                    partition: le_u64(p, 0) as nat,
                    codes: tlfs_codes(p, count),
                },
            )
        }
    }
}

} // verus!

const _: () = {
    use core::mem::offset_of;
    use hv_abi_verus::policy::{
        CpuidEntry, CpuidQuery, HypercallPolicyHeader, MsrPolicyHeader, MsrRange,
        SupportedCpuidHeader, TlfsCallCode, VpCpuidHeader,
    };

    assert!(offset_of!(SupportedCpuidHeader, reserved) == 4);
    assert!(size_of::<SupportedCpuidHeader>() == 8 && size_of::<CpuidQuery>() == 8);
    assert!(offset_of!(CpuidQuery, subleaf) == 4);
    assert!(offset_of!(VpCpuidHeader, vp) == 8 && offset_of!(VpCpuidHeader, count) == 12);
    assert!(size_of::<VpCpuidHeader>() == 16);
    assert!(offset_of!(CpuidEntry, subleaf) == 4 && offset_of!(CpuidEntry, flags) == 8);
    assert!(offset_of!(CpuidEntry, result) == 12 && offset_of!(CpuidEntry, reserved) == 28);
    assert!(size_of::<CpuidEntry>() == 32);
    assert!(offset_of!(MsrPolicyHeader, count) == 8 && offset_of!(MsrPolicyHeader, reserved) == 12);
    assert!(size_of::<MsrPolicyHeader>() == 16);
    assert!(size_of::<MsrRange>() == 8 && offset_of!(MsrRange, last) == 4);
    assert!(offset_of!(HypercallPolicyHeader, count) == 8);
    assert!(offset_of!(HypercallPolicyHeader, reserved) == 12);
    assert!(size_of::<HypercallPolicyHeader>() == 16 && size_of::<TlfsCallCode>() == 2);
};
