// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the root's CPUID view guarantees, and the bit-level facts behind it.

use vstd::prelude::*;

use super::spec::{
    at_most, ext_topology_count, ext1_edx_hidden, leaf1_ecx_hidden, leaf7_1_edx_hidden,
    leaf7_ebx_hidden, leaf7_ecx_hidden, leaf7_edx_hidden, topology_count, view, xss_visible,
    zeroed,
};
use super::*;

verus! {

/// The root never sees what `spec::view` hides: VMX, SMX, the hypervisor bit, and the features
/// hv can't support or whose MSRs it denies, always; MONITOR and MWAIT where hv hides them; CET
/// where the backend doesn't switch it; the TSC-deadline timer and TSC_ADJUST where the vendor's
/// MSR table denies their MSRs; RDSEED where a CPU's may not be random; and the instructions that
/// the backend doesn't let it execute, with their XSAVE states. AMD's leaves are `lemma_amd`'s.
pub proof fn lemma_hidden(leaf: u32, subleaf: u32, native: Regs, cr4: u64, c: Config)
    ensures
        ({
            let r = view(leaf, subleaf, native, cr4, c);
            &&& zeroed(leaf, subleaf, c) ==> r == Regs { eax: 0, ebx: 0, ecx: 0, edx: 0 }
            &&& leaf == 1 ==> r.ecx & LEAF1_ECX_HIDDEN == 0 && r.edx & DS == 0
            &&& leaf == 1 && c.hide_monitor ==> r.ecx & MONITOR == 0
            &&& leaf == 1 && c.hide_tsc_msrs ==> r.ecx & TSC_DEADLINE == 0
            &&& leaf == 6 ==> r.eax & LEAF6_EAX_HIDDEN == 0 && r.ecx & THREAD_DIRECTOR_CLASSES == 0
                && r.edx == 0
            &&& leaf == 7 && subleaf == 0 ==> {
                &&& r.ebx & LEAF7_EBX_HIDDEN == 0 && r.ecx & LEAF7_ECX_HIDDEN == 0
                &&& r.edx & LEAF7_EDX_HIDDEN == 0
                &&& !c.invpcid ==> r.ebx & INVPCID == 0
                &&& c.hide_tsc_msrs ==> r.ebx & TSC_ADJUST == 0
                &&& c.hide_rdseed ==> r.ebx & RDSEED == 0
                &&& !c.user_wait ==> r.ecx & WAITPKG == 0
                &&& !c.rdtscp ==> r.ecx & RDPID == 0
                &&& c.hide_cet ==> r.ecx & CET_SS == 0 && r.edx & CET_IBT == 0
            }
            &&& leaf == 7 && subleaf == 1 ==> r.eax & LEAF7_1_EAX_HIDDEN == 0 && r.ebx
                & LEAF7_1_EBX_HIDDEN == 0 && r.ecx & LEAF7_1_ECX_HIDDEN == 0 && r.edx
                & LEAF7_1_EDX_HIDDEN == 0
            &&& leaf == 7 && subleaf == 1 && c.hide_cet ==> r.edx & CET_SSS == 0
            &&& leaf == 7 && subleaf == 1 && c.hide_monitor ==> r.edx & MWAIT == 0
            &&& leaf == 0xd && subleaf == 0 ==> r.eax & !XCR0_VISIBLE == 0 && r.edx == 0
            &&& leaf == 0xd && subleaf == 1 ==> r.ecx & !XSS_VISIBLE == 0 && r.edx == 0
            &&& leaf == 0xd && subleaf == 1 && !c.xsaves ==> r.eax & XSAVES == 0 && r.ecx == 0
                && r.edx == 0
            &&& leaf == 0xd && subleaf == 1 && c.hide_cet ==> r.ecx & XSS_CET == 0
            &&& leaf == 0x19 ==> r.ebx & IWKEY_BACKUP == 0
            &&& leaf == 0x8000_0001 && !c.rdtscp ==> r.edx & RDTSCP == 0
        }),
{
    let n = native;
    let monitor = if c.hide_monitor {
        MONITOR
    } else {
        0
    };
    let deadline = if c.hide_tsc_msrs {
        TSC_DEADLINE
    } else {
        0
    };
    lemma_or3_covers(LEAF1_ECX_HIDDEN, monitor, deadline);
    assert(OSXSAVE & LEAF1_ECX_HIDDEN == 0 && OSXSAVE & MONITOR == 0) by (compute);
    assert(OSXSAVE & TSC_DEADLINE == 0) by (compute);
    assert(DS & DS == DS && 0u32 & DS == 0) by (compute);
    assert(LEAF6_EAX_HIDDEN & LEAF6_EAX_HIDDEN == LEAF6_EAX_HIDDEN) by (compute);
    assert(0u32 & LEAF6_EAX_HIDDEN == 0) by (compute);
    assert(THREAD_DIRECTOR_CLASSES & THREAD_DIRECTOR_CLASSES == THREAD_DIRECTOR_CLASSES)
        by (compute);
    assert(0u32 & THREAD_DIRECTOR_CLASSES == 0) by (compute);
    let invpcid = if c.invpcid {
        0
    } else {
        INVPCID
    };
    let adjust = if c.hide_tsc_msrs {
        TSC_ADJUST
    } else {
        0
    };
    let rdseed = if c.hide_rdseed {
        RDSEED
    } else {
        0
    };
    lemma_or_covers(LEAF7_EBX_HIDDEN, invpcid, adjust, rdseed);
    assert(0u32 & LEAF7_EBX_HIDDEN == 0 && 0u32 & INVPCID == 0 && 0u32 & TSC_ADJUST == 0)
        by (compute);
    assert(0u32 & RDSEED == 0) by (compute);
    assert(OSPKE & LEAF7_ECX_HIDDEN == 0 && OSPKE & WAITPKG == 0 && OSPKE & RDPID == 0)
        by (compute);
    assert(OSPKE & CET_SS == 0 && 0u32 & CET_SS == 0) by (compute);
    assert(0u32 & LEAF7_ECX_HIDDEN == 0 && 0u32 & WAITPKG == 0 && 0u32 & RDPID == 0) by (compute);
    lemma_or_covers(
        LEAF7_ECX_HIDDEN,
        if c.user_wait {
            0
        } else {
            WAITPKG
        },
        if c.rdtscp {
            0
        } else {
            RDPID
        },
        if c.hide_cet {
            CET_SS
        } else {
            0
        },
    );
    assert(LEAF7_EDX_HIDDEN & LEAF7_EDX_HIDDEN == LEAF7_EDX_HIDDEN) by (compute);
    assert((LEAF7_EDX_HIDDEN | 0u32) & LEAF7_EDX_HIDDEN == LEAF7_EDX_HIDDEN) by (compute);
    assert((LEAF7_EDX_HIDDEN | CET_IBT) & LEAF7_EDX_HIDDEN == LEAF7_EDX_HIDDEN) by (compute);
    assert((LEAF7_EDX_HIDDEN | CET_IBT) & CET_IBT == CET_IBT) by (compute);
    assert(ARCH_CAPABILITIES & LEAF7_EDX_HIDDEN == 0 && 0u32 & LEAF7_EDX_HIDDEN == 0) by (compute);
    assert(ARCH_CAPABILITIES & CET_IBT == 0 && 0u32 & CET_IBT == 0) by (compute);
    assert(LEAF7_1_EAX_HIDDEN & LEAF7_1_EAX_HIDDEN == LEAF7_1_EAX_HIDDEN) by (compute);
    assert(LEAF7_1_EBX_HIDDEN & LEAF7_1_EBX_HIDDEN == LEAF7_1_EBX_HIDDEN) by (compute);
    assert(LEAF7_1_ECX_HIDDEN & LEAF7_1_ECX_HIDDEN == LEAF7_1_ECX_HIDDEN) by (compute);
    assert(0u32 & LEAF7_1_EAX_HIDDEN == 0 && 0u32 & LEAF7_1_EBX_HIDDEN == 0) by (compute);
    assert(0u32 & LEAF7_1_ECX_HIDDEN == 0 && 0u32 & LEAF7_1_EDX_HIDDEN == 0) by (compute);
    assert(0u32 & CET_SSS == 0 && 0u32 & MWAIT == 0) by (compute);
    lemma_or3_covers(
        LEAF7_1_EDX_HIDDEN,
        if c.hide_cet {
            CET_SSS
        } else {
            0
        },
        if c.hide_monitor {
            MWAIT
        } else {
            0
        },
    );
    assert(0u32 & !XCR0_VISIBLE == 0 && 0u32 & !XSS_VISIBLE == 0) by (compute);
    assert(XSS_VISIBLE & !XSS_VISIBLE == 0 && (XSS_VISIBLE & !XSS_CET) & !XSS_VISIBLE == 0)
        by (compute);
    assert((XSS_VISIBLE & !XSS_CET) & XSS_CET == 0 && 0u32 & XSS_CET == 0) by (compute);
    assert(XSAVES & XSAVES == XSAVES && 0u32 & XSAVES == 0) by (compute);
    assert(IWKEY_BACKUP & IWKEY_BACKUP == IWKEY_BACKUP && 0u32 & IWKEY_BACKUP == 0) by (compute);
    assert(RDTSCP & RDTSCP == RDTSCP && 0u32 & RDTSCP == 0) by (compute);
    lemma_clear_then_set(n.ecx, leaf1_ecx_hidden(c), OSXSAVE, LEAF1_ECX_HIDDEN);
    if c.hide_monitor {
        lemma_clear_then_set(n.ecx, leaf1_ecx_hidden(c), OSXSAVE, MONITOR);
    }
    if c.hide_tsc_msrs {
        lemma_clear_then_set(n.ecx, leaf1_ecx_hidden(c), OSXSAVE, TSC_DEADLINE);
    }
    lemma_clear_then_set(n.edx, DS, 0, DS);
    lemma_clear_then_set(n.eax, LEAF6_EAX_HIDDEN, 0, LEAF6_EAX_HIDDEN);
    lemma_clear_then_set(n.ecx, THREAD_DIRECTOR_CLASSES, 0, THREAD_DIRECTOR_CLASSES);
    lemma_clear_then_set(n.ebx, leaf7_ebx_hidden(c), 0, LEAF7_EBX_HIDDEN);
    if !c.invpcid {
        lemma_clear_then_set(n.ebx, leaf7_ebx_hidden(c), 0, INVPCID);
    }
    if c.hide_tsc_msrs {
        lemma_clear_then_set(n.ebx, leaf7_ebx_hidden(c), 0, TSC_ADJUST);
    }
    if c.hide_rdseed {
        lemma_clear_then_set(n.ebx, leaf7_ebx_hidden(c), 0, RDSEED);
    }
    lemma_clear_then_set(n.ecx, leaf7_ecx_hidden(c), OSPKE, LEAF7_ECX_HIDDEN);
    if !c.user_wait {
        lemma_clear_then_set(n.ecx, leaf7_ecx_hidden(c), OSPKE, WAITPKG);
    }
    if !c.rdtscp {
        lemma_clear_then_set(n.ecx, leaf7_ecx_hidden(c), OSPKE, RDPID);
    }
    lemma_clear_then_set(n.edx, leaf7_edx_hidden(c), ARCH_CAPABILITIES, LEAF7_EDX_HIDDEN);
    if c.hide_cet {
        lemma_clear_then_set(n.ecx, leaf7_ecx_hidden(c), OSPKE, CET_SS);
        lemma_clear_then_set(n.edx, leaf7_edx_hidden(c), ARCH_CAPABILITIES, CET_IBT);
    }
    lemma_clear_then_set(n.eax, LEAF7_1_EAX_HIDDEN, 0, LEAF7_1_EAX_HIDDEN);
    lemma_clear_then_set(n.ebx, LEAF7_1_EBX_HIDDEN, 0, LEAF7_1_EBX_HIDDEN);
    lemma_clear_then_set(n.ecx, LEAF7_1_ECX_HIDDEN, 0, LEAF7_1_ECX_HIDDEN);
    lemma_clear_then_set(n.edx, leaf7_1_edx_hidden(c), 0, LEAF7_1_EDX_HIDDEN);
    if c.hide_cet {
        lemma_clear_then_set(n.edx, leaf7_1_edx_hidden(c), 0, CET_SSS);
    }
    if c.hide_monitor {
        lemma_clear_then_set(n.edx, leaf7_1_edx_hidden(c), 0, MWAIT);
    }
    lemma_keep(n.eax, XCR0_VISIBLE);
    lemma_keep_avoids(n.ecx, xss_visible(c), !XSS_VISIBLE);
    if c.hide_cet {
        lemma_keep_avoids(n.ecx, xss_visible(c), XSS_CET);
    }
    lemma_clear_then_set(n.eax, XSAVES, 0, XSAVES);
    lemma_clear_then_set(n.ebx, IWKEY_BACKUP, 0, IWKEY_BACKUP);
    if !c.rdtscp {
        lemma_clear_then_set(n.edx, ext1_edx_hidden(c), 0, RDTSCP);
    }
}

/// The root sees no feature that the CPU lacks, except IA32_ARCH_CAPABILITIES, which hv
/// emulates, and OSXSAVE and OSPKE, which mirror the root's CR4: in the leaves that hv changes,
/// besides the counts of the topology leaves and of leaf 0AH (`lemma_counters`), every bit the view
/// sets, the CPU sets too.
pub proof fn lemma_no_new_features(leaf: u32, subleaf: u32, native: Regs, cr4: u64, c: Config)
    ensures
        ({
            let r = view(leaf, subleaf, native, cr4, c);
            let n = native;
            &&& leaf == 1 ==> r.ecx & !(n.ecx | OSXSAVE) == 0 && r.edx & !n.edx == 0
            &&& leaf == 6 ==> r.eax & !n.eax == 0 && r.ecx & !n.ecx == 0 && r.edx & !n.edx == 0
            &&& leaf == 7 && subleaf == 0 ==> {
                &&& r.ebx & !n.ebx == 0
                &&& r.ecx & !(n.ecx | OSPKE) == 0
                &&& r.edx & !(n.edx | ARCH_CAPABILITIES) == 0
            }
            &&& leaf == 7 && subleaf == 1 ==> r.eax & !n.eax == 0 && r.ebx & !n.ebx == 0 && r.ecx
                & !n.ecx == 0 && r.edx & !n.edx == 0
            &&& leaf == 0xd && subleaf <= 1 ==> r.eax & !n.eax == 0 && r.ecx & !n.ecx == 0 && r.edx
                & !n.edx == 0
            &&& leaf == 0x19 ==> r.ebx & !n.ebx == 0
            &&& leaf == 0x8000_0001 ==> r.ecx & !n.ecx == 0 && r.edx & !n.edx == 0
        }),
{
    let n = native;
    lemma_within(n.ecx, leaf1_ecx_hidden(c), OSXSAVE);
    lemma_within(n.edx, DS, 0);
    lemma_within(n.eax, LEAF6_EAX_HIDDEN, 0);
    lemma_within(n.ecx, THREAD_DIRECTOR_CLASSES, 0);
    lemma_within(n.ebx, leaf7_ebx_hidden(c), 0);
    lemma_within(n.ecx, leaf7_ecx_hidden(c), OSPKE);
    lemma_within(n.edx, leaf7_edx_hidden(c), ARCH_CAPABILITIES);
    lemma_within(n.eax, LEAF7_1_EAX_HIDDEN, 0);
    lemma_within(n.ebx, LEAF7_1_EBX_HIDDEN, 0);
    lemma_within(n.ecx, LEAF7_1_ECX_HIDDEN, 0);
    lemma_within(n.edx, leaf7_1_edx_hidden(c), 0);
    lemma_keep(n.eax, XCR0_VISIBLE);
    lemma_within(n.eax, XSAVES, 0);
    lemma_keep(n.ecx, xss_visible(c));
    lemma_within(n.ebx, IWKEY_BACKUP, 0);
    lemma_within(n.ecx, EXT1_ECX_HIDDEN, 0);
    lemma_within(n.edx, ext1_edx_hidden(c), 0);
    lemma_within_self(n.eax);
    lemma_within_self(n.ebx);
    lemma_within_self(n.ecx);
    lemma_within_self(n.edx);
}

/// Performance monitoring: of leaf 0AH, the root sees the CPU's version, its counts of general and
/// of fixed counters, and its bitmap of fixed counters, each cut to what the root's MSR policy
/// serves, and the rest as the CPU has it: the counters' widths, the events, and whether AnyThread
/// is deprecated.
pub proof fn lemma_counters(leaf: u32, subleaf: u32, native: Regs, cr4: u64, c: Config)
    requires
        leaf == 0xa,
    ensures
        ({
            let r = view(leaf, subleaf, native, cr4, c);
            let n = native;
            &&& r.eax & 0xff == at_most(n.eax & 0xff, PMU_VERSION)
            &&& (r.eax >> 8) & 0xff == at_most((n.eax >> 8) & 0xff, PMU_GENERAL)
            &&& r.eax >> 16 == n.eax >> 16 && r.ebx == n.ebx
            &&& r.ecx == n.ecx & PMU_FIXED_MASK
            &&& r.edx & 0x1f == at_most(n.edx & 0x1f, PMU_FIXED)
            &&& r.edx >> 5 == n.edx >> 5
        }),
{
    let n = native;
    let general = at_most((n.eax >> 8) & 0xff, PMU_GENERAL);
    lemma_low_bytes(n.eax, general, at_most(n.eax & 0xff, PMU_VERSION));
    lemma_low_bits(n.edx, at_most(n.edx & 0x1f, PMU_FIXED));
}

/// AMD's leaves: the root sees none of the bits that `spec::view` hides there, and no bit that
/// the CPU doesn't set. On Intel's processors, which leave those bits clear, nothing changes.
pub proof fn lemma_amd(leaf: u32, subleaf: u32, native: Regs, cr4: u64, c: Config)
    ensures
        ({
            let r = view(leaf, subleaf, native, cr4, c);
            let n = native;
            &&& leaf == 0x8000_0001 ==> r.ecx & EXT1_ECX_HIDDEN == 0
            &&& leaf == 0x8000_0007 ==> {
                &&& r.ebx & EXT7_EBX_HIDDEN == 0 && r.ebx & !n.ebx == 0
                &&& r.edx & EXT7_EDX_HIDDEN == 0 && r.edx & !n.edx == 0
            }
            &&& leaf == 0x8000_0008 ==> r.ebx & EXT8_EBX_HIDDEN == 0 && r.ebx & !n.ebx == 0
            &&& leaf == 0x8000_0021 ==> {
                &&& r.eax & EXT21_EAX_HIDDEN == 0 && r.eax & !n.eax == 0
                &&& r.ecx & EXT21_ECX_HIDDEN == 0 && r.ecx & !n.ecx == 0
            }
            &&& leaf == 0x8000_0022 ==> {
                &&& r.eax & EXT22_EAX_HIDDEN == 0 && r.eax & !n.eax == 0
                &&& r.ebx & !EXT22_EBX_VISIBLE == 0 && r.ebx & !n.ebx == 0
                &&& r.ecx == 0
            }
        }),
{
    let n = native;
    assert(EXT1_ECX_HIDDEN & EXT1_ECX_HIDDEN == EXT1_ECX_HIDDEN && 0u32 & EXT1_ECX_HIDDEN == 0)
        by (compute);
    assert(EXT7_EBX_HIDDEN & EXT7_EBX_HIDDEN == EXT7_EBX_HIDDEN && 0u32 & EXT7_EBX_HIDDEN == 0)
        by (compute);
    assert(EXT7_EDX_HIDDEN & EXT7_EDX_HIDDEN == EXT7_EDX_HIDDEN && 0u32 & EXT7_EDX_HIDDEN == 0)
        by (compute);
    assert(EXT8_EBX_HIDDEN & EXT8_EBX_HIDDEN == EXT8_EBX_HIDDEN && 0u32 & EXT8_EBX_HIDDEN == 0)
        by (compute);
    assert(EXT21_EAX_HIDDEN & EXT21_EAX_HIDDEN == EXT21_EAX_HIDDEN && 0u32 & EXT21_EAX_HIDDEN == 0)
        by (compute);
    assert(EXT21_ECX_HIDDEN & EXT21_ECX_HIDDEN == EXT21_ECX_HIDDEN && 0u32 & EXT21_ECX_HIDDEN == 0)
        by (compute);
    assert(EXT22_EAX_HIDDEN & EXT22_EAX_HIDDEN == EXT22_EAX_HIDDEN && 0u32 & EXT22_EAX_HIDDEN == 0)
        by (compute);
    lemma_clear_then_set(n.ecx, EXT1_ECX_HIDDEN, 0, EXT1_ECX_HIDDEN);
    lemma_clear_then_set(n.ebx, EXT7_EBX_HIDDEN, 0, EXT7_EBX_HIDDEN);
    lemma_within(n.ebx, EXT7_EBX_HIDDEN, 0);
    lemma_clear_then_set(n.edx, EXT7_EDX_HIDDEN, 0, EXT7_EDX_HIDDEN);
    lemma_within(n.edx, EXT7_EDX_HIDDEN, 0);
    lemma_clear_then_set(n.ebx, EXT8_EBX_HIDDEN, 0, EXT8_EBX_HIDDEN);
    lemma_within(n.ebx, EXT8_EBX_HIDDEN, 0);
    lemma_clear_then_set(n.eax, EXT21_EAX_HIDDEN, 0, EXT21_EAX_HIDDEN);
    lemma_within(n.eax, EXT21_EAX_HIDDEN, 0);
    lemma_clear_then_set(n.ecx, EXT21_ECX_HIDDEN, 0, EXT21_ECX_HIDDEN);
    lemma_within(n.ecx, EXT21_ECX_HIDDEN, 0);
    lemma_clear_then_set(n.eax, EXT22_EAX_HIDDEN, 0, EXT22_EAX_HIDDEN);
    lemma_within(n.eax, EXT22_EAX_HIDDEN, 0);
    lemma_keep(n.ebx, EXT22_EBX_VISIBLE);
}

/// The root sees no more physical-address bits than its identity tables map, where `c` caps them,
/// and never more than the CPU has. The linear and the guest-physical widths beside them stay.
pub proof fn lemma_address_sizes(subleaf: u32, native: Regs, cr4: u64, c: Config)
    ensures
        ({
            let r = view(0x8000_0008, subleaf, native, cr4, c);
            &&& c.cap_addresses ==> r.eax & 0xff <= ADDRESS_BITS
            &&& r.eax & 0xff <= native.eax & 0xff
            &&& r.eax >> 8 == native.eax >> 8
        }),
{
    let eax = native.eax;
    assert((eax & !0xffu32 | 48) & 0xff == 48 && (eax & !0xffu32 | 48) >> 8 == eax >> 8)
        by (bit_vector);
}

/// The topology leaves keep the CPU's x2APIC ID, level, and APIC-ID shift, so the root decodes
/// its physical APIC IDs as on bare metal: only the count of logical processors may change. AMD's
/// extended topology leaf 8000_0026H also keeps the rest of its EBX, its core's type and power
/// ranking.
pub proof fn lemma_topology(leaf: u32, subleaf: u32, native: Regs, cr4: u64, c: Config)
    requires
        leaf == 0xb || leaf == 0x1f || leaf == 0x8000_0026,
    ensures
        ({
            let r = view(leaf, subleaf, native, cr4, c);
            &&& r.eax == native.eax && r.ecx == native.ecx && r.edx == native.edx
            &&& r.ebx >> 16 == native.ebx >> 16
        }),
{
    lemma_count(native.ebx, topology_count(c, (native.ecx >> 8) & 0xff) as u32);
    lemma_count(native.ebx, ext_topology_count(c, (native.ecx >> 8) & 0xff) as u32);
}

/// The hypervisor range is the leaves whose top four bits are 4.
#[verifier::bit_vector]
pub(super) proof fn lemma_hypervisor_leaf(leaf: u32)
    ensures
        (leaf >> 28 == 4) == (0x4000_0000 <= leaf && leaf < 0x5000_0000),
{
}

/// Clearing `hidden` from `x` and then setting or clearing `mask` leaves the bits of `keep`
/// clear, if `hidden` covers them and `mask` avoids them.
#[verifier::bit_vector]
proof fn lemma_clear_then_set(x: u32, hidden: u32, mask: u32, keep: u32)
    requires
        hidden & keep == keep,
        mask & keep == 0,
    ensures
        (x & !hidden) & keep == 0,
        ((x & !hidden) | mask) & keep == 0,
        ((x & !hidden) & !mask) & keep == 0,
{
}

/// Each operand of an OR of three masks is within it.
#[verifier::bit_vector]
proof fn lemma_or3_covers(a: u32, b: u32, c: u32)
    ensures
        (a | b | c) & a == a,
        (a | b | c) & b == b,
        (a | b | c) & c == c,
{
}

/// Each operand of an OR of four masks is within it.
#[verifier::bit_vector]
proof fn lemma_or_covers(a: u32, b: u32, c: u32, d: u32)
    ensures
        (a | b | c | d) & a == a,
        (a | b | c | d) & b == b,
        (a | b | c | d) & c == c,
        (a | b | c | d) & d == d,
{
}

/// Keeping only the bits of `keep` in `x` sets none of `avoid`'s, if `keep` avoids them.
#[verifier::bit_vector]
proof fn lemma_keep_avoids(x: u32, keep: u32, avoid: u32)
    requires
        keep & avoid == 0,
    ensures
        (x & keep) & avoid == 0,
{
}

/// Clearing `hidden` from `x` and then setting or clearing `mask` sets no bit outside `x` and
/// `mask`.
#[verifier::bit_vector]
proof fn lemma_within(x: u32, hidden: u32, mask: u32)
    ensures
        (x & !hidden) & !x == 0,
        ((x & !hidden) | mask) & !(x | mask) == 0,
        ((x & !hidden) & !mask) & !(x | mask) == 0,
{
}

/// Keeping only the bits of `keep` in `x` sets none outside either.
#[verifier::bit_vector]
proof fn lemma_keep(x: u32, keep: u32)
    ensures
        (x & keep) & !keep == 0,
        (x & keep) & !x == 0,
{
}

#[verifier::bit_vector]
proof fn lemma_within_self(x: u32)
    ensures
        x & !x == 0,
        0u32 & !x == 0,
{
}

/// Replacing the low two bytes of `x` with `high` and `low` keeps its high 16 bits.
#[verifier::bit_vector]
proof fn lemma_low_bytes(x: u32, high: u32, low: u32)
    requires
        high <= 0xff,
        low <= 0xff,
    ensures
        ((x & 0xffff_0000) | (high << 8) | low) & 0xff == low,
        (((x & 0xffff_0000) | (high << 8) | low) >> 8) & 0xff == high,
        ((x & 0xffff_0000) | (high << 8) | low) >> 16 == x >> 16,
{
}

/// Replacing the low five bits of `x` with `low` keeps the others.
#[verifier::bit_vector]
proof fn lemma_low_bits(x: u32, low: u32)
    requires
        low <= 0x1f,
    ensures
        ((x & !0x1f) | low) & 0x1f == low,
        ((x & !0x1f) | low) >> 5 == x >> 5,
{
}

/// Replacing the low 16 bits of `ebx` with a 16-bit count keeps its high 16 bits.
#[verifier::bit_vector]
proof fn lemma_count(ebx: u32, count: u32)
    requires
        count < 0x1_0000,
    ensures
        ((ebx & 0xffff_0000) | count) >> 16 == ebx >> 16,
{
}

} // verus!
