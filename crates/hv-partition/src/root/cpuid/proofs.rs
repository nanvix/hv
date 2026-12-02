// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the root's CPUID view guarantees, and the bit-level facts behind it.

use vstd::prelude::*;

use super::spec::{
    leaf1_ecx_hidden, leaf7_ebx_hidden, leaf7_ecx_hidden, topology_count, view, zeroed,
};
use super::*;

verus! {

/// The root never sees what `spec::view` hides: VMX, SMX, the hypervisor bit, and the features
/// hv can't support, always; MONITOR and MWAIT where hv hides them; and the instructions that the
/// backend doesn't let it execute.
pub proof fn lemma_hidden(leaf: u32, subleaf: u32, native: Regs, cr4: u64, c: Config)
    ensures
        ({
            let r = view(leaf, subleaf, native, cr4, c);
            &&& zeroed(leaf, subleaf, c) ==> r == Regs { eax: 0, ebx: 0, ecx: 0, edx: 0 }
            &&& leaf == 1 ==> r.ecx & LEAF1_ECX_HIDDEN == 0 && r.edx & DS == 0
            &&& leaf == 1 && c.hide_monitor ==> r.ecx & MONITOR == 0
            &&& leaf == 7 && subleaf == 0 ==> {
                &&& r.ebx & LEAF7_EBX_HIDDEN == 0 && r.ecx & SGX_LC == 0 && r.edx & PCONFIG == 0
                &&& !c.invpcid ==> r.ebx & INVPCID == 0
                &&& !c.user_wait ==> r.ecx & WAITPKG == 0
                &&& !c.rdtscp ==> r.ecx & RDPID == 0
            }
            &&& leaf == 7 && subleaf == 1 ==> r.eax & FRED == 0
            &&& leaf == 0xd && subleaf == 1 ==> r.ecx & XSS_PT == 0
            &&& leaf == 0xd && subleaf == 1 && !c.xsaves ==> r.eax & XSAVES == 0 && r.ecx == 0
                && r.edx == 0
            &&& leaf == 0x8000_0001 && !c.rdtscp ==> r.edx & RDTSCP == 0
        }),
{
    let n = native;
    assert(LEAF1_ECX_HIDDEN & LEAF1_ECX_HIDDEN == LEAF1_ECX_HIDDEN) by (compute);
    assert((LEAF1_ECX_HIDDEN | MONITOR) & LEAF1_ECX_HIDDEN == LEAF1_ECX_HIDDEN) by (compute);
    assert((LEAF1_ECX_HIDDEN | MONITOR) & MONITOR == MONITOR) by (compute);
    assert(OSXSAVE & LEAF1_ECX_HIDDEN == 0 && OSXSAVE & MONITOR == 0) by (compute);
    assert(DS & DS == DS && 0u32 & DS == 0) by (compute);
    assert(LEAF7_EBX_HIDDEN & LEAF7_EBX_HIDDEN == LEAF7_EBX_HIDDEN) by (compute);
    assert((LEAF7_EBX_HIDDEN | INVPCID) & LEAF7_EBX_HIDDEN == LEAF7_EBX_HIDDEN) by (compute);
    assert((LEAF7_EBX_HIDDEN | INVPCID) & INVPCID == INVPCID && 0u32 & INVPCID == 0) by (compute);
    assert(0u32 & LEAF7_EBX_HIDDEN == 0) by (compute);
    assert(OSPKE & SGX_LC == 0 && OSPKE & WAITPKG == 0 && OSPKE & RDPID == 0) by (compute);
    lemma_or_covers(
        SGX_LC,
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
    );
    assert(PCONFIG & PCONFIG == PCONFIG && ARCH_CAPABILITIES & PCONFIG == 0) by (compute);
    assert(FRED & FRED == FRED && 0u32 & FRED == 0) by (compute);
    assert(XSS_PT & XSS_PT == XSS_PT && 0u32 & XSS_PT == 0) by (compute);
    assert(XSAVES & XSAVES == XSAVES && 0u32 & XSAVES == 0) by (compute);
    assert(RDTSCP & RDTSCP == RDTSCP && 0u32 & RDTSCP == 0) by (compute);
    lemma_clear_then_set(n.ecx, leaf1_ecx_hidden(c), OSXSAVE, LEAF1_ECX_HIDDEN);
    if c.hide_monitor {
        lemma_clear_then_set(n.ecx, leaf1_ecx_hidden(c), OSXSAVE, MONITOR);
    }
    lemma_clear_then_set(n.edx, DS, 0, DS);
    lemma_clear_then_set(n.ebx, leaf7_ebx_hidden(c), 0, LEAF7_EBX_HIDDEN);
    if !c.invpcid {
        lemma_clear_then_set(n.ebx, leaf7_ebx_hidden(c), 0, INVPCID);
    }
    lemma_clear_then_set(n.ecx, leaf7_ecx_hidden(c), OSPKE, SGX_LC);
    if !c.user_wait {
        lemma_clear_then_set(n.ecx, leaf7_ecx_hidden(c), OSPKE, WAITPKG);
    }
    if !c.rdtscp {
        lemma_clear_then_set(n.ecx, leaf7_ecx_hidden(c), OSPKE, RDPID);
    }
    lemma_clear_then_set(n.edx, PCONFIG, ARCH_CAPABILITIES, PCONFIG);
    lemma_clear_then_set(n.eax, FRED, 0, FRED);
    lemma_clear_then_set(n.ecx, XSS_PT, 0, XSS_PT);
    lemma_clear_then_set(n.eax, XSAVES, 0, XSAVES);
    lemma_clear_then_set(n.edx, RDTSCP, 0, RDTSCP);
}

/// The root sees no feature that the CPU lacks, except IA32_ARCH_CAPABILITIES, which hv
/// emulates, and OSXSAVE and OSPKE, which mirror the root's CR4: in the leaves that hv changes,
/// besides the topology counts, every bit the view sets, the CPU sets too.
pub proof fn lemma_no_new_features(leaf: u32, subleaf: u32, native: Regs, cr4: u64, c: Config)
    ensures
        ({
            let r = view(leaf, subleaf, native, cr4, c);
            let n = native;
            &&& leaf == 1 ==> r.ecx & !(n.ecx | OSXSAVE) == 0 && r.edx & !n.edx == 0
            &&& leaf == 7 && subleaf == 0 ==> {
                &&& r.ebx & !n.ebx == 0
                &&& r.ecx & !(n.ecx | OSPKE) == 0
                &&& r.edx & !(n.edx | ARCH_CAPABILITIES) == 0
            }
            &&& leaf == 7 && subleaf == 1 ==> r.eax & !n.eax == 0
            &&& leaf == 0xd && subleaf == 1 ==> r.eax & !n.eax == 0 && r.ecx & !n.ecx == 0 && r.edx
                & !n.edx == 0
            &&& leaf == 0x8000_0001 ==> r.edx & !n.edx == 0
        }),
{
    let n = native;
    lemma_within(n.ecx, leaf1_ecx_hidden(c), OSXSAVE);
    lemma_within(n.edx, DS, 0);
    lemma_within(n.ebx, leaf7_ebx_hidden(c), 0);
    lemma_within(n.ecx, leaf7_ecx_hidden(c), OSPKE);
    lemma_within(n.edx, PCONFIG, ARCH_CAPABILITIES);
    lemma_within(n.eax, FRED, 0);
    lemma_within(n.eax, XSAVES, 0);
    lemma_within(n.ecx, XSS_PT, 0);
    lemma_within(n.edx, RDTSCP, 0);
    lemma_within_self(n.eax);
    lemma_within_self(n.ecx);
    lemma_within_self(n.edx);
}

/// The topology leaves keep the CPU's x2APIC ID, level, and APIC-ID shift, so the root decodes
/// its physical APIC IDs as on bare metal: only the count of logical processors may change.
pub proof fn lemma_topology(leaf: u32, subleaf: u32, native: Regs, cr4: u64, c: Config)
    requires
        leaf == 0xb || leaf == 0x1f,
    ensures
        ({
            let r = view(leaf, subleaf, native, cr4, c);
            &&& r.eax == native.eax && r.ecx == native.ecx && r.edx == native.edx
            &&& r.ebx >> 16 == native.ebx >> 16
        }),
{
    lemma_count(native.ebx, topology_count(c, (native.ecx >> 8) & 0xff) as u32);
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
proof fn lemma_or_covers(a: u32, b: u32, c: u32)
    ensures
        (a | b | c) & a == a,
        (a | b | c) & b == b,
        (a | b | c) & c == c,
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

#[verifier::bit_vector]
proof fn lemma_within_self(x: u32)
    ensures
        x & !x == 0,
        0u32 & !x == 0,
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
