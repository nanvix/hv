// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about a guest's CR0, CR4, and XCR0 writes under SVM: where the APM decides, they fault
//! exactly where the SDM's rules say, and XSETBV does wherever the processor's state components are
//! the APM's; a decided MOV to CR0 writes its source with ET set; writes that change only CR0's
//! bits 3:0, as LMSW and CLTS do, need no flush; and Linux's flush of global pages through CR4.PGE
//! is decided.

use vstd::prelude::*;

use super::*;
use crate::bits::*;
use crate::cr::{Cr4Features, CrState, cr0_after_mov, cr4_supported};
use crate::svm::caps::*;

verus! {

/// Where the APM decides whether a MOV to CR0 faults, it faults exactly where the SDM's rules say
/// (`cr::mov_to_cr0_faults`).
pub proof fn lemma_cr0_as_sdm(s: CrState, value: u64)
    ensures
        mov_to_cr0_faults(s, value) matches Some(b) ==> b == crate::cr::mov_to_cr0_faults(s, value),
{
}

/// Where the APM decides whether a MOV to CR4 faults, on a processor that supports the CR4 bits
/// that features `f` make available, it faults exactly where the SDM's rules say
/// (`cr::mov_to_cr4_faults`).
pub proof fn lemma_cr4_as_sdm(caps: SvmCaps, f: Cr4Features, s: CrState, value: u64)
    requires
        caps.cr4_supported == cr4_supported(f),
    ensures
        mov_to_cr4_faults(caps, s, value) matches Some(b) ==> b == crate::cr::mov_to_cr4_faults(
            f,
            s,
            value,
        ),
{
}

/// A MOV to CR0 that the APM decides doesn't fault writes its source to CR0 with ET (bit 4) set,
/// whatever the processor does with CR0's reserved bits.
pub proof fn lemma_cr0_decided(s: CrState, value: u64)
    requires
        mov_to_cr0_faults(s, value) == Some(false),
    ensures
        cr0_after_mov(value) == value | 0x10,
{
    assert((value & 0xe005_003fu64) | 0x10u64 == value | 0x10u64) by (bit_vector)
        requires
            value & !0xe005_003fu64 == 0,
    ;
}

/// A write that changes only CR0's bits 3:0, PE, MP, EM, and TS, as LMSW and CLTS do, doesn't
/// invalidate the TLB, and a VMM that completes it needn't flush.
pub proof fn lemma_low_cr0_no_flush(cr0: u64, new_cr0: u64, cr4: u64)
    requires
        (cr0 ^ new_cr0) & !0xfu64 == 0,
    ensures
        !flushes_all(cr0, new_cr0, cr4, cr4),
        !vmm_must_flush(cr0, new_cr0, cr4, cr4),
{
    assert(cr0 & (1u64 << 31u64) != 0 <==> new_cr0 & (1u64 << 31u64) != 0) by (bit_vector)
        requires
            (cr0 ^ new_cr0) & !0xfu64 == 0,
    ;
    assert((cr0 ^ new_cr0) & 0xe001_0000u64 == 0) by (bit_vector)
        requires
            (cr0 ^ new_cr0) & !0xfu64 == 0,
    ;
    assert((cr4 ^ cr4) & 0xb0u64 == 0) by (bit_vector);
}

/// CLTS changes only CR0.TS, so it doesn't invalidate the TLB, and a VMM that completes it needn't
/// flush.
pub proof fn lemma_clts_no_flush(cr0: u64, cr4: u64)
    ensures
        !flushes_all(cr0, clts_cr0(cr0), cr4, cr4),
        !vmm_must_flush(cr0, clts_cr0(cr0), cr4, cr4),
{
    assert((cr0 ^ (cr0 & !0x8u64)) & !0xfu64 == 0) by (bit_vector);
    lemma_low_cr0_no_flush(cr0, clts_cr0(cr0), cr4);
}

/// Where the processor's XCR0 state components are among those that the APM defines, XSETBV
/// faults exactly where the SDM's rules say (`cr::xsetbv_faults`). The APM's pattern of bits 7:5
/// and 2:0 is the SDM's conditions on x87, SSE, YMM, and AVX-512's state, and its MBZ bits include
/// MPX's and AMX's, whose SDM conditions then can't hold.
pub proof fn lemma_xsetbv_as_sdm(ecx: u32, value: u64, supported: u64)
    requires
        supported & !XCR0_DEFINED == 0,
    ensures
        xsetbv_faults(ecx, value, supported) == crate::cr::xsetbv_faults(ecx, value, supported),
{
    assert(supported & 0x4000_0000_0000_02e7u64 == supported) by (bit_vector)
        requires
            supported & !0x4000_0000_0000_02e7u64 == 0,
    ;
    assert(mask(7, 5) == (u64::MAX >> 56u64) & (u64::MAX << 5u64));
    assert((u64::MAX >> 56u64) & (u64::MAX << 5u64) == 0xe0u64) by (bit_vector);
    let avx512 = (value & 0xe0u64) >> 5u64;
    assert(bits(value, 7, 5) == avx512);
    assert(value & !supported == 0 ==> value & (1u64 << 3u64) == 0 && value & (1u64 << 4u64) == 0
        && value & (1u64 << 17u64) == 0 && value & (1u64 << 18u64) == 0) by (bit_vector)
        requires
            supported & !0x4000_0000_0000_02e7u64 == 0,
    ;
    assert((value & 0xe7u64 != 0x1 && value & 0xe7u64 != 0x3 && value & 0xe7u64 != 0x7 && value
        & 0xe7u64 != 0xe7) == (value & (1u64 << 0u64) == 0 || value & (1u64 << 2u64) != 0 && value
        & (1u64 << 1u64) == 0 || avx512 != 0 && (avx512 != 7 || value & (1u64 << 2u64) == 0 || value
        & (1u64 << 1u64) == 0))) by (bit_vector)
        requires
            avx512 == (value & 0xe0u64) >> 5u64,
    ;
}

/// XCR0 values that Linux sets pass XSETBV's checks on AMD processors that support them: x87, SSE,
/// and AVX on Zen 2; with PKRU on Zen 3; and with AVX-512's state on Zen 4. AVX without SSE, part
/// of AVX-512's state, MPX's bits, and an XCR other than XCR0 fault.
pub proof fn lemma_xcr0_examples()
    ensures
        !xsetbv_faults(0, 0x7, 0x7),
        !xsetbv_faults(0, 0x207, 0x207),
        !xsetbv_faults(0, 0x2e7, 0x2e7),
        xsetbv_faults(0, 0x5, 0x7),
        xsetbv_faults(0, 0x27, 0x2e7),
        xsetbv_faults(0, 0x1f, 0x2e7),
        xsetbv_faults(1, 0x7, 0x7),
{
    assert(!xsetbv_faults(0, 0x7, 0x7)) by (compute);
    assert(!xsetbv_faults(0, 0x207, 0x207)) by (compute);
    assert(!xsetbv_faults(0, 0x2e7, 0x2e7)) by (compute);
    assert(xsetbv_faults(0, 0x5, 0x7)) by (compute);
    assert(xsetbv_faults(0, 0x27, 0x2e7)) by (compute);
    assert(xsetbv_faults(0, 0x1f, 0x2e7)) by (compute);
}

/// Linux's flush of global pages, two MOVs to CR4 in 64-bit mode that clear and set PGE again
/// with PCIDE set, doesn't fault, whatever PCID CR3 holds, and each write invalidates the whole
/// TLB. Linux's CR4 there, on a processor such as Zen 3, sets PSE, PAE, MCE, PGE, OSFXSR,
/// OSXMMEXCPT, UMIP, FSGSBASE, PCIDE, OSXSAVE, SMEP, SMAP, and PKE.
pub proof fn lemma_linux_pge_toggle(caps: SvmCaps, s: CrState)
    requires
        caps.cr4_supported & 0x77_0ef0 == 0x77_0ef0,
        s.cr4 == 0x77_0ef0,
        s.efer == 0xd01,
    ensures
        mov_to_cr4_faults(caps, s, 0x77_0e70) == Some(false),
        mov_to_cr4_faults(caps, CrState { cr4: 0x77_0e70, ..s }, 0x77_0ef0) == Some(false),
        flushes_all(s.cr0, s.cr0, 0x77_0ef0, 0x77_0e70),
        flushes_all(s.cr0, s.cr0, 0x77_0e70, 0x77_0ef0),
{
    let supported = caps.cr4_supported;
    assert(0x77_0e70u64 & !supported == 0 && 0x77_0ef0u64 & !supported == 0) by (bit_vector)
        requires
            supported & 0x77_0ef0u64 == 0x77_0ef0u64,
    ;
    assert(bit(0xd01, 10)) by (compute);
    assert(bit(0x77_0e70, 5) && bit(0x77_0ef0, 5)) by (compute);
    assert(bit(0x77_0e70, 17) && bit(0x77_0ef0, 17)) by (compute);
    assert(!bit(0x77_0e70, 23) && !bit(0x77_0ef0, 23)) by (compute);
    assert(!bit(0x77_0e70, 12) && !bit(0x77_0ef0, 12)) by (compute);
    assert((0x77_0ef0u64 ^ 0x77_0e70u64) & 0xb0 != 0) by (compute);
    assert((0x77_0e70u64 ^ 0x77_0ef0u64) & 0xb0 != 0) by (compute);
}

} // verus!
