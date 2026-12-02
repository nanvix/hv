// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about writes to CR0 and XCR0.

use vstd::prelude::*;

use super::*;

verus! {

/// A MOV to CR0 that doesn't fault leaves CR0 consistent: bits 63:32 clear, PE with PG, CD with
/// NW, and ET set. IA32_EFER.LMA is then LME ANDed with PG.
pub proof fn lemma_mov_to_cr0_consistent(s: CrState, value: u64)
    requires
        !mov_to_cr0_faults(s, value),
    ensures
        cr0_after_mov(value) >> 32 == 0,
        bit(cr0_after_mov(value), 31) ==> bit(cr0_after_mov(value), 0),
        bit(cr0_after_mov(value), 29) ==> bit(cr0_after_mov(value), 30),
        bit(cr0_after_mov(value), 4),
        bit(efer_after_mov_to_cr0(s, value), 10) == (bit(s.efer, 8) && bit(
            cr0_after_mov(value),
            31,
        )),
{
    let cr0 = cr0_after_mov(value);
    assert(cr0 >> 32u64 == 0 && cr0 & (1u64 << 4u64) != 0) by (bit_vector)
        requires
            cr0 == (value & 0xe005_003f) | 0x10,
    ;
    assert(cr0 & (1u64 << 31u64) != 0 <==> value & (1u64 << 31u64) != 0) by (bit_vector)
        requires
            cr0 == (value & 0xe005_003f) | 0x10,
    ;
    assert(cr0 & (1u64 << 0u64) != 0 <==> value & (1u64 << 0u64) != 0) by (bit_vector)
        requires
            cr0 == (value & 0xe005_003f) | 0x10,
    ;
    assert(cr0 & (1u64 << 29u64) != 0 <==> value & (1u64 << 29u64) != 0) by (bit_vector)
        requires
            cr0 == (value & 0xe005_003f) | 0x10,
    ;
    assert(cr0 & (1u64 << 30u64) != 0 <==> value & (1u64 << 30u64) != 0) by (bit_vector)
        requires
            cr0 == (value & 0xe005_003f) | 0x10,
    ;
    let efer = s.efer;
    assert((efer | 0x400) & (1u64 << 10u64) != 0) by (bit_vector);
    assert((efer & !0x400u64) & (1u64 << 10u64) == 0) by (bit_vector);
}

/// A guest that writes CR0 without a VM exit reads back its source where the CR0 guest/host mask
/// is set, where the read shadow equals it, and what MOV to CR0 wrote elsewhere: the source in
/// CR0's defined bits, with ET set.
pub proof fn lemma_guest_cr0_reads_back(mask: u64, shadow: u64, cr0: u64, value: u64)
    requires
        !mov_to_cr_exits(mask, shadow, value),
    ensures
        guest_cr_read(mask, shadow, guest_cr0_after_mov(mask, cr0, value)) == (value & mask) | (
        cr0_after_mov(value) & !mask),
{
    let w = cr0_after_mov(value);
    assert((shadow & mask) | (((cr0 & mask) | (w & !mask)) & !mask) == (value & mask) | (w & !mask))
        by (bit_vector)
        requires
            (value ^ shadow) & mask == 0,
    ;
}

/// Linux's CR0 in 64-bit mode, PE, MP, ET, NE, WP, AM, and PG, can be written there.
pub proof fn lemma_linux_cr0()
    ensures
        !mov_to_cr0_faults(
            CrState {
                cr0: 0x8005_0033,
                cr3: 0x1000,
                cr4: 0x0020_06f0,
                efer: 0xd01,
                cs_l: true,
                tr_16bit: false,
            },
            0x8005_0033,
        ),
{
    assert(!mov_to_cr0_faults(
        CrState {
            cr0: 0x8005_0033,
            cr3: 0x1000,
            cr4: 0x0020_06f0,
            efer: 0xd01,
            cs_l: true,
            tr_16bit: false,
        },
        0x8005_0033,
    )) by (compute);
}

/// XCR0 values that Linux sets pass XSETBV's checks when the processor supports them: x87,
/// SSE, and AVX; those with AVX-512 and PKRU; and those with AMX. AVX without SSE, part of
/// AVX-512, part of AMX, and an XCR other than XCR0 fault.
pub proof fn lemma_xcr0_examples()
    ensures
        !xsetbv_faults(0, 0x7, 0x7),
        !xsetbv_faults(0, 0x2e7, 0x2e7),
        !xsetbv_faults(0, 0x6_02e7, 0x6_02e7),
        xsetbv_faults(0, 0x5, 0x7),
        xsetbv_faults(0, 0x27, 0x2e7),
        xsetbv_faults(0, 0x2_02e7, 0x6_02e7),
        xsetbv_faults(1, 0x7, 0x7),
{
    assert(!xsetbv_faults(0, 0x7, 0x7)) by (compute);
    assert(!xsetbv_faults(0, 0x2e7, 0x2e7)) by (compute);
    assert(!xsetbv_faults(0, 0x6_02e7, 0x6_02e7)) by (compute);
    assert(xsetbv_faults(0, 0x5, 0x7)) by (compute);
    assert(xsetbv_faults(0, 0x27, 0x2e7)) by (compute);
    assert(xsetbv_faults(0, 0x2_02e7, 0x6_02e7)) by (compute);
}

} // verus!
