// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The capabilities that discovery fills name only the CR4 and EFER bits that the architecture
//! defines, and let a WRMSR set EFER.SVME on a processor that hv runs on.

use hv_hwspec::bits::bit;
use hv_hwspec::svm::caps::proofs::lemma_reserved_masks;
use hv_hwspec::svm::caps::wf;
use hv_hwspec::svm::enable::svme_settable;
use vstd::prelude::*;

use super::Raw;
use super::spec::*;

verus! {

/// Discovery's CR4 and EFER bits are among those that the architecture defines: each feature's
/// bit is one, and so are the bits that every processor with long mode supports, EFER.LMA among
/// them.
pub(super) proof fn lemma_wf(raw: Raw)
    ensures
        wf(svm_caps(raw)),
        efer_supported(raw) & 0x400 != 0,
{
    lemma_reserved_masks();
    let (ecx1, ebx7, ecx7) = (
        raw.cpuid_1_ecx as u64,
        raw.cpuid_7_ebx as u64,
        raw.cpuid_7_ecx as u64,
    );
    let (c, a, b, d, e, f, g, h, i) = (
        cr4_supported(raw),
        flag(bit(ecx7, 2), 0x800),
        flag(bit(ecx7, 16), 0x1000),
        flag(bit(ebx7, 0), 0x1_0000),
        flag(bit(ecx1, 17), 0x2_0000),
        flag(bit(ecx1, 26), 0x4_0000),
        flag(bit(ebx7, 7), 0x10_0000),
        flag(bit(ebx7, 20), 0x20_0000),
        flag(bit(ecx7, 3), 0x40_0000),
    );
    assert(c & 0xffff_ffff_ff08_e000u64 == 0) by (bit_vector)
        requires
            c == 0x7ff | a | b | d | e | f | g | h | i,
            a == 0 || a == 0x800,
            b == 0 || b == 0x1000,
            d == 0 || d == 0x1_0000,
            e == 0 || e == 0x2_0000,
            f == 0 || f == 0x4_0000,
            g == 0 || g == 0x10_0000,
            h == 0 || h == 0x20_0000,
            i == 0 || i == 0x40_0000,
    ;
    lemma_efer(raw);
}

/// Discovery's EFER bits are among those that the architecture defines, LMA is among them, and so
/// is SVME where CPUID enumerates SVM.
proof fn lemma_efer(raw: Raw)
    ensures
        efer_supported(raw) & 0xffff_ffff_fec9_02feu64 == 0,
        efer_supported(raw) & 0x400 != 0,
        bit(raw.cpuid_80000001_ecx as u64, 2) ==> efer_supported(raw) & 0x1000 != 0,
{
    let (ecx, edx) = (raw.cpuid_80000001_ecx as u64, raw.cpuid_80000001_edx as u64);
    let (r, s, n, x, t, i) = (
        efer_supported(raw),
        flag(bit(ecx, 2), 0x1000),
        flag(bit(edx, 20), 0x800),
        flag(bit(edx, 25), 0x4000),
        flag(bit(ecx, 17), 0x8000),
        flag(bit(raw.cpuid_80000021_eax as u64, 8), 0x20_0000),
    );
    assert(r & 0xffff_ffff_fec9_02feu64 == 0 && r & 0x400 != 0 && (s == 0x1000 ==> r & 0x1000 != 0))
        by (bit_vector)
        requires
            r == 0x501 | s | n | x | t | i,
            s == 0 || s == 0x1000,
            n == 0 || n == 0x800,
            x == 0 || x == 0x4000,
            t == 0 || t == 0x8000,
            i == 0 || i == 0x20_0000,
    ;
}

/// On a processor that hv runs on, a WRMSR can set EFER.SVME: firmware left SVMDIS clear, and
/// CPUID enumerates SVM, so discovery supplies SVME as supported.
pub(super) proof fn lemma_settable(raw: Raw)
    ensures
        supported(raw) ==> svme_settable(svm_caps(raw), raw.vm_cr),
{
    lemma_efer(raw);
}

} // verus!
