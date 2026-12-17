// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The pages that hv writes for a child's guest into the root's frames that the guest maps
//! (docs/architecture/enlightenments.md): the hypercall page and the reference TSC page. The
//! guest maps each of them writable, and the root keeps its frame, so either may overwrite it
//! later: the model's state doesn't hold what a page holds. What hv stores when it writes one is
//! fixed, though: these name its 8-byte stores, in order, and the page that they leave, whatever it
//! held before (`proofs`), which hv-partition's VP port is to ensure of its writes (#2388).

use vstd::prelude::*;

use hv_abi_verus::tlfs::{HYPERCALL_CODE_SIZE, INT3, VMCALL, VMMCALL};

use super::decode::le_u64;
use crate::state::Backend;

pub mod proofs;

verus! {

/// The size of a page, in bytes.
pub spec const PAGE_BYTES: nat = 4096;

/// The size of a page, in 8-byte words.
pub spec const PAGE_WORDS: nat = 512;

/// The hypercall instruction of the processors that backend `backend` runs on: `VMCALL` on
/// Intel's, with VMX, and `VMMCALL` on AMD's and Hygon's, with SVM, where `VMCALL` raises #UD.
pub open spec fn hypercall_instruction(backend: Backend) -> Seq<u8> {
    match backend {
        Backend::Vmx => VMCALL@,
        Backend::Svm => VMMCALL@,
    }
}

/// hv-abi's `tlfs::hypercall_code` with hypercall instruction `i`: the instruction and `RET` at
/// 0h, which a guest calls to make a hypercall; then the 32-bit and 64-bit VTL calls at 4h and Fh,
/// and the VTL returns at 1Bh and 26h, each of which saves the control word's register, puts the
/// call code there, 11h or 12h, and makes the hypercall.
pub open spec fn hypercall_code(i: Seq<u8>) -> Seq<u8> {
    i + seq![0xc3u8] + seq![0x89u8, 0xc1, 0xb8, 0x11, 0x00, 0x00, 0x00] + i + seq![0xc3u8] + seq![
        0x48u8,
        0x89,
        0xc8,
        0xb9,
        0x11,
        0x00,
        0x00,
        0x00,
    ] + i + seq![0xc3u8] + seq![0x89u8, 0xc1, 0xb8, 0x12, 0x00, 0x00, 0x00] + i + seq![0xc3u8]
        + seq![0x48u8, 0x89, 0xc8, 0xb9, 0x12, 0x00, 0x00, 0x00] + i + seq![0xc3u8]
}

/// The hypercall page with hypercall instruction `i`: its code (`hypercall_code`), then INT3s to
/// the page's end, so that a guest that jumps past the code traps.
pub open spec fn hypercall_page(i: Seq<u8>) -> Seq<u8> {
    hypercall_code(i) + Seq::new((PAGE_BYTES - HYPERCALL_CODE_SIZE) as nat, |_j: int| INT3)
}

/// The hypercall page with hypercall instruction `i`, by 8-byte words: each word holds the page's
/// next 8 bytes, little-endian, as x86 stores them.
pub open spec fn hypercall_words(i: Seq<u8>) -> Seq<u64> {
    Seq::new(PAGE_WORDS, |k: int| le_u64(hypercall_page(i), 8 * k))
}

/// The 8-byte stores, in order, by word index and value, with which hv writes the hypercall page
/// with hypercall instruction `i`: each word once, from the first.
pub open spec fn hypercall_stores(i: Seq<u8>) -> Seq<(nat, u64)> {
    Seq::new(PAGE_WORDS, |k: int| (k as nat, hypercall_words(i)[k]))
}

/// The words of a reference TSC page (hv-abi's `tlfs::ReferenceTscPage`) with sequence number
/// `sequence` and scale `scale`: the sequence and a reserved 0 in word 0, the scale in word 1, an
/// offset of 0 in word 2, and zeros to the page's end.
pub open spec fn tsc_page(sequence: u32, scale: u64) -> Seq<u64> {
    Seq::new(
        PAGE_WORDS,
        |j: int|
            if j == 0 {
                sequence as u64
            } else if j == 1 {
                scale
            } else {
                0
            },
    )
}

/// The 8-byte stores, in order, by word index and value, with which hv writes the reference TSC
/// page with sequence number `sequence` and scale `scale`: the invalid sequence number, 0,
/// first, so that a guest that reads the page meanwhile retries; then the scale, the offset, and
/// the zeros; and `sequence` last, which publishes the page.
pub open spec fn tsc_stores(sequence: u32, scale: u64) -> Seq<(nat, u64)> {
    seq![(0nat, 0u64), (1nat, scale)] + Seq::new(
        (PAGE_WORDS - 2) as nat,
        |j: int| ((j + 2) as nat, 0u64),
    ) + seq![(0nat, sequence as u64)]
}

/// Page `page`, by words, after the 8-byte stores `stores`, in order.
pub open spec fn stored(page: Seq<u64>, stores: Seq<(nat, u64)>) -> Seq<u64>
    decreases stores.len(),
{
    if stores.len() == 0 {
        page
    } else {
        stored(page, stores.drop_last()).update(stores.last().0 as int, stores.last().1)
    }
}

} // verus!
