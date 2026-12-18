// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The pages that hv writes for a child's guest into the root's frames that the guest maps
//! (docs/architecture/enlightenments.md): the hypercall page and the reference TSC page. The
//! guest maps each of them writable, and the root keeps its frame, so either may overwrite it
//! later: the model's state doesn't hold what a page holds. What hv stores when it writes one is
//! fixed, though: these name its 8-byte stores, in order, and the page that they leave, whatever it
//! held before (`proofs`), which hv-partition's VP port ensures of its writes
//! (`write_hypercall_page`, `set_page_msrs`).

use vstd::prelude::*;

use hv_abi_verus::tlfs::reference_tsc_page::SEQUENCE_INVALID;
use hv_abi_verus::tlfs::spec::hypercall_code;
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
pub open spec fn hypercall_instruction(backend: Backend) -> [u8; 3] {
    match backend {
        Backend::Vmx => VMCALL,
        Backend::Svm => VMMCALL,
    }
}

/// The hypercall page with hypercall instruction `i`: its code (hv-abi-verus's
/// `tlfs::spec::hypercall_code`, which hv-abi's `tlfs::hypercall_code` matches byte for byte), then
/// INT3s to the page's end, so that a guest that jumps past the code traps.
pub open spec fn hypercall_page(i: [u8; 3]) -> Seq<u8> {
    hypercall_code(i) + Seq::new((PAGE_BYTES - HYPERCALL_CODE_SIZE) as nat, |_j: int| INT3)
}

/// The hypercall page with hypercall instruction `i`, by 8-byte words: each word holds the page's
/// next 8 bytes, little-endian, as x86 stores them.
pub open spec fn hypercall_words(i: [u8; 3]) -> Seq<u64> {
    Seq::new(PAGE_WORDS, |k: int| le_u64(hypercall_page(i), 8 * k))
}

/// The 8-byte stores, in order, by word index and value, with which hv writes the hypercall page
/// with hypercall instruction `i`: each word once, from the first. It's opaque, so that the page's
/// definition stays out of the modules that only pass the stores on, as hv-vp's `vps` does:
/// `proofs` and hv-vp's `vps::pages` reveal it.
#[verifier::opaque]
pub open spec fn hypercall_stores(i: [u8; 3]) -> Seq<(nat, u64)> {
    Seq::new(PAGE_WORDS, |k: int| (k as nat, hypercall_words(i)[k]))
}

/// The words of a reference TSC page (hv-abi's `tlfs::ReferenceTscPage`) with sequence number
/// `sequence` and scale `scale`: the sequence and a reserved 0 in word 0, the scale in word 1, an
/// offset of 0 in word 2, and zeros to the page's end, the fields' places, which hv-abi-verus's
/// `tlfs::reference_tsc_page` checks at compile time.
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
/// page with sequence number `sequence` and scale `scale`: the invalid sequence number (hv-abi's
/// `ReferenceTscPage::SEQUENCE_INVALID`) first, so that a guest that reads the page meanwhile
/// retries; then the scale, the offset, and the zeros; and `sequence` last, which publishes the
/// page. It's opaque, as `hypercall_stores` is.
#[verifier::opaque]
pub open spec fn tsc_stores(sequence: u32, scale: u64) -> Seq<(nat, u64)> {
    seq![(0nat, SEQUENCE_INVALID as u64), (1nat, scale)] + Seq::new(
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
