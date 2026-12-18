// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The pages that the port writes for a child's guest into the root's frames that the guest maps,
//! through hv's glue's one trusted store (`Blocks::write_root_word`), word by word, in the order
//! that the guest's reads need: the hypercall page, which the verified code builds whole first, and
//! the reference TSC page. Each writer makes all its stores through one evidence (hv-partition's
//! `ports::Stores`), which only that store adds to, and returns it, and hv-spec's `abi::pages`
//! names them.

use vstd::prelude::*;

use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_abi_verus::tlfs::reference_tsc_page::SEQUENCE_INVALID;
use hv_abi_verus::tlfs::{HYPERCALL_CODE_SIZE, INT3, hypercall_code};
use hv_hypercall::page::{Page, read_u64};
use hv_partition::ports::Stores;
#[cfg(verus_only)]
use hv_spec::abi::pages;
use hv_virt::block::ControlBlock;

use super::blocks::Blocks;

#[cfg(test)]
mod tests;

verus! {

/// The words of a page.
pub const PAGE_WORDS: usize = 512;

/// The hypercall page with hypercall instruction `instruction` (hv-spec's `pages::hypercall_page`):
/// its code, then INT3s to the page's end.
pub fn hypercall_page(instruction: [u8; 3]) -> (page: Page)
    ensures
        page@ == pages::hypercall_page(instruction),
{
    let code = hypercall_code(instruction);
    let mut page: Page = [INT3;PAGE_SIZE];
    let mut i = 0;
    while i < HYPERCALL_CODE_SIZE
        invariant
            code@ == hv_abi_verus::tlfs::spec::hypercall_code(instruction),
            i <= HYPERCALL_CODE_SIZE,
            forall|j: int| 0 <= j < i ==> page@[j] == code@[j],
            forall|j: int| i <= j < PAGE_SIZE ==> page@[j] == INT3,
        decreases HYPERCALL_CODE_SIZE - i,
    {
        page[i] = code[i];
        i += 1;
    }
    proof {
        assert(page@ =~= pages::hypercall_page(instruction));
    }
    page
}

/// Writes the hypercall page over the root's page `page`, by page number, for a child's guest,
/// with the hypercall instruction of hv's processors, one 8-byte store per word, from the first,
/// and returns the evidence of those stores (hv-spec's `pages::hypercall_stores`).
///
/// # Safety
///
/// `page` is the root's RAM, which the partition table checks against its frame table.
pub unsafe fn write_hypercall_page<B: ControlBlock, M: Blocks<B>>(page: u64) -> (r: Stores)
    ensures
        r.page() == page,
        r.log() == pages::hypercall_stores(pages::hypercall_instruction(M::backend())),
{
    let bytes = hypercall_page(M::hypercall_instruction());
    let ghost stores_of = pages::hypercall_stores(pages::hypercall_instruction(M::backend()));
    let mut stores = Stores::new(page);
    let mut k = 0;
    while k < PAGE_WORDS
        invariant
            k <= PAGE_WORDS,
            bytes@ == pages::hypercall_page(pages::hypercall_instruction(M::backend())),
            stores_of == pages::hypercall_stores(pages::hypercall_instruction(M::backend())),
            stores.page() == page,
            stores.log() == stores_of.take(k as int),
        decreases PAGE_WORDS - k,
    {
        let value = read_u64(&bytes, 8 * k);
        // SAFETY: as the caller guarantees; each word is in the page.
        unsafe { M::write_root_word(&mut stores, k, value) };
        proof {
            reveal(pages::hypercall_stores);
            assert(stores.log() =~= stores_of.take(k + 1));
        }
        k += 1;
    }
    proof {
        reveal(pages::hypercall_stores);
        assert(stores.log() =~= stores_of);
    }
    stores
}

/// Writes a reference TSC page over the root's page `page`, by page number, for a child's guest,
/// with sequence number `sequence` and scale `scale`, and returns the evidence of the 8-byte
/// stores that it made there, in order (hv-spec's `pages::tsc_stores`): the invalid sequence
/// number first, so that a guest that reads the page meanwhile retries, and `sequence` last.
///
/// # Safety
///
/// `page` is the root's RAM, which the partition table checks against its frame table.
pub unsafe fn write_tsc_page<B: ControlBlock, M: Blocks<B>>(
    page: u64,
    sequence: u32,
    scale: u64,
) -> (r: Stores)
    ensures
        r.page() == page,
        r.log() == pages::tsc_stores(sequence, scale),
{
    let mut stores = Stores::new(page);
    // SAFETY: as the caller guarantees, for each store; each word is in the page.
    unsafe { M::write_root_word(&mut stores, 0, SEQUENCE_INVALID as u64) };
    // SAFETY: as above.
    unsafe { M::write_root_word(&mut stores, 1, scale) };
    proof {
        assert(stores.log() =~= seq![(0nat, SEQUENCE_INVALID as u64), (1nat, scale)]);
    }
    let mut i = 2;
    while i < PAGE_WORDS
        invariant
            2 <= i <= PAGE_WORDS,
            stores.page() == page,
            stores.log() == seq![(0nat, SEQUENCE_INVALID as u64), (1nat, scale)] + Seq::new(
                (i - 2) as nat,
                |j: int| ((j + 2) as nat, 0u64),
            ),
        decreases PAGE_WORDS - i,
    {
        // SAFETY: as above.
        unsafe { M::write_root_word(&mut stores, i, 0) };
        proof {
            assert(stores.log() =~= seq![(0nat, SEQUENCE_INVALID as u64), (1nat, scale)] + Seq::new(
                (i + 1 - 2) as nat,
                |j: int| ((j + 2) as nat, 0u64),
            ));
        }
        i += 1;
    }
    // SAFETY: as above.
    unsafe { M::write_root_word(&mut stores, 0, sequence as u64) };
    proof {
        reveal(pages::tsc_stores);
        assert(stores.log() =~= pages::tsc_stores(sequence, scale));
    }
    stores
}

} // verus!
