// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The entry checks on a block (T8; docs/architecture/svm-control-blocks.md, "Entry and exit"):
//! VMRUN's consistency checks, as hv-hwspec models them (`hv_hwspec::svm::vmrun`), on the VMCB that
//! an entry composes from the block, and the refusals of view states that the VMCB and the block
//! can't hold, or that the processor doesn't load as the view gives them (`spec`). On a canonical
//! block with no injection, they split into the checks on the block's controls and those on its
//! view's guest state (`proofs::lemma_valid_splits`), as hv-virt's `Processor` asks, and the
//! controls that hv keeps well formed always pass (`proofs::lemma_controls_ok`).

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
