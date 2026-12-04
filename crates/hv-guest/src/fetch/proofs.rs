// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about instruction fetches.

use hv_hwspec::addr::PhysMem;
use hv_hwspec::linear::{self, LinearResult};
use hv_hwspec::paging::WalkResult;
use vstd::prelude::*;

use super::spec::cached;
use crate::translate::proofs::lemma_same_page;
use crate::translation::Translation;

verus! {

/// A translation of an address, with paging on, is the translation of every address in its
/// 4-KByte page.
pub(super) proof fn lemma_cache(
    mem: PhysMem,
    features: linear::Features,
    regs: linear::LinearRegs,
    la: u64,
    t: Translation,
)
    requires
        !(linear::paging_kind(regs) is Off),
        linear::translate(mem, features, regs, la) == LinearResult::Paged(
            WalkResult::Translated(t@),
        ),
        t.pkey < 16,
    ensures
        cached(mem, features, regs, la >> 12, t),
{
    assert forall|la2: u64| la2 >> 12 == la >> 12 implies #[trigger] linear::translate(
        mem,
        features,
        regs,
        la2,
    ) == LinearResult::Paged(WalkResult::Translated(t@)) by {
        lemma_same_page(mem, features, regs, la, la2);
    }
}

} // verus!
