// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A memory type's code decodes back to the type.

use vstd::prelude::*;

use super::MemType;

verus! {

/// `m`'s code is one of the five that MTRRs and EPT define, and decodes back to `m`.
pub proof fn lemma_code(m: MemType)
    ensures
        m.spec_code() == 0 || m.spec_code() == 1 || m.spec_code() == 4 || m.spec_code() == 5
            || m.spec_code() == 6,
        MemType::of_code(m.spec_code()) == Some(m),
{
    match m {
        MemType::Uncacheable => {},
        MemType::WriteCombining => {},
        MemType::WriteThrough => {},
        MemType::WriteProtected => {},
        MemType::WriteBack => {},
    }
}

} // verus!
