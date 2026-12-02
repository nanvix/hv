// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The DMAR layout (VT-d 4.1 §8.1 to §8.3).
use super::*;
use crate::bytes::spec::*;
use crate::entries::spec::{entries, entries_valid};
use crate::sdt::spec::is_table;
use vstd::prelude::*;

verus! {

/// A DRHD holds its fixed fields; hv doesn't check the structures that it doesn't interpret.
pub open spec fn valid_structure(t: Seq<u8>, start: int, end: int) -> bool {
    spec_u16(t, start) == DRHD ==> end - start >= 16
}

/// The remapping structure at `b[s]`.
pub open spec fn structure(b: Seq<u8>, s: int) -> RemappingStructure {
    let kind = spec_u16(b, s);
    if kind == DRHD {
        RemappingStructure::Drhd(
            Drhd {
                flags: b[s + 4],
                size: b[s + 5],
                segment: spec_u16(b, s + 6),
                register_base: spec_u64(b, s + 8),
            },
        )
    } else {
        RemappingStructure::Other { kind }
    }
}

pub open spec fn valid_dmar(t: Seq<u8>) -> bool {
    &&& is_table(t, SIGNATURE@, FIXED_LEN as int)
    &&& entries_valid::<RemappingKind>(t, FIXED_LEN as int, t.len() as int)
}

pub open spec fn structures<'a>(t: &'a [u8]) -> Seq<RemappingStructure> {
    entries::<RemappingKind>(t, FIXED_LEN as int, t@.len() as int)
}

} // verus!
