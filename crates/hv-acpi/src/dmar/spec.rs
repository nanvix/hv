// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The DMAR layout (VT-d 4.1 §8.1 to §8.5).
use super::*;
use crate::bytes::spec::*;
use crate::entries::spec::{entries, entries_valid};
use crate::sdt::spec::is_table;
use vstd::prelude::*;

verus! {

/// Where the device scopes of a structure of this type start; 0 for the types hv doesn't interpret.
pub open spec fn scopes_offset(kind: u16) -> int {
    if kind == DRHD {
        16
    } else if kind == RMRR {
        24
    } else if kind == ATSR {
        8
    } else {
        0
    }
}

/// A DRHD, RMRR, or ATSR holds its fixed fields and then well-formed device scopes; hv doesn't check
/// the structures that it doesn't interpret.
pub open spec fn valid_structure(t: Seq<u8>, start: int, end: int) -> bool {
    let off = scopes_offset(spec_u16(t, start));
    off > 0 ==> start + off <= end && entries_valid::<ScopeKind>(t, start + off, end)
}

/// The remapping structure `t[s..e]`.
pub open spec fn structure<'a>(t: &'a [u8], s: int, e: int) -> RemappingStructure<'a> {
    let b = t@;
    let kind = spec_u16(b, s);
    if kind == DRHD {
        RemappingStructure::Drhd(
            Drhd {
                flags: b[s + 4],
                size: b[s + 5],
                segment: spec_u16(b, s + 6),
                register_base: spec_u64(b, s + 8),
                scopes: Entries::spec_new(t, s + 16, e),
            },
        )
    } else if kind == RMRR {
        RemappingStructure::Rmrr(
            Rmrr {
                segment: spec_u16(b, s + 6),
                base: spec_u64(b, s + 8),
                limit: spec_u64(b, s + 16),
                scopes: Entries::spec_new(t, s + 24, e),
            },
        )
    } else if kind == ATSR {
        RemappingStructure::Atsr(
            Atsr {
                flags: b[s + 4],
                segment: spec_u16(b, s + 6),
                scopes: Entries::spec_new(t, s + 8, e),
            },
        )
    } else {
        RemappingStructure::Other { kind }
    }
}

/// The device scope `t[s..e]`: its path holds one (device, function) hop per two bytes after the
/// six-byte header.
pub open spec fn scope<'a>(t: &'a [u8], s: int, e: int) -> DeviceScope<'a> {
    let b = t@;
    DeviceScope {
        kind: b[s],
        flags: b[s + 2],
        enumeration_id: b[s + 4],
        start_bus: b[s + 5],
        path: Records::spec_new(t, s + 6, (e - s - 6) / 2),
    }
}

pub open spec fn valid_dmar(t: Seq<u8>) -> bool {
    &&& is_table(t, SIGNATURE@, FIXED_LEN as int)
    &&& entries_valid::<RemappingKind>(t, FIXED_LEN as int, t.len() as int)
}

pub open spec fn structures<'a>(t: &'a [u8]) -> Seq<RemappingStructure<'a>> {
    entries::<RemappingKind>(t, FIXED_LEN as int, t@.len() as int)
}

} // verus!
