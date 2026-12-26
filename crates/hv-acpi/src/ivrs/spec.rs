// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The IVRS layout (AMD IOMMU specification 48882 rev 3.11, §5.2.1 to §5.2.2.2, Tables 86, 89 to
//! 91, 95, 96, 99, 100, 111, and 112); `devices::spec` has the IVHDs' device entries.
use super::*;
use crate::bytes::spec::*;
use crate::entries::spec::{entries, entries_valid};
use crate::sdt::spec::is_table;
use vstd::prelude::*;

verus! {

pub open spec fn is_ivhd(kind: u8) -> bool {
    kind == IVHD_10H || kind == IVHD_11H || kind == IVHD_40H
}

/// An IVMD's type: the specification's three, and types 50h and 51h, which AMD's firmware code
/// writes with the same fields (#3047).
pub open spec fn is_ivmd(kind: u8) -> bool {
    ||| kind == IVMD_ALL
    ||| kind == IVMD_SELECT
    ||| kind == IVMD_RANGE
    ||| kind == IVMD_ALL_50H
    ||| kind == IVMD_SELECT_51H
}

/// The size of the fields that a block of this type holds: an IVHD's before its device entries,
/// or an IVMD's; 0 for the types that hv doesn't interpret.
pub open spec fn fixed_len(kind: u8) -> int {
    if kind == IVHD_10H {
        24
    } else if is_ivhd(kind) {
        40
    } else if is_ivmd(kind) {
        32
    } else {
        0
    }
}

/// An IVHD or IVMD holds its type's fields, and an IVHD's device entries are well formed; hv
/// doesn't check the blocks that it doesn't interpret.
pub open spec fn valid_block(t: Seq<u8>, start: int, end: int) -> bool {
    let fixed = fixed_len(t[start]);
    &&& end - start >= fixed
    &&& is_ivhd(t[start]) ==> devices::spec::valid(t, start + fixed, end)
}

/// The register image at offset `off` of an IVHD of type 11h or 40h at `t[s]`; type 10h has none.
pub open spec fn image(t: Seq<u8>, s: int, off: int) -> Option<u64> {
    if t[s] == IVHD_10H {
        None
    } else {
        Some(spec_u64(t, s + off))
    }
}

/// The block `table[s..e]`.
pub open spec fn block<'a>(table: &'a [u8], s: int, e: int) -> Block<'a> {
    let t = table@;
    let kind = t[s];
    if is_ivhd(kind) {
        Block::Ivhd(
            Ivhd {
                kind,
                flags: t[s + 1],
                device_id: spec_u16(t, s + 4),
                capability_offset: spec_u16(t, s + 6),
                base_address: spec_u64(t, s + 8),
                segment: spec_u16(t, s + 16),
                info: spec_u16(t, s + 18),
                features: spec_u32(t, s + 20),
                efr: image(t, s, 24),
                efr2: image(t, s, 32),
                entries: DeviceEntries::spec_new(table, s + fixed_len(kind), e),
            },
        )
    } else if is_ivmd(kind) {
        Block::Ivmd(
            Ivmd {
                kind,
                flags: t[s + 1],
                device_id: spec_u16(t, s + 4),
                last_device_id: spec_u16(t, s + 6),
                segment: spec_u16(t, s + 8),
                start_address: spec_u64(t, s + 16),
                length: spec_u64(t, s + 24),
            },
        )
    } else {
        Block::Other { kind }
    }
}

pub open spec fn valid_ivrs(t: Seq<u8>) -> bool {
    &&& is_table(t, SIGNATURE@, FIXED_LEN as int)
    &&& entries_valid::<BlockKind>(t, FIXED_LEN as int, t.len() as int)
}

pub open spec fn blocks<'a>(t: &'a [u8]) -> Seq<Block<'a>> {
    entries::<BlockKind>(t, FIXED_LEN as int, t@.len() as int)
}

} // verus!
