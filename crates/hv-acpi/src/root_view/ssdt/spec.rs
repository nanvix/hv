// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Spec functions for hv-ctl's SSDT.
use super::{ECAM_AT, SEGMENT_AT, SSDT_LEN, TEMPLATE, WINDOW_MAX_AT, WINDOW_MIN_AT};
use crate::write::spec::{finished, le16, le32, le64};
use vstd::prelude::*;

verus! {

/// The template with `segment` as `_SEG`, the register window from `window` to `window + 0x1fff`,
/// and the ECAM range at `ecam`, before the `Length` and `Checksum` fields.
pub open spec fn expected(segment: u16, ecam: u32, window: u64) -> Seq<u8> {
    TEMPLATE@.subrange(0, SEGMENT_AT as int) + le16(segment) + TEMPLATE@.subrange(
        SEGMENT_AT + 2,
        WINDOW_MIN_AT as int,
    ) + le64(window) + le64((window + 0x1fff) as u64) + TEMPLATE@.subrange(
        WINDOW_MAX_AT + 8,
        ECAM_AT as int,
    ) + le32(ecam) + TEMPLATE@.subrange(ECAM_AT + 4, SSDT_LEN as int)
}

/// `t` is hv-ctl's SSDT for `segment`, `ecam`, and `window`: the expected bytes, with its length in
/// its `Length` field and summing to zero.
pub open spec fn is_ssdt(t: Seq<u8>, segment: u16, ecam: u32, window: u64) -> bool {
    &&& t.len() == SSDT_LEN
    &&& finished(t)
    &&& forall|i: int|
        0 <= i < SSDT_LEN && !(4 <= i < 8) && i != 9 ==> #[trigger] t[i] == expected(
            segment,
            ecam,
            window,
        )[i]
}

} // verus!
