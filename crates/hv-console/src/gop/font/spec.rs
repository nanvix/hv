// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What each character looks like.

use vstd::prelude::*;

use super::GLYPHS;

verus! {

/// The rows of the glyph of `byte`, or of that of `?` if `byte` isn't printable ASCII, top first. In
/// each row, bit 0 is the leftmost pixel.
pub open(super) spec fn glyph(byte: u8) -> Seq<u8> {
    let character = if b' ' <= byte <= b'~' {
        byte
    } else {
        b'?'
    };
    GLYPHS[character - b' ']@
}

/// A glyph has 8 rows.
pub proof fn lemma_rows(byte: u8)
    ensures
        glyph(byte).len() == 8,
{
}

/// The space's rows are dark.
pub proof fn lemma_space(row: int)
    requires
        0 <= row < 8,
    ensures
        glyph(b' ')[row] == 0,
{
}

} // verus!
