// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the root's copy of the MADT.
use super::spec::*;
use crate::bytes::spec::spec_u32;
use crate::entries::spec::{entry_len, has_entry};
use crate::madt::FIXED_LEN;
use crate::madt::spec::entry;
use crate::sdt::spec::spec_checksum;
use crate::write::spec::same_outside;
use vstd::prelude::*;

verus! {

/// Copying the visible structure `t[pos..pos + len]` to `before[end..]` appends it to the copied
/// structures.
pub(super) proof fn lemma_copied(
    before: Seq<u8>,
    after: Seq<u8>,
    t: Seq<u8>,
    ids: Seq<u32>,
    off: int,
    end: int,
    pos: int,
    len: int,
)
    requires
        0 <= off,
        off + FIXED_LEN <= end,
        end + len <= before.len(),
        has_entry(t, pos, t.len() as int, false),
        len == entry_len(t, pos, false),
        visible(entry(t, pos), ids),
        same_outside(before, after, end, end + len),
        after.subrange(end, end + len) == t.subrange(pos, pos + len),
        before.subrange(off + FIXED_LEN, end) + visible_bytes(t, pos, t.len() as int, ids)
            == visible_bytes(t, FIXED_LEN as int, t.len() as int, ids),
    ensures
        after.subrange(off + FIXED_LEN, end + len) + visible_bytes(
            t,
            pos + len,
            t.len() as int,
            ids,
        ) == visible_bytes(t, FIXED_LEN as int, t.len() as int, ids),
        after.subrange(off, off + FIXED_LEN) == before.subrange(off, off + FIXED_LEN),
{
    let copied = before.subrange(off + FIXED_LEN, end);
    let chunk = t.subrange(pos, pos + len);
    let rest = visible_bytes(t, pos + len, t.len() as int, ids);
    assert(after.subrange(off + FIXED_LEN, end + len) =~= copied + chunk);
    assert((copied + chunk) + rest =~= copied + (chunk + rest));
    assert(after.subrange(off, off + FIXED_LEN) =~= before.subrange(off, off + FIXED_LEN));
}

/// Setting the length and the checksum of the header in front of the copied structures
/// `copied[off + FIXED_LEN..end]` makes `[off..end]` the root's copy of `t`.
pub(super) proof fn lemma_header(
    copied: Seq<u8>,
    written: Seq<u8>,
    sealed: Seq<u8>,
    t: Seq<u8>,
    ids: Seq<u32>,
    off: int,
    end: int,
)
    requires
        0 <= off,
        FIXED_LEN <= t.len(),
        off + FIXED_LEN <= end <= copied.len(),
        copied.subrange(off, off + FIXED_LEN) == t.subrange(0, FIXED_LEN as int),
        copied.subrange(off + FIXED_LEN, end) + visible_bytes(
            t,
            t.len() as int,
            t.len() as int,
            ids,
        ) == visible_bytes(t, FIXED_LEN as int, t.len() as int, ids),
        same_outside(copied, written, off + 4, off + 8),
        spec_u32(written, off + 4) == end - off,
        same_outside(written, sealed, off + 9, off + 10),
        spec_checksum(sealed.subrange(off, end)) == 0,
    ensures
        is_copy(t, ids, sealed.subrange(off, end)),
        same_outside(copied, sealed, off, end),
{
    let c = sealed.subrange(off, end);
    let copy = copied.subrange(off + FIXED_LEN, end);
    assert(copy + visible_bytes(t, t.len() as int, t.len() as int, ids) =~= copy);
    assert forall|i: int| 0 <= i < FIXED_LEN && !(4 <= i < 8) && i != 9 implies #[trigger] c[i]
        == t[i] by {
        assert(c[i] == sealed[off + i]);
        assert(sealed[off + i] == written[off + i]);
        assert(written[off + i] == copied[off + i]);
        assert(copied.subrange(off, off + FIXED_LEN)[i] == copied[off + i]);
        assert(t.subrange(0, FIXED_LEN as int)[i] == t[i]);
    }
    assert(c.subrange(0, 4) =~= t.subrange(0, 4));
    assert(c.subrange(10, FIXED_LEN as int) =~= t.subrange(10, FIXED_LEN as int));
    assert(spec_u32(c, 4) == spec_u32(written, off + 4)) by {
        assert forall|i: int| 4 <= i < 8 implies c[i] == written[off + i] by {
            assert(c[i] == sealed[off + i]);
        }
    }
    assert(c.subrange(FIXED_LEN as int, c.len() as int) =~= copy);
}

} // verus!
