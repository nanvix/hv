// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the root's copy of the MADT.
use super::spec::*;
use crate::bytes::spec::{spec_u16, spec_u32};
use crate::entries::spec::{entries_valid, entry_len, has_entry};
use crate::madt::spec::{entry, min_len, valid_madt};
use crate::madt::{FIXED_LEN, MadtKind};
use vstd::prelude::*;

verus! {

/// The root's copy of a valid MADT is a valid MADT with exactly its visible structures.
pub(super) proof fn lemma_filtered(t: Seq<u8>, ids: Seq<u32>, c: Seq<u8>)
    requires
        valid_madt(t),
        is_copy(t, ids, c),
    ensures
        filtered(t, ids, c),
{
    let header = c.subrange(0, FIXED_LEN as int);
    assert(c =~= header + visible_bytes(t, FIXED_LEN as int, t.len() as int, ids));
    lemma_visible(t, FIXED_LEN as int, t.len() as int, ids, header);
}

/// After any `p`, the visible structures of `t[pos..end]` are valid structures that decode to the
/// visible structures of `t[pos..end]`.
proof fn lemma_visible(t: Seq<u8>, pos: int, end: int, ids: Seq<u32>, p: Seq<u8>)
    requires
        0 <= pos,
        end <= t.len(),
        entries_valid::<MadtKind>(t, pos, end),
    ensures
        ({
            let s = p + visible_bytes(t, pos, end, ids);
            &&& entries_valid::<MadtKind>(s, p.len() as int, s.len() as int)
            &&& structures(s, p.len() as int, s.len() as int) == structures(t, pos, end).filter(
                visible_to(ids),
            )
        }),
    decreases end - pos,
{
    let s = p + visible_bytes(t, pos, end, ids);
    let k = p.len() as int;
    if has_entry(t, pos, end, false) {
        let len = entry_len(t, pos, false);
        let rest = visible_bytes(t, pos + len, end, ids);
        structures(t, pos + len, end).lemma_filter_prepend(entry(t, pos), visible_to(ids));
        assert(structures(t, pos, end) == seq![entry(t, pos)] + structures(t, pos + len, end));
        if visible(entry(t, pos), ids) {
            let chunk = t.subrange(pos, pos + len);
            lemma_visible(t, pos + len, end, ids, p + chunk);
            assert(s =~= (p + chunk) + rest);
            assert forall|i: int| 0 <= i < len implies #[trigger] s[k + i] == t[pos + i] by {
                assert(s[k + i] == chunk[i]);
            }
            lemma_entry_eq(s, k, t, pos, len);
        } else {
            lemma_visible(t, pos + len, end, ids, p);
        }
    } else {
        assert(s =~= p);
        reveal(Seq::filter);
    }
}

/// Structures with the same bytes decode the same.
proof fn lemma_entry_eq(a: Seq<u8>, i: int, b: Seq<u8>, j: int, len: int)
    requires
        0 <= i,
        i + len <= a.len(),
        0 <= j,
        j + len <= b.len(),
        2 <= len,
        min_len(b[j]) <= len,
        forall|x: int| 0 <= x < len ==> #[trigger] a[i + x] == b[j + x],
    ensures
        entry(a, i) == entry(b, j),
        a[i] == b[j],
        a[i + 1] == b[j + 1],
{
    assert(a[i + 0] == b[j + 0]);
    assert(a[i + 1] == b[j + 1]);
    let kind = b[j];
    if kind == 0 {
        lemma_u32_at(a, i, b, j, len, 4);
    } else if kind == 1 || kind == 5 {
        lemma_u32_at(a, i, b, j, len, 4);
        lemma_u32_at(a, i, b, j, len, 8);
    } else if kind == 2 {
        lemma_u32_at(a, i, b, j, len, 4);
        lemma_u16_at(a, i, b, j, len, 8);
    } else if kind == 3 || kind == 10 {
        lemma_u16_at(a, i, b, j, len, 2);
        lemma_u32_at(a, i, b, j, len, 4);
    } else if kind == 4 {
        lemma_u16_at(a, i, b, j, len, 3);
    } else if kind == 9 {
        lemma_u32_at(a, i, b, j, len, 4);
        lemma_u32_at(a, i, b, j, len, 8);
        lemma_u32_at(a, i, b, j, len, 12);
    }
}

proof fn lemma_u16_at(a: Seq<u8>, i: int, b: Seq<u8>, j: int, len: int, off: int)
    requires
        0 <= off,
        off + 2 <= len,
        forall|x: int| 0 <= x < len ==> #[trigger] a[i + x] == b[j + x],
    ensures
        spec_u16(a, i + off) == spec_u16(b, j + off),
{
    assert(a[i + off] == b[j + off]);
    assert(a[i + (off + 1)] == b[j + (off + 1)]);
}

proof fn lemma_u32_at(a: Seq<u8>, i: int, b: Seq<u8>, j: int, len: int, off: int)
    requires
        0 <= off,
        off + 4 <= len,
        forall|x: int| 0 <= x < len ==> #[trigger] a[i + x] == b[j + x],
    ensures
        spec_u32(a, i + off) == spec_u32(b, j + off),
{
    lemma_u16_at(a, i, b, j, len, off);
    lemma_u16_at(a, i, b, j, len, off + 2);
}

} // verus!
