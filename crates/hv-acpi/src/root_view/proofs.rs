// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the root's view of the ACPI tables.
use super::AcpiMemory;
use super::spec::*;
use crate::bytes::proofs::{lemma_u32_at, lemma_u64_at};
use crate::bytes::spec::spec_u32;
use crate::sdt::HEADER_LEN;
use crate::sdt::spec::table_at;
use crate::write::proofs::{lemma_le32, lemma_le64};
use crate::write::spec::same_outside;
use vstd::prelude::*;

verus! {

/// The first `len` bytes of `b`, where `len` is `b`'s `Length`, are a whole table.
pub(super) proof fn lemma_whole(b: Seq<u8>, len: int)
    requires
        HEADER_LEN <= len <= b.len(),
        len == spec_u32(b, 4),
    ensures
        table_at(b.subrange(0, len)) == Some(b.subrange(0, len)),
{
    let t = b.subrange(0, len);
    assert forall|x: int| 0 <= x < len implies #[trigger] t[0 + x] == b[0 + x] by {}
    lemma_u32_at(t, 0, b, 0, len, 4);
    assert(t.subrange(0, len) =~= t);
}

/// Looking for `signature` from the entry at `pos` on either ends at that entry's table or goes on
/// with the next entry.
pub(super) proof fn lemma_find_step<M: AcpiMemory>(
    mem: &M,
    t: Seq<u8>,
    pos: int,
    wide: bool,
    signature: Seq<u8>,
)
    requires
        0 <= pos,
        pos + width(wide) <= t.len(),
    ensures
        find_in(mem, listed(t, pos, wide), signature) == match table(mem, entry_at(t, pos, wide)) {
            Some(found) => if found.subrange(0, 4) == signature {
                Some(found)
            } else {
                find_in(mem, listed(t, pos + width(wide), wide), signature)
            },
            None => None,
        },
{
    lemma_listed(mem, t, pos, wide);
    assert(listed(t, pos, wide).drop_first() =~= listed(t, pos + width(wide), wide));
}

/// The table that `out` holds at `address`, `len` bytes long, is the copy at `address`.
pub(super) proof fn lemma_placed(out: Seq<u8>, base: u64, address: u64, len: int)
    requires
        base <= address,
        HEADER_LEN <= len,
        address - base + len <= out.len(),
        spec_u32(out.subrange(address - base, address - base + len), 4) == len,
    ensures
        spec_u32(out, address - base + 4) == len,
        copy_at(out, base, address) == out.subrange(address - base, address - base + len),
{
    let off = address - base;
    let c = out.subrange(off, off + len);
    assert forall|x: int| 0 <= x < len implies #[trigger] out[off + x] == c[0 + x] by {}
    lemma_u32_at(out, off, c, 0, len, 4);
}

/// The copy at `address` in `before` stays in `after` when `after` changes only bytes outside it.
pub(super) proof fn lemma_kept_at(
    before: Seq<u8>,
    after: Seq<u8>,
    start: int,
    end: int,
    base: u64,
    address: u64,
)
    requires
        base <= address,
        HEADER_LEN <= spec_u32(before, address - base + 4),
        address - base + spec_u32(before, address - base + 4) <= before.len(),
        same_outside(before, after, start, end),
        address - base + spec_u32(before, address - base + 4) <= start || end <= address - base,
    ensures
        spec_u32(after, address - base + 4) == spec_u32(before, address - base + 4),
        copy_at(after, base, address) == copy_at(before, base, address),
{
    let off = address - base;
    let len = spec_u32(before, off + 4) as int;
    assert forall|x: int| 0 <= x < len implies #[trigger] after[off + x] == before[off + x] by {}
    lemma_u32_at(after, off, before, off, len, 4);
    assert(copy_at(after, base, address) =~= copy_at(before, base, address));
}

/// The entry at `pos` comes first in the addresses that `t` lists from `pos` on, and they're all
/// valid exactly when it is and the ones after it are.
pub(super) proof fn lemma_listed<M: AcpiMemory>(mem: &M, t: Seq<u8>, pos: int, wide: bool)
    requires
        0 <= pos,
        pos + width(wide) <= t.len(),
    ensures
        listed(t, pos, wide) == seq![entry_at(t, pos, wide)] + listed(t, pos + width(wide), wide),
        all_valid(mem, listed(t, pos, wide)) == (table(mem, entry_at(t, pos, wide)) is Some
            && all_valid(mem, listed(t, pos + width(wide), wide))),
{
    let all = listed(t, pos, wide);
    let rest = listed(t, pos + width(wide), wide);
    assert(all == seq![entry_at(t, pos, wide)] + rest);
    if table(mem, entry_at(t, pos, wide)) is Some && all_valid(mem, rest) {
        assert forall|i: int| 0 <= i < all.len() implies (#[trigger] table(
            mem,
            all[i],
        )) is Some by {
            if i > 0 {
                assert(all[i] == rest[i - 1]);
            }
        }
    }
    if all_valid(mem, all) {
        assert(all[0] == entry_at(t, pos, wide));
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] table(
            mem,
            rest[i],
        )) is Some by {
            assert(all[i + 1] == rest[i]);
        }
    }
}

/// The root's copy of a root table whose entries all hold valid tables lists exactly the root's
/// entries for them, and each of those resolves.
pub(super) proof fn lemma_root_entries<M: AcpiMemory>(
    mem: &M,
    madt: u64,
    t: Seq<u8>,
    wide: bool,
    c: Seq<u8>,
)
    requires
        HEADER_LEN <= t.len(),
        !wide ==> madt <= u32::MAX,
        is_root_copy(mem, madt, t, wide, c),
        all_valid(mem, listed(t, HEADER_LEN as int, wide)),
    ensures
        lists(mem, madt, t, wide, c),
{
    let header = c.subrange(0, HEADER_LEN as int);
    assert(c =~= header + kept(mem, madt, t, HEADER_LEN as int, wide));
    lemma_kept(mem, madt, t, HEADER_LEN as int, wide, header);
    lemma_resolves(mem, madt, listed(t, HEADER_LEN as int, wide));
}

/// After any `p`, the entries that the root's copy keeps for `t[pos..]` list the root's entries for
/// the addresses that `t` lists from `pos` on.
proof fn lemma_kept<M: AcpiMemory>(mem: &M, madt: u64, t: Seq<u8>, pos: int, wide: bool, p: Seq<u8>)
    requires
        0 <= pos,
        !wide ==> madt <= u32::MAX,
    ensures
        listed(p + kept(mem, madt, t, pos, wide), p.len() as int, wide) == root_entries(
            mem,
            madt,
            listed(t, pos, wide),
        ),
    decreases t.len() - pos,
{
    let s = p + kept(mem, madt, t, pos, wide);
    let k = p.len() as int;
    let w = width(wide);
    if pos + w <= t.len() {
        let signature = signature(mem, entry_at(t, pos, wide));
        let rest = kept(mem, madt, t, pos + w, wide);
        assert(listed(t, pos, wide).drop_first() =~= listed(t, pos + w, wide));
        if hidden(signature) {
            lemma_kept(mem, madt, t, pos + w, wide, p);
        } else if signature == crate::madt::SIGNATURE@ {
            let chunk = encoded(madt, wide);
            lemma_kept(mem, madt, t, pos + w, wide, p + chunk);
            assert(s =~= (p + chunk) + rest);
            assert forall|x: int| 0 <= x < w implies #[trigger] s[k + x] == chunk[0 + x] by {}
            if wide {
                lemma_u64_at(s, k, chunk, 0, w, 0);
                lemma_le64(madt);
            } else {
                lemma_u32_at(s, k, chunk, 0, w, 0);
                lemma_le32(madt as u32);
            }
        } else {
            let chunk = t.subrange(pos, pos + w);
            lemma_kept(mem, madt, t, pos + w, wide, p + chunk);
            assert(s =~= (p + chunk) + rest);
            assert forall|x: int| 0 <= x < w implies #[trigger] s[k + x] == t[pos + x] by {
                assert(s[k + x] == chunk[x]);
            }
            if wide {
                lemma_u64_at(s, k, t, pos, w, 0);
            } else {
                lemma_u32_at(s, k, t, pos, w, 0);
            }
        }
    } else {
        assert(s =~= p);
    }
}

/// The root's entries for valid tables resolve.
proof fn lemma_resolves<M: AcpiMemory>(mem: &M, madt: u64, es: Seq<u64>)
    requires
        all_valid(mem, es),
    ensures
        resolves(mem, madt, root_entries(mem, madt, es)),
    decreases es.len(),
{
    if es.len() > 0 {
        let rest = es.drop_first();
        assert(table(mem, es[0]) is Some);
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] table(
            mem,
            rest[i],
        )) is Some by {
            assert(rest[i] == es[i + 1]);
        }
        lemma_resolves(mem, madt, rest);
        let entries = root_entries(mem, madt, es);
        let tail = root_entries(mem, madt, rest);
        if entries.len() > tail.len() {
            assert forall|i: int| 0 < i < entries.len() implies entries[i] == tail[i - 1] by {}
            assert(entries[0] == madt || entries[0] == es[0]);
        }
    }
}

} // verus!
