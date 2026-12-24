// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the root's view of the ACPI tables.
use super::spec::*;
use super::{AcpiMemory, Added, Device, Presented};
use crate::bytes::proofs::{lemma_u32_at, lemma_u64_at};
use crate::bytes::spec::spec_u32;
use crate::sdt::HEADER_LEN;
use crate::sdt::spec::table_at;
use crate::write::proofs::{lemma_append, lemma_finished, lemma_le32, lemma_le64};
use crate::write::spec::{finished, same_outside};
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
/// with the next entry, and so does checking that no table has it. Where that entry's table has it,
/// it's the only one if no later one does.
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
        none_in(mem, listed(t, pos, wide), signature) == (table(
            mem,
            entry_at(t, pos, wide),
        ) matches Some(found) && found.subrange(0, 4) != signature && none_in(
            mem,
            listed(t, pos + width(wide), wide),
            signature,
        )),
        single_in(mem, listed(t, pos, wide), signature) == match table(
            mem,
            entry_at(t, pos, wide),
        ) {
            Some(found) => if found.subrange(0, 4) != signature {
                single_in(mem, listed(t, pos + width(wide), wide), signature)
            } else if none_in(mem, listed(t, pos + width(wide), wide), signature) {
                Some(found)
            } else {
                None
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

/// hv-ctl's tables in `before` stay in `after` when `after` changes only bytes outside them, and
/// `before`'s first `len` bytes hold them as `after`'s first `grown` bytes do.
pub(super) proof fn lemma_presents_kept<M: AcpiMemory>(
    mem: &M,
    firmware: crate::rsdp::Rsdp,
    device: Option<Device>,
    hvctl: Option<Presented>,
    before: Seq<u8>,
    after: Seq<u8>,
    base: u64,
    len: int,
    grown: int,
    start: int,
    end: int,
)
    requires
        shows(mem, firmware, device, before, base, hvctl, len),
        len <= grown <= before.len(),
        same_outside(before, after, start, end),
        hvctl matches Some(p) ==> len <= start || (end <= p.tables.mcfg - base && end
            <= p.tables.ssdt - base),
    ensures
        shows(mem, firmware, device, after, base, hvctl, grown),
{
    match hvctl {
        Some(p) => {
            lemma_kept_at(before, after, start, end, base, p.tables.mcfg);
            lemma_kept_at(before, after, start, end, base, p.tables.ssdt);
        },
        None => {},
    }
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
        all_valid(mem, listed(t, pos, wide)) == (valid(mem, entry_at(t, pos, wide)) && all_valid(
            mem,
            listed(t, pos + width(wide), wide),
        )),
{
    let all = listed(t, pos, wide);
    let rest = listed(t, pos + width(wide), wide);
    assert(all == seq![entry_at(t, pos, wide)] + rest);
    if valid(mem, entry_at(t, pos, wide)) && all_valid(mem, rest) {
        assert forall|i: int| 0 <= i < all.len() implies #[trigger] valid(mem, all[i]) by {
            if i > 0 {
                assert(all[i] == rest[i - 1]);
            }
        }
    }
    if all_valid(mem, all) {
        assert(all[0] == entry_at(t, pos, wide));
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] valid(mem, rest[i]) by {
            assert(all[i + 1] == rest[i]);
        }
    }
}

/// What `copy_root` leaves from `off` on is the root's copy of the root table `t`, it lists the
/// root's entries for `t`, whose own entries are all valid, and nothing else of `original` changes.
/// The copy grows in three steps: `looped` holds the header of `t` and, up to `done`, the entries
/// kept for those of `t` before `pos`, where only a partial entry is left; `copied` adds the entries
/// of the tables that the view adds for hv-ctl; and `sealed` sets the length and the checksum.
pub(super) proof fn lemma_root_copied<M: AcpiMemory>(
    mem: &M,
    madt: u64,
    added: Option<Added>,
    t: Seq<u8>,
    wide: bool,
    pos: int,
    off: int,
    done: int,
    original: Seq<u8>,
    looped: Seq<u8>,
    copied: Seq<u8>,
    sealed: Seq<u8>,
)
    requires
        !wide ==> madt <= u32::MAX,
        added_fit(added, wide),
        HEADER_LEN <= pos <= t.len() < pos + width(wide),
        all_valid(mem, listed(t, HEADER_LEN as int, wide)) == all_valid(mem, listed(t, pos, wide)),
        0 <= off,
        off + HEADER_LEN <= done,
        done + extra(added, wide) <= original.len(),
        same_outside(original, looped, off, done),
        looped.subrange(off, off + HEADER_LEN) == t.subrange(0, HEADER_LEN as int),
        looped.subrange(off + HEADER_LEN, done) + kept(mem, madt, added, t, pos, wide) == kept(
            mem,
            madt,
            added,
            t,
            HEADER_LEN as int,
            wide,
        ),
        same_outside(looped, copied, done, done + extra(added, wide)),
        copied.subrange(done, done + extra(added, wide)) == added_entries(added, wide),
        same_outside(copied, sealed, off + 4, off + 10),
        sealed[off + 8] == copied[off + 8],
        finished(sealed.subrange(off, done + extra(added, wide))),
    ensures
        all_valid(mem, listed(t, HEADER_LEN as int, wide)),
        is_root_copy(mem, madt, added, t, wide, sealed.subrange(off, done + extra(added, wide))),
        lists(mem, madt, added, t, wide, sealed.subrange(off, done + extra(added, wide))),
        same_outside(original, sealed, off, done + extra(added, wide)),
{
    reveal(is_root_copy);
    reveal(kept);
    let end = done + extra(added, wide);
    let entries = added_entries(added, wide);
    let total = kept(mem, madt, added, t, HEADER_LEN as int, wide);
    assert(entries + seq![] =~= entries);
    lemma_append(looped, copied, off, off + HEADER_LEN, done, entries, seq![], total);
    let all = copied.subrange(off + HEADER_LEN, end);
    assert(all + seq![] =~= all);
    lemma_finished(copied, sealed, t, off, end, HEADER_LEN as int);
    lemma_root_entries(mem, madt, added, t, wide, sealed.subrange(off, end));
}

/// The root's copy of a root table whose entries all hold valid tables lists exactly the root's
/// entries for them, and each of those resolves.
proof fn lemma_root_entries<M: AcpiMemory>(
    mem: &M,
    madt: u64,
    added: Option<Added>,
    t: Seq<u8>,
    wide: bool,
    c: Seq<u8>,
)
    requires
        HEADER_LEN <= t.len(),
        !wide ==> madt <= u32::MAX,
        added_fit(added, wide),
        is_root_copy(mem, madt, added, t, wide, c),
        all_valid(mem, listed(t, HEADER_LEN as int, wide)),
    ensures
        lists(mem, madt, added, t, wide, c),
{
    reveal(is_root_copy);
    reveal(lists);
    let header = c.subrange(0, HEADER_LEN as int);
    assert(c =~= header + kept(mem, madt, added, t, HEADER_LEN as int, wide));
    lemma_kept(mem, madt, added, t, HEADER_LEN as int, wide, header);
    lemma_resolves(mem, madt, added, listed(t, HEADER_LEN as int, wide));
}

/// After any `p`, the entries that the root's copy keeps for `t[pos..]` list the root's entries for
/// the addresses that `t` lists from `pos` on.
proof fn lemma_kept<M: AcpiMemory>(
    mem: &M,
    madt: u64,
    added: Option<Added>,
    t: Seq<u8>,
    pos: int,
    wide: bool,
    p: Seq<u8>,
)
    requires
        0 <= pos,
        !wide ==> madt <= u32::MAX,
        added_fit(added, wide),
    ensures
        listed(p + kept(mem, madt, added, t, pos, wide), p.len() as int, wide) == root_entries(
            mem,
            madt,
            added,
            listed(t, pos, wide),
        ),
    decreases t.len() - pos,
{
    reveal(kept);
    let s = p + kept(mem, madt, added, t, pos, wide);
    let w = width(wide);
    if pos + w <= t.len() {
        let signature = signature(mem, entry_at(t, pos, wide));
        let rest = kept(mem, madt, added, t, pos + w, wide);
        assert(listed(t, pos, wide).drop_first() =~= listed(t, pos + w, wide));
        if dropped(signature, added) {
            lemma_kept(mem, madt, added, t, pos + w, wide, p);
        } else {
            let chunk = if signature == crate::madt::SIGNATURE@ {
                lemma_encoded(madt, wide);
                encoded(madt, wide)
            } else {
                lemma_entry_copy(t, pos, wide);
                t.subrange(pos, pos + w)
            };
            lemma_kept(mem, madt, added, t, pos + w, wide, p + chunk);
            lemma_listed_after(p, chunk, rest, wide);
        }
    } else {
        lemma_added(p, added, wide);
    }
}

/// After any `p`, the entries of the tables that the view adds for hv-ctl list their addresses.
proof fn lemma_added(p: Seq<u8>, added: Option<Added>, wide: bool)
    requires
        added_fit(added, wide),
    ensures
        listed(p + added_entries(added, wide), p.len() as int, wide) == added_addresses(added),
{
    let w = width(wide);
    match added {
        Some(a) => {
            let (mcfg, ssdt) = (encoded(a.mcfg, wide), encoded(a.ssdt, wide));
            lemma_encoded(a.mcfg, wide);
            lemma_encoded(a.ssdt, wide);
            lemma_listed_after(p, mcfg, ssdt, wide);
            assert(ssdt + seq![] =~= ssdt);
            lemma_listed_after(p + mcfg, ssdt, seq![], wide);
            assert((p + mcfg) + ssdt =~= p + (mcfg + ssdt));
            assert(((p + mcfg) + ssdt) + seq![] =~= (p + mcfg) + ssdt);
            assert(listed((p + mcfg) + ssdt, p.len() + 2 * w, wide) =~= seq![]);
            assert(listed(p + (mcfg + ssdt), p.len() as int, wide) =~= seq![a.mcfg, a.ssdt]);
        },
        None => {
            assert(p + added_entries(added, wide) =~= p);
        },
    }
}

/// The entry that holds `madt` is a whole entry, and holds `madt`.
proof fn lemma_encoded(madt: u64, wide: bool)
    requires
        !wide ==> madt <= u32::MAX,
    ensures
        encoded(madt, wide).len() == width(wide),
        entry_at(encoded(madt, wide), 0, wide) == madt,
{
    if wide {
        lemma_le64(madt);
    } else {
        lemma_le32(madt as u32);
    }
}

/// A copy of the entry at `t[pos]` holds the same address.
proof fn lemma_entry_copy(t: Seq<u8>, pos: int, wide: bool)
    requires
        0 <= pos,
        pos + width(wide) <= t.len(),
    ensures
        t.subrange(pos, pos + width(wide)).len() == width(wide),
        entry_at(t.subrange(pos, pos + width(wide)), 0, wide) == entry_at(t, pos, wide),
{
    let w = width(wide);
    let chunk = t.subrange(pos, pos + w);
    assert forall|x: int| 0 <= x < w implies #[trigger] chunk[0 + x] == t[pos + x] by {}
    if wide {
        lemma_u64_at(chunk, 0, t, pos, w, 0);
    } else {
        lemma_u32_at(chunk, 0, t, pos, w, 0);
    }
}

/// After `p`, `p + (chunk + rest)` lists first the address in `chunk`, a whole entry, and then
/// the addresses that `(p + chunk) + rest` lists after `chunk`.
proof fn lemma_listed_after(p: Seq<u8>, chunk: Seq<u8>, rest: Seq<u8>, wide: bool)
    requires
        chunk.len() == width(wide),
    ensures
        listed(p + (chunk + rest), p.len() as int, wide) == seq![entry_at(chunk, 0, wide)] + listed(
            (p + chunk) + rest,
            p.len() + width(wide),
            wide,
        ),
{
    let s = p + (chunk + rest);
    let k = p.len() as int;
    let w = width(wide);
    assert(s =~= (p + chunk) + rest);
    assert forall|x: int| 0 <= x < w implies #[trigger] s[k + x] == chunk[0 + x] by {}
    if wide {
        lemma_u64_at(s, k, chunk, 0, w, 0);
    } else {
        lemma_u32_at(s, k, chunk, 0, w, 0);
    }
}

/// The root's entries for valid tables resolve.
proof fn lemma_resolves<M: AcpiMemory>(mem: &M, madt: u64, added: Option<Added>, es: Seq<u64>)
    requires
        all_valid(mem, es),
    ensures
        resolves(mem, madt, added, root_entries(mem, madt, added, es)),
    decreases es.len(),
{
    if es.len() > 0 {
        let rest = es.drop_first();
        assert(valid(mem, es[0]));
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] valid(mem, rest[i]) by {
            assert(rest[i] == es[i + 1]);
        }
        lemma_resolves(mem, madt, added, rest);
        let entries = root_entries(mem, madt, added, es);
        let tail = root_entries(mem, madt, added, rest);
        if entries.len() > tail.len() {
            assert forall|i: int| 0 < i < entries.len() implies entries[i] == tail[i - 1] by {}
            assert(entries[0] == madt || entries[0] == es[0]);
        }
    } else {
        let entries = added_addresses(added);
        assert forall|i: int| 0 <= i < entries.len() implies entries.contains(
            #[trigger] entries[i],
        ) by {}
    }
}

} // verus!
