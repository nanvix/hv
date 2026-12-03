// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about memos.

use vstd::prelude::*;

use super::*;

verus! {

/// A word that the memo finds from index `i` on lies at an index from `i` to its length.
proof fn lemma_find_bounds(m: Memo, gpa: u64, i: int)
    ensures
        m.find_from(gpa, i) matches Some(k) ==> {
            &&& i <= k < m.len
            &&& k < MEMO_WORDS
            &&& m.addrs@[k] == gpa
        },
    decreases MEMO_WORDS - i,
{
    if 0 <= i < m.len && i < MEMO_WORDS && m.addrs@[i] != gpa {
        lemma_find_bounds(m, gpa, i + 1);
    }
}

/// Appending `gpa`'s word at the end of `old` changes what the memo finds from index `i` on only
/// for `gpa`, which `old` didn't hold there.
proof fn lemma_find_append(old: Memo, new: Memo, gpa: u64, g: u64, i: int)
    requires
        old.len < MEMO_WORDS,
        new.len == old.len + 1,
        new.addrs@ == old.addrs@.update(old.len as int, gpa),
        0 <= i <= old.len,
    ensures
        new.find_from(g, i) == if old.find_from(g, i) is Some {
            old.find_from(g, i)
        } else if g == gpa {
            Some(old.len as int)
        } else {
            None
        },
    decreases old.len - i,
{
    if i < old.len {
        lemma_find_append(old, new, gpa, g, i + 1);
    } else {
        assert(old.find_from(g, i) is None);
        assert(new.find_from(g, i + 1) is None);
    }
}

/// `load` appended `gpa`'s word, which `old` didn't hold: `new` holds what `old` held, and
/// `gpa`'s word at the end.
pub(super) proof fn lemma_append(old: Memo, new: Memo, gpa: u64)
    requires
        old.wf(),
        old.len < MEMO_WORDS,
        old.find_from(gpa, 0) is None,
        new.len == old.len + 1,
        new.addrs@ == old.addrs@.update(old.len as int, gpa),
        forall|j: int|
            0 <= j < old.len ==> new.values@[j] == old.values@[j] && new.readable@[j]
                == old.readable@[j],
    ensures
        new.wf(),
        new.extends(&old),
        new.find_from(gpa, 0) == Some(old.len as int),
        forall|g: u64| g != gpa && #[trigger] old.entry(g) is None ==> new.entry(g) is None,
{
    assert forall|g: u64| #[trigger] old.entry(g) is Some implies new.entry(g) == old.entry(g) by {
        lemma_find_append(old, new, gpa, g, 0);
        lemma_find_bounds(old, g, 0);
    }
    lemma_find_append(old, new, gpa, gpa, 0);
    assert forall|g: u64| g != gpa && #[trigger] old.entry(g) is None implies new.entry(
        g,
    ) is None by {
        lemma_find_append(old, new, gpa, g, 0);
    }
}

/// Holding what another memo holds is transitive.
pub(super) proof fn lemma_extends_trans(a: Memo, b: Memo, c: Memo)
    requires
        b.extends(&a),
        c.extends(&b),
    ensures
        c.extends(&a),
{
    assert forall|gpa: u64| #[trigger] a.entry(gpa) is Some implies c.entry(gpa) == a.entry(
        gpa,
    ) by {
        assert(b.entry(gpa) == a.entry(gpa));
    }
}

} // verus!
