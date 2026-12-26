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

/// The words that `m` read from index `i` on are those that it finds there, readable, with the
/// values that it read.
proof fn lemma_words_from(m: Memo, i: int)
    ensures
        forall|gpa: u64|
            #![trigger m.find_from(gpa, i)]
            m.words_from(i).contains_key(gpa as nat) <==> (m.find_from(gpa, i) matches Some(k)
                && m.readable@[k]),
        forall|gpa: u64|
            #![trigger m.find_from(gpa, i)]
            m.find_from(gpa, i) matches Some(k) ==> (m.readable@[k] ==> m.words_from(i)[gpa as nat]
                == m.values@[k] as nat),
    decreases MEMO_WORDS - i,
{
    if 0 <= i < m.len && i < MEMO_WORDS {
        lemma_words_from(m, i + 1);
        assert forall|gpa: u64|
            #![trigger m.find_from(gpa, i)]
            m.addrs@[i] != gpa implies m.find_from(gpa, i) == m.find_from(gpa, i + 1) && (gpa as nat
            != m.addrs@[i] as nat) by {}
    }
}

/// The words that the memo read are those that a read from it returns, with those values.
pub proof fn lemma_words(m: Memo)
    ensures
        forall|gpa: u64|
            #![trigger m.read_spec(gpa)]
            m.words().contains_key(gpa as nat) <==> m.read_spec(gpa) is Some,
        forall|gpa: u64|
            #![trigger m.read_spec(gpa)]
            m.read_spec(gpa) matches Some(v) ==> m.words()[gpa as nat] == v as nat,
{
    lemma_words_from(m, 0);
}

/// A memo that agrees with `raw` read each of its words through it.
pub proof fn lemma_read_by<R: RawReader>(m: Memo, raw: &R)
    requires
        m.agrees(raw),
    ensures
        read_by(raw, m.words()),
{
    lemma_words(m);
    assert forall|gpa: u64| #[trigger] m.words().contains_key(gpa as nat) implies {
        &&& m.words()[gpa as nat] < 0x1_0000_0000_0000_0000
        &&& raw.word(gpa, m.words()[gpa as nat] as u64)
    } by {
        assert(m.read_spec(gpa) is Some);
        assert(m.entry(gpa) matches Some(Some(_)));
    }
}

} // verus!
