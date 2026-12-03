// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a memo holds.

use vstd::prelude::*;

use super::*;

verus! {

impl Memo {
    /// How many words the memo holds.
    pub open(super) spec fn spec_len(&self) -> nat {
        self.len as nat
    }

    /// The memo's invariant: it holds at most [`MEMO_WORDS`] words.
    pub open(super) spec fn wf(&self) -> bool {
        self.len <= MEMO_WORDS
    }

    /// The index of `gpa`'s word among the words from index `i` on, if the memo holds it there.
    pub open(super) spec fn find_from(&self, gpa: u64, i: int) -> Option<int>
        decreases MEMO_WORDS - i,
    {
        if i < 0 || i >= self.len || i >= MEMO_WORDS {
            None
        } else if self.addrs@[i] == gpa {
            Some(i)
        } else {
            self.find_from(gpa, i + 1)
        }
    }

    /// What the memo holds for `gpa`'s word: `None` if it hasn't read it, `Some(None)` if it found
    /// it unreadable, and `Some(Some(v))` if it read `v`.
    pub open(super) spec fn entry(&self, gpa: u64) -> Option<Option<u64>> {
        match self.find_from(gpa, 0) {
            Some(i) => Some(
                if self.readable@[i] {
                    Some(self.values@[i])
                } else {
                    None
                },
            ),
            None => None,
        }
    }

    /// What a read of `gpa`'s word from the memo returns.
    pub open spec fn read_spec(&self, gpa: u64) -> Option<u64> {
        match self.entry(gpa) {
            Some(r) => r,
            None => None,
        }
    }

    /// Whether each word that the memo holds is readable exactly when `raw` can read it.
    pub open spec fn agrees<R: RawReader>(&self, raw: &R) -> bool {
        forall|gpa: u64| #[trigger]
            self.entry(gpa) is Some ==> (self.entry(gpa)->0 is Some <==> raw.readable(gpa))
    }

    /// Whether the memo holds each word that `old` holds, as `old` holds it.
    pub open spec fn extends(&self, old: &Memo) -> bool {
        forall|gpa: u64| #[trigger] old.entry(gpa) is Some ==> self.entry(gpa) == old.entry(gpa)
    }
}

} // verus!
