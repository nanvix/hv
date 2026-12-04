// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Guest memory that hv reads at most once per word during a call.
//!
//! Other processors may change a child's memory while hv reads it, so two reads of one word can
//! return two values, and a walk that read both would follow no memory at all. A [`Memo`] reads
//! each word once, through a [`RawReader`] that promises nothing about values, and answers every
//! later read of the word from what it read. The walks of one call therefore all see one memory,
//! the memo's, and the walker's proofs hold of it, whatever the child changes meanwhile.

use vstd::prelude::*;

use crate::memory::GpaReader;
use crate::regs::{Features, Regs};
use crate::translate::{self, Mapping};
use crate::translation::Fault;

#[cfg(verus_only)]
use crate::translate::proofs::{
    lemma_linear_reads_aligned, lemma_linear_reads_grow, lemma_linear_set, linear_set,
};
#[cfg(verus_only)]
use crate::translate::spec::{linear_reads, walk_matches_linear};
#[cfg(verus_only)]
use hv_hwspec::addr::PhysMem;
#[cfg(verus_only)]
use hv_hwspec::linear;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Guest memory as hv reads it, one 8-byte word at a time, with no promise about the values:
/// another processor may change a word between two reads of it.
pub trait RawReader {
    /// Whether the 8 bytes at the 8-byte-aligned guest-physical address `gpa` can be read.
    spec fn readable(&self, gpa: u64) -> bool;

    /// Reads the 8 bytes at `gpa`, which is 8-byte aligned.
    fn read(&self, gpa: u64) -> (value: Option<u64>)
        requires
            gpa & 7 == 0,
        ensures
            value is Some <==> self.readable(gpa),
    ;
}

/// The most words that a memo holds: enough for the 4 PDPTEs and the 5 entries of a walk, or for
/// the 2 walks and 3 words of an instruction fetch.
pub const MEMO_WORDS: usize = 16;

/// The words that hv has read during one call, each once. As a [`GpaReader`] it reads only these:
/// a word that it read reads as what it read, and any other word can't be read.
pub struct Memo {
    addrs: [u64; MEMO_WORDS],
    values: [u64; MEMO_WORDS],
    readable: [bool; MEMO_WORDS],
    len: usize,
}

impl Memo {
    /// A memo that holds no word.
    pub fn new() -> (m: Self)
        ensures
            m.wf(),
            m.spec_len() == 0,
            forall|gpa: u64| #[trigger] m.entry(gpa) is None,
    {
        let m = Memo {
            addrs: [0;MEMO_WORDS],
            values: [0;MEMO_WORDS],
            readable: [false;MEMO_WORDS],
            len: 0,
        };
        proof {
            assert forall|gpa: u64| #[trigger] m.entry(gpa) is None by {
                assert(m.find_from(gpa, 0) is None);
            }
        }
        m
    }

    /// The index of `gpa`'s word, if the memo holds it.
    fn find(&self, gpa: u64) -> (r: Option<usize>)
        ensures
            r matches Some(i) ==> self.find_from(gpa, 0) == Some(i as int) && i < MEMO_WORDS,
            r is None ==> self.find_from(gpa, 0) is None,
    {
        let mut i = 0;
        while i < self.len && i < MEMO_WORDS
            invariant
                i <= MEMO_WORDS,
                self.find_from(gpa, 0) == self.find_from(gpa, i as int),
            decreases MEMO_WORDS - i,
        {
            if self.addrs[i] == gpa {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// Whether the memo holds `gpa`'s word, readable or not.
    pub fn holds(&self, gpa: u64) -> (r: bool)
        ensures
            r == self.entry(gpa) is Some,
    {
        self.find(gpa).is_some()
    }

    /// Reads `gpa`'s word through `raw`, unless the memo holds it already or is full, and returns
    /// what the memo then holds for it: its value, or `None` if it can't be read.
    pub fn load<R: RawReader>(&mut self, raw: &R, gpa: u64) -> (value: Option<u64>)
        requires
            gpa & 7 == 0,
            old(self).wf(),
            old(self).agrees(raw),
        ensures
            final(self).wf(),
            final(self).agrees(raw),
            final(self).extends(&*old(self)),
            old(self).entry(gpa) is Some || old(self).spec_len() == MEMO_WORDS ==> *final(self)
                == *old(self),
            old(self).entry(gpa) is None && old(self).spec_len() < MEMO_WORDS ==> {
                &&& final(self).spec_len() == old(self).spec_len() + 1
                &&& final(self).entry(gpa) is Some
            },
            forall|g: u64| g != gpa ==> #[trigger] final(self).entry(g) == old(self).entry(g),
            value == final(self).read_spec(gpa),
    {
        if let Some(i) = self.find(gpa) {
            return if self.readable[i] {
                Some(self.values[i])
            } else {
                None
            };
        }
        if self.len >= MEMO_WORDS {
            return None;
        }
        let ghost old_memo = *self;
        let value = raw.read(gpa);
        let n = self.len;
        self.addrs[n] = gpa;
        match value {
            Some(v) => {
                self.values[n] = v;
                self.readable[n] = true;
            },
            None => {
                self.readable[n] = false;
            },
        }
        self.len = n + 1;
        proof {
            proofs::lemma_append(old_memo, *self, gpa);
            assert forall|g: u64| #[trigger] self.entry(g) is Some implies (self.entry(g)->0 is Some
                <==> raw.readable(g)) by {
                if g != gpa {
                    assert(old_memo.entry(g) is Some);
                }
            }
            assert forall|g: u64| g != gpa implies #[trigger] self.entry(g) == old_memo.entry(
                g,
            ) by {
                if old_memo.entry(g) is Some {
                    assert(self.extends(&old_memo));
                }
            }
        }
        value
    }
}

impl GpaReader for Memo {
    open spec fn mem(&self) -> PhysMem {
        |gpa: u64|
            match self.entry(gpa) {
                Some(Some(v)) => v,
                _ => 0,
            }
    }

    open spec fn readable(&self, gpa: u64) -> bool {
        self.entry(gpa) matches Some(Some(_))
    }

    fn read_u64(&self, gpa: u64) -> (value: Option<u64>) {
        match self.find(gpa) {
            Some(i) => if self.readable[i] {
                Some(self.values[i])
            } else {
                None
            },
            None => None,
        }
    }
}

/// Translates `la` as [`translate::walk`] does, through `memo`: each word that the walk needs and
/// the memo doesn't hold yet, it reads through `raw` and walks again, until the walk reads only
/// words that the memo holds or the memo is full. The outcome is the model's for the memo's
/// memory, and where it reports a word that it couldn't read, the memo found the word unreadable,
/// unless it was full. A walk reads at most 5 words, so a memo with room for 5 more never fills.
/// Unless it reports a word that it couldn't read, the memo holds every word that the walk reads,
/// readable.
pub fn walk<R: RawReader>(
    raw: &R,
    memo: &mut Memo,
    features: &Features,
    regs: &Regs,
    la: u64,
) -> (r: Result<Mapping, Fault>)
    requires
        features.wf(),
        old(memo).wf(),
        old(memo).agrees(raw),
    ensures
        final(memo).wf(),
        final(memo).agrees(raw),
        final(memo).extends(&*old(memo)),
        walk_matches_linear(
            &*final(memo),
            r,
            linear::translate(final(memo).mem(), features@, regs@, la),
        ),
        r matches Err(Fault::Unreadable(gpa)) ==> linear_reads(
            final(memo).mem(),
            features@,
            regs@,
            la,
            gpa,
        ),
        r matches Err(Fault::Unreadable(gpa)) ==> (old(memo).spec_len() + 5 <= MEMO_WORDS ==> {
            &&& final(memo).entry(gpa) == Some(None::<u64>)
            &&& !raw.readable(gpa)
        }),
        !(r matches Err(Fault::Unreadable(_))) ==> forall|gpa: u64| #[trigger]
            linear_reads(final(memo).mem(), features@, regs@, la, gpa) ==> final(memo).readable(
                gpa,
            ),
{
    // The words that the walks read and the memo didn't hold, which it then read.
    let ghost mut loaded = Set::<u64>::empty();
    proof {
        assert(Set::<u64>::empty().len() == 0) by {
            broadcast use vstd::set::lemma_set_empty_len;

        }
    }
    loop
        invariant
            features.wf(),
            memo.wf(),
            memo.agrees(raw),
            memo.extends(&*old(memo)),
            memo.spec_len() == old(memo).spec_len() + loaded.len(),
            forall|w: u64| #[trigger]
                loaded.contains(w) ==> memo.entry(w) is Some && linear_reads(
                    memo.mem(),
                    features@,
                    regs@,
                    la,
                    w,
                ),
        decreases MEMO_WORDS - memo.spec_len(),
    {
        let r = translate::walk(&*memo, features, regs, la);
        let gpa = match r {
            Err(Fault::Unreadable(gpa)) => gpa,
            _ => return r,
        };
        proof {
            // With room for 5 words at the start, a word that the walk reads and the memo doesn't
            // hold is one more than those it read, among at most 5: the memo still has room.
            if old(memo).spec_len() + 5 <= MEMO_WORDS && memo.entry(gpa) is None {
                let words = linear_set(memo.mem(), features@, regs@, la);
                lemma_linear_set(memo.mem(), features@, regs@, la);
                assert(loaded.insert(gpa).subset_of(words));
                vstd::set_lib::lemma_len_subset(loaded.insert(gpa), words);
                vstd::set::lemma_set_insert_len(loaded, gpa);
                lemma_linear_reads_aligned(memo.mem(), features@, regs@, la, gpa);
            }
        }
        if gpa & 7 != 0 || memo.holds(gpa) || memo.len >= MEMO_WORDS {
            return r;
        }
        let ghost before = *memo;
        memo.load(raw, gpa);
        proof {
            proofs::lemma_extends_trans(*old(memo), before, *memo);
            assert forall|a: u64| a != gpa implies #[trigger] memo.mem()(a) == before.mem()(a) by {
                assert(memo.entry(a) == before.entry(a));
            }
            assert forall|w: u64| #[trigger] loaded.insert(gpa).contains(w) implies memo.entry(
                w,
            ) is Some && linear_reads(memo.mem(), features@, regs@, la, w) by {
                lemma_linear_reads_grow(before.mem(), memo.mem(), features@, regs@, la, gpa, w);
            }
            vstd::set::lemma_set_insert_len(loaded, gpa);
            loaded = loaded.insert(gpa);
        }
    }
}

impl Default for Memo {
    fn default() -> Self {
        Self::new()
    }
}

} // verus!
